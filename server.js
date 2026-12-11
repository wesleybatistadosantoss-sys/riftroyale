'use strict';
/* Rift Royale - servidor WebSocket (Node + ws)
 * Protocolo = o mesmo do cliente: mensagens JSON {t, d}.
 * Cliente -> servidor: join, playerState, playerAction (shoot | grenade)
 * Servidor -> cliente: mapData, playersList, playerState, playerAction, hit, zoneSync
 * Cada URL de sala (wss://host/NOME) é uma partida separada.
 */
const http = require('http');
const { WebSocketServer } = require('ws');

const PORT = +process.env.PORT || 8080;
const MIN_PLAYERS = Math.max(1, +process.env.MIN_PLAYERS || 2); // jogadores para a zona começar (use 1 para testar sozinho)
const MAX_PLAYERS = 16;
const RANDOM_MAP = process.env.RANDOM_MAP === '1';               // 1 = mapa novo a cada partida
const QUEUE_SIZE = Math.max(1, +process.env.QUEUE_SIZE || 10);   // jogadores na fila para formar uma partida (use 1-2 para testar)
const DIRECT_JOIN = process.env.DIRECT_JOIN === '1';             // 1 = entrar direto pela URL da sala (sem fila)

/* ================= MAPA (mesmo gerador do cliente) ================= */
const LOOT_TABLE = ['heal', 'shield', 'ammo', 'heal', 'boost', 'shield', 'ammo', 'grenade', 'medkit'];

function buildMap(seed) {
  let s = seed;
  const R = () => (s = s * 16807 % 2147483647) / 2147483647, T = 6.2832, rd = v => Math.round(v * 10) / 10, obs = [], decor = [], RAD = 60;
  const add = (x, z, w, d, h, k, c) => { const o = { x: rd(x), z: rd(z), w, d, h, k }; if (c !== undefined) o.c = c; obs.push(o); };
  const lakes = [];
  const inLake = (x, z, m) => lakes.some(l => Math.hypot(x - l.x, z - l.z) < l.r * 1.3 + m);
  const cabins = [], inCabin = (x, z, m) => cabins.some(c => Math.abs(x - c.x) < c.w / 2 + m && Math.abs(z - c.z) < c.d / 2 + m);
  for (let i = 0; i < 2; i++) for (let t = 0; t < 60; t++) {
    const a = R() * T, d = 14 + R() * 24, r = 6 + R() * 4, x = Math.cos(a) * d, z = Math.sin(a) * d;
    if (lakes.every(l => Math.hypot(x - l.x, z - l.z) > l.r + r + 8)) { lakes.push({ x: rd(x), z: rd(z), r: rd(r), s: rd(R() * 6) }); break; }
  }
  const free = (r0, r1, m) => {
    for (let i = 0; i < 300; i++) {
      const a = R() * T, r = r0 + R() * (r1 - r0), x = Math.cos(a) * r, z = Math.sin(a) * r;
      if (!inLake(x, z, m) && !inCabin(x, z, m) && !obs.some(b => Math.abs(x - b.x) < b.w / 2 + m && Math.abs(z - b.z) < b.d / 2 + m)) return { x: rd(x), z: rd(z) };
    }
    return { x: rd(r0), z: 0 };
  };
  const cab = (cx, cz, door) => {
    const W = 7, D = 6, t = .35, h = 2.7, g = 2.2, ci = cabins.length;
    cabins.push({ x: rd(cx), z: rd(cz), w: W, d: D, h, door });
    const wallX = (z, dr) => { if (!dr) { add(cx, z, W, t, h, 'cabin', ci); return; } const sx = (W - g) / 2; add(cx - (g + sx) / 2, z, sx, t, h, 'cabin', ci); add(cx + (g + sx) / 2, z, sx, t, h, 'cabin', ci); };
    const wallZ = (x, dr) => { if (!dr) { add(x, cz, t, D, h, 'cabin', ci); return; } const sz = (D - g) / 2; add(x, cz - (g + sz) / 2, t, sz, h, 'cabin', ci); add(x, cz + (g + sz) / 2, t, sz, h, 'cabin', ci); };
    wallX(cz - D / 2, door === 'n'); wallX(cz + D / 2, door === 's'); wallZ(cx - W / 2, door === 'w'); wallZ(cx + W / 2, door === 'e');
  };
  for (let i = 0; i < 5; i++) for (let t = 0; t < 80; t++) {
    const p = free(14, 46, 6);
    if (cabins.every(c => Math.hypot(c.x - p.x, c.z - p.z) > 20)) { cab(p.x, p.z, Math.abs(p.x) > Math.abs(p.z) ? (p.x > 0 ? 'w' : 'e') : (p.z > 0 ? 'n' : 's')); break; }
  }
  const tree = (x, z) => obs.push({ x: rd(x), z: rd(z), w: .9, d: .9, h: 3.4, k: 'tree', r: rd(1.5 + R() * .9), v: Math.floor(R() * 5) });
  for (let g = 0; g < 6; g++) {
    const c = free(16, 50, 5), n = 5 + Math.floor(R() * 3);
    for (let i = 0; i < n; i++) {
      const a = R() * T, d = Math.sqrt(R()) * 6, x = c.x + Math.cos(a) * d, z = c.z + Math.sin(a) * d;
      if (Math.hypot(x, z) < RAD - 3 && !inLake(x, z, 1.5) && !inCabin(x, z, 2.5) && !obs.some(b => Math.abs(x - b.x) < b.w / 2 + 1.8 && Math.abs(z - b.z) < b.d / 2 + 1.8)) tree(x, z);
    }
  }
  for (let i = 0; i < 14; i++) { const p = free(10, 56, 2.5); tree(p.x, p.z); }
  for (const c of cabins) {
    const dd = { n: [0, -1], s: [0, 1], e: [1, 0], w: [-1, 0] }[c.door];
    for (let i = 0; i < 12; i++) {
      const a = R() * T, d = 6 + R() * 6, x = c.x + Math.cos(a) * d, z = c.z + Math.sin(a) * d, ax = x - c.x, az = z - c.z;
      if (ax * dd[0] + az * dd[1] > 0 && Math.abs(ax * dd[1] - az * dd[0]) < 2.8) continue;
      if (Math.hypot(x, z) < RAD - 3 && !inLake(x, z, 1.5) && !inCabin(x, z, 2.5) && !obs.some(b => Math.abs(x - b.x) < b.w / 2 + 1.8 && Math.abs(z - b.z) < b.d / 2 + 1.8)) tree(x, z);
    }
  }
  const patches = [];
  for (let i = 0; i < 22; i++) {
    const a = R() * T, r = Math.sqrt(R()) * (RAD - 6);
    patches.push({ x: rd(Math.cos(a) * r), z: rd(Math.sin(a) * r), r: rd(2.5 + R() * 5.5), c: R() < .5 ? '#7a5a34' : '#8a6a40', s: rd(R() * 6) });
  }
  const dec = (n, k, pal) => {
    for (let i = 0; i < n; i++) {
      const a = R() * T, r = Math.sqrt(R()) * (RAD - 2), x = Math.cos(a) * r, z = Math.sin(a) * r;
      if (inLake(x, z, 0) || inCabin(x, z, 0) || obs.some(b => Math.abs(x - b.x) < b.w / 2 + .4 && Math.abs(z - b.z) < b.d / 2 + .4)) continue;
      decor.push({ x: rd(x), z: rd(z), k, c: pal[Math.floor(R() * pal.length)] });
    }
  };
  dec(160, 'tuft', ['#2f7a3f', '#3d9150', '#27693a']);
  dec(36, 'stone', ['#8a93a3', '#737c8d']);
  dec(40, 'flower', ['#ffd23f', '#ff7aa8', '#ffffff', '#9ad0ff']);
  const spawns = Array.from({ length: 16 }, () => free(46, 56, 2));
  const loot = []; let li = 0;
  for (let i = 0; i < 24; i++) { const p = free(4, 56, 1.5); loot.push({ x: p.x, z: p.z, type: LOOT_TABLE[li++ % LOOT_TABLE.length] }); }
  for (const c of cabins) for (const [ox, oz] of [[-1.6, -.9], [1.5, .9]]) loot.push({ x: rd(c.x + ox), z: rd(c.z + oz), type: ['medkit', 'shield', 'grenade', 'ammo'][Math.floor(R() * 4)] });
  return {
    v: 6, name: 'Campo de Batalha', radius: RAD, obstacles: obs, decor, patches, lakes, cabins, spawns, loot,
    zone: { phases: [{ wait: 20, shrink: 25, r: 44, dmg: 2 }, { wait: 15, shrink: 20, r: 30, dmg: 4 }, { wait: 12, shrink: 15, r: 17, dmg: 6 }, { wait: 10, shrink: 12, r: 8, dmg: 9 }, { wait: 8, shrink: 10, r: 2, dmg: 12 }] }
  };
}

// raio contra obstáculos altos (>= 1.8 m): paredes de cabana e árvores
function rayDist(map, x, z, yaw, max) {
  const dx = Math.sin(yaw), dz = Math.cos(yaw); let best = max;
  for (const b of map.obstacles) {
    if (b.h < 1.8) continue; let t0 = 0, t1 = best;
    for (const [o, d, c, h] of [[x, dx, b.x, b.w / 2], [z, dz, b.z, b.d / 2]]) {
      if (Math.abs(d) < 1e-6) { if (Math.abs(o - c) > h) { t0 = 1; t1 = 0; } continue; }
      let a = (c - h - o) / d, e = (c + h - o) / d; if (a > e) { const q = a; a = e; e = q; }
      t0 = Math.max(t0, a); t1 = Math.min(t1, e);
    }
    if (t0 <= t1 && t0 < best) best = t0;
  }
  return best;
}

/* ================= UTILS ================= */
const num = (v, d = 0) => (typeof v === 'number' && Number.isFinite(v) ? v : d);
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const shuffle = a => { for (let i = a.length - 1; i > 0; i--) { const j = Math.random() * (i + 1) | 0; [a[i], a[j]] = [a[j], a[i]]; } return a; };
const send = (ws, t, d) => { if (ws.readyState === 1) ws.send(JSON.stringify({ t, d })); };
// o cliente sempre se chama 'me'; os outros jogadores usam o id do servidor
const idFor = (rcv, id) => (id === rcv.id ? 'me' : id);
let nextId = 1;

/* ================= SALA / PARTIDA ================= */
class Room {
  constructor(name) { this.name = name; this.players = new Map(); this.map = null; this.expected = 0; this.reset(); }

  reset() {
    for (const p of this.players.values()) p.ws.player = null;
    this.players.clear();
    this.map = buildMap(RANDOM_MAP ? 1 + Math.floor(Math.random() * 2147483646) : 11);
    this.spawnOrder = shuffle(this.map.spawns.slice()); this.spawnN = 0;
    this.started = false; this.over = false; this.peak = 0; this.firstJoin = 0;
    this.lootTaken = new Set();                  // índices de map.loot já pegos (vale para todos)
    const P = this.map.zone.phases;
    this.zone = { phase: 0, state: 'wait', t: P[0].wait, r: this.map.radius, cx: 0, cz: 0, tr: 0, tcx: 0, tcz: 0 };
    this.pickZone();
    this.tickN = 0;
  }

  pickZone() {
    const z = this.zone, p = this.map.zone.phases[z.phase], a = Math.random() * 6.28, d = Math.max(0, z.r - p.r) * Math.random() * .8;
    z.tr = p.r; z.tcx = z.cx + Math.cos(a) * d; z.tcz = z.cz + Math.sin(a) * d;
  }

  zoneTick(dt) {
    const z = this.zone, P = this.map.zone.phases; if (z.phase >= P.length) return;
    const p = P[z.phase]; z.t -= dt;
    if (z.state === 'wait') {
      if (z.t <= 0) { z.state = 'shrink'; z.t = p.shrink; z.sr = z.r; z.scx = z.cx; z.scz = z.cz; }
    } else {
      const k = 1 - Math.max(0, z.t) / p.shrink;
      z.r = z.sr + (z.tr - z.sr) * k; z.cx = z.scx + (z.tcx - z.scx) * k; z.cz = z.scz + (z.tcz - z.scz) * k;
      if (z.t <= 0) { z.phase++; z.state = 'wait'; if (z.phase < P.length) { z.t = P[z.phase].wait; this.pickZone(); } }
    }
  }

  zoneMsg() {
    const z = this.zone, P = this.map.zone.phases;
    return { cx: z.cx, cz: z.cz, r: z.r, tcx: z.tcx, tcz: z.tcz, tr: z.tr, phase: z.phase, state: z.state, t: Math.max(0, z.t), dmg: P[Math.min(z.phase, P.length - 1)].dmg, final: z.phase >= P.length };
  }

  aliveCount() { let n = 0; for (const p of this.players.values()) if (p.alive) n++; return n; }

  join(ws, name) {
    if (ws.player) return;
    if (this.over || this.players.size === 0) this.reset();
    if (this.players.size >= MAX_PLAYERS) { ws.close(1013, 'sala cheia'); return; }
    const sp = this.spawnOrder[this.spawnN++ % this.spawnOrder.length];
    const p = {
      id: 'p' + nextId++, ws, room: this, name: String(name || 'Jogador').replace(/[<>&"']/g, '').slice(0, 12) || 'Jogador',
      x: sp.x, z: sp.z, y: 0, yaw: Math.atan2(-sp.x, -sp.z), hp: 100, sh: 0, alive: true, dead: false, moving: 0, kills: 0,
      dirty: true, lastHit: 0, shotBucket: 60, nadeAt: 0, throwAt: 0
    };
    this.players.set(p.id, p); ws.player = p;
    if (!this.firstJoin) this.firstJoin = Date.now();
    this.peak = Math.max(this.peak, this.players.size);
    send(ws, 'mapData', { map: this.map, spawn: { x: sp.x, z: sp.z } });
    send(ws, 'lootSync', [...this.lootTaken]);
    send(ws, 'zoneSync', this.zoneMsg());
    this.broadcastList();
    console.log(`[${this.name}] ${p.name} (${p.id}) entrou · ${this.players.size} na sala`);
  }

  leave(ws) {
    const p = ws.player; if (!p || this.players.get(p.id) !== p) return;
    this.players.delete(p.id); ws.player = null; p.alive = false;
    for (const r of this.players.values()) send(r.ws, 'playerState', this.stateOf(p));
    this.broadcastList();
    console.log(`[${this.name}] ${p.name} saiu · ${this.players.size} na sala`);
    if (this.players.size === 0) rooms.delete(this.name);
  }

  stateOf(p) { return { id: p.id, name: p.name, x: p.x, z: p.z, y: p.y, yaw: p.yaw, hp: p.hp, sh: p.sh, alive: p.alive, moving: p.moving }; }

  broadcastList() {
    for (const r of this.players.values()) {
      const list = [];
      for (const p of this.players.values()) if (p !== r) list.push({ id: p.id, name: p.name, alive: p.alive, kills: p.kills, x: p.x, z: p.z, yaw: p.yaw });
      send(r.ws, 'playersList', list);
    }
  }

  setState(p, d) {
    const R = this.map.radius + 3;
    p.x = clamp(num(d.x, p.x), -R, R); p.z = clamp(num(d.z, p.z), -R, R); p.y = clamp(num(d.y, 0), 0, 10);
    p.yaw = num(d.yaw, p.yaw); p.moving = d.moving ? 1 : 0;
    if (Date.now() - p.lastHit > 400) { p.hp = clamp(num(d.hp, p.hp), 0, 100); p.sh = clamp(num(d.sh, p.sh), 0, 50); } // logo após um tiro, vale a conta do servidor
    if (d.alive === false) p.alive = false;      // morreu para a zona/granada própria
    if (p.dead) p.alive = false;                 // quem o servidor matou não ressuscita
    p.dirty = true;
  }

  damage(v, att, dmg) {
    let r = dmg;
    if (v.sh > 0) { const a = Math.min(v.sh, r); v.sh -= a; r -= a; }
    v.hp -= r; v.lastHit = Date.now();
    if (v.hp <= 0) { v.hp = 0; v.alive = false; v.dead = true; att.kills++; }
    for (const rcv of this.players.values())
      send(rcv.ws, 'hit', { id: idFor(rcv, v.id), by: idFor(rcv, att.id), dmg, hp: v.hp, sh: v.sh, alive: v.alive });
  }

  shoot(p, d) {
    if (!p.alive || this.over) return;
    if (p.shotBucket < 1) return; p.shotBucket--;
    const x = num(d.x, p.x), z = num(d.z, p.z), yaw = num(d.yaw), dmg = clamp(num(d.dmg, 10), 1, 90);
    if (Math.hypot(x - p.x, z - p.z) > 8) return; // origem do tiro longe demais do jogador
    for (const r of this.players.values()) if (r !== p) send(r.ws, 'playerAction', { id: p.id, a: 'shoot', x, z, yaw });
    const wall = rayDist(this.map, x, z, yaw, 80), sn = Math.sin(yaw), cs = Math.cos(yaw);
    let best = null, bd = wall;
    for (const t of this.players.values()) {
      if (t === p || !t.alive) continue;
      const dx = t.x - x, dz = t.z - z, al = dx * sn + dz * cs, pp = Math.abs(dx * cs - dz * sn);
      if (al > 0 && al < bd && pp < .75) { bd = al; best = t; }
    }
    if (best) this.damage(best, p, dmg);
  }

  pickup(p, d) { // o primeiro a pedir leva o item; todos são avisados
    if (!p.alive || this.over) return;
    const i = Math.floor(num(d.i, -1)), it = this.map.loot[i];
    if (!it || this.lootTaken.has(i)) return;
    if (Math.hypot(it.x - p.x, it.z - p.z) > 3) return; // longe demais (folga para latência)
    this.lootTaken.add(i);
    for (const r of this.players.values()) send(r.ws, 'lootTaken', { i, by: idFor(r, p.id) });
  }

  nade(p, d) { // arremesso: os outros clientes simulam a granada para ver o voo e a explosão
    if (!p.alive || this.over) return;
    const now = Date.now(); if (now - p.throwAt < 500) return; p.throwAt = now;
    const x = num(d.x, p.x), z = num(d.z, p.z), v = n => clamp(num(n), -30, 30);
    if (Math.hypot(x - p.x, z - p.z) > 8) return;
    const msg = { id: p.id, x, y: clamp(num(d.y, 1.4), 0, 12), z, vx: v(d.vx), vy: v(d.vy), vz: v(d.vz), fuse: clamp(num(d.fuse, 2.5), .5, 3) };
    for (const r of this.players.values()) if (r !== p) send(r.ws, 'nade', msg);
  }

  blast(p, d) { // explosão de granada enviada por quem lançou (o dano nele mesmo o cliente já aplica)
    if (this.over) return;
    const now = Date.now(); if (now - p.nadeAt < 400) return; p.nadeAt = now;
    const x = num(d.x), z = num(d.z), dmg = clamp(num(d.dmg, 55), 1, 60), radius = clamp(num(d.radius, 5.5), 1, 6);
    for (const t of this.players.values()) {
      if (t === p || !t.alive) continue;
      const dx = t.x - x, dz = t.z - z, dist = Math.hypot(dx, dz);
      if (dist > radius) continue;
      if (dist > .5 && rayDist(this.map, x, z, Math.atan2(dx, dz), dist) < dist - .3) continue; // cobertura alta protege
      this.damage(t, p, dmg * (1 - dist / radius));
    }
  }

  tick(dt) {
    if (!this.started) {
      const n = this.players.size;
      if (this.expected) { // partida formada pela fila: espera todos terminarem de carregar (até 8 s)
        if (n >= this.expected || (n >= MIN_PLAYERS && this.firstJoin && Date.now() - this.firstJoin > 8000)) this.started = true;
      } else if (n >= MIN_PLAYERS) this.started = true;
    }
    if (this.started && !this.over) this.zoneTick(dt);
    if (!this.over && this.peak >= 2 && this.aliveCount() <= 1) { this.over = true; console.log(`[${this.name}] partida encerrada`); }
    for (const p of this.players.values()) p.shotBucket = Math.min(60, p.shotBucket + dt * 60);

    // posições: só envia quem mudou desde o último tick
    for (const r of this.players.values())
      for (const p of this.players.values()) if (p !== r && p.dirty) send(r.ws, 'playerState', this.stateOf(p));
    for (const p of this.players.values()) p.dirty = false;

    this.tickN++;
    if (this.tickN % 2 === 0) { const m = this.zoneMsg(); for (const r of this.players.values()) send(r.ws, 'zoneSync', m); } // 10 Hz
    if (this.tickN % 20 === 0) this.broadcastList();                                                                     // 1 Hz
  }
}

const rooms = new Map();
const roomOf = req => {
  let n = 'main';
  try { n = decodeURIComponent(new URL(req.url, 'http://x').pathname.slice(1)).toLowerCase().replace(/[^a-z0-9_-]/g, '').slice(0, 24) || 'main'; } catch (e) {}
  let r = rooms.get(n); if (!r) { r = new Room(n); rooms.set(n, r); }
  return r;
};

/* ================= FILA / MATCHMAKING ================= */
// Cliente manda 'queue' e fica no lobby. Quando há QUEUE_SIZE na fila, o servidor cria uma sala nova,
// avisa todos com 'matchFound' e cada cliente entra (join) assim que terminar de carregar.
const queue = [];
let matchN = 1;
const queueBroadcast = () => { for (const w of queue) send(w, 'queueStatus', { n: queue.length, need: QUEUE_SIZE }); };
function enqueue(ws, name) {
  if (ws.queued || ws.player || ws.room) return;
  ws.queued = true; ws.qname = String(name || 'Jogador').slice(0, 12);
  queue.push(ws);
  while (queue.length >= QUEUE_SIZE) {
    const group = queue.splice(0, QUEUE_SIZE);
    const room = new Room('m' + matchN++); room.expected = group.length; rooms.set(room.name, room);
    for (const w of group) { w.queued = false; w.room = room; send(w, 'matchFound', { room: room.name, players: group.length }); }
    setTimeout(() => { if (room.players.size === 0 && rooms.get(room.name) === room) rooms.delete(room.name); }, 30000); // ninguém entrou
    console.log(`[fila] partida ${room.name} formada com ${group.length} jogadores`);
  }
  queueBroadcast();
}
function dequeue(ws) {
  const i = queue.indexOf(ws); ws.queued = false;
  if (i >= 0) { queue.splice(i, 1); queueBroadcast(); }
}

/* ================= HTTP + WEBSOCKET ================= */
const server = http.createServer((req, res) => {
  if (req.url === '/' || req.url === '/health') {
    res.writeHead(200, { 'content-type': 'text/plain; charset=utf-8' });
    res.end(`Rift Royale server ok\nsalas: ${rooms.size}\njogadores: ${[...rooms.values()].reduce((n, r) => n + r.players.size, 0)}\n`);
  } else { res.writeHead(404); res.end('not found'); }
});

const wss = new WebSocketServer({ server, maxPayload: 4096 });
wss.on('connection', (ws, req) => {
  ws.isAlive = true; ws.player = null; ws.msgs = 0;
  ws.room = DIRECT_JOIN ? roomOf(req) : null; // sem DIRECT_JOIN, a sala só é atribuída pela fila
  ws.on('pong', () => { ws.isAlive = true; });
  ws.on('message', raw => {
    if (++ws.msgs > 300) { ws.close(1008, 'flood'); return; } // limite por segundo
    let m; try { m = JSON.parse(raw); } catch (e) { return; }
    if (!m || typeof m.t !== 'string') return;
    const d = m.d && typeof m.d === 'object' ? m.d : {};
    const room = ws.room;
    if (m.t === 'queue') { enqueue(ws, d.name); return; }
    if (m.t === 'unqueue') { dequeue(ws); return; }
    if (m.t === 'join') { if (room) room.join(ws, d.name); return; }
    const p = ws.player; if (!p) return;
    if (m.t === 'playerState') room.setState(p, d);
    else if (m.t === 'pickup') room.pickup(p, d);
    else if (m.t === 'nade') room.nade(p, d);
    else if (m.t === 'playerAction') { if (d.a === 'shoot') room.shoot(p, d); else if (d.a === 'grenade') room.blast(p, d); }
  });
  ws.on('close', () => { dequeue(ws); if (ws.room) ws.room.leave(ws); });
  ws.on('error', () => {});
});

setInterval(() => { for (const ws of wss.clients) ws.msgs = 0; }, 1000);
setInterval(() => { for (const r of rooms.values()) r.tick(.05); }, 50);
setInterval(() => { for (const ws of wss.clients) { if (!ws.isAlive) { ws.terminate(); continue; } ws.isAlive = false; try { ws.ping(); } catch (e) {} } }, 25000);

server.listen(PORT, () => console.log(`Rift Royale server na porta ${PORT} · fila de ${QUEUE_SIZE} jogador(es)${DIRECT_JOIN ? ' · entrada direta ativa' : ''}`));
