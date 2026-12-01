import * as THREE from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { EffectComposer } from 'three/addons/postprocessing/EffectComposer.js';
import { RenderPass } from 'three/addons/postprocessing/RenderPass.js';
import { UnrealBloomPass } from 'three/addons/postprocessing/UnrealBloomPass.js';
import { OutputPass } from 'three/addons/postprocessing/OutputPass.js';
import * as SkeletonUtils from 'three/addons/utils/SkeletonUtils.js';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';

/* ============ TURBO RUSH · core ============ */
const CFG = { VERSION: '1.0.1' };
const TOUCH = ('ontouchstart' in window) || (navigator.maxTouchPoints > 0);
const $ = (id) => document.getElementById(id);
const TAU = Math.PI * 2;
const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
const lerp = (a, b, t) => a + (b - a) * t;
const fin = (v, d = 0) => (Number.isFinite(v) ? v : d);
const damp = (a, b, k, dt) => a + (b - a) * (1 - Math.exp(-k * dt));
const mod = (a, n) => ((a % n) + n) % n;
const sgn = (v) => (v < 0 ? -1 : 1);
function mulberry(seed) {
  let a = seed >>> 0;
  return function () { a = (a + 0x6D2B79F5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
const pick = (r, arr) => arr[Math.floor(r() * arr.length) % arr.length];
const fmtTime = (t) => { if (!Number.isFinite(t) || t <= 0) return '--:--.--'; const m = Math.floor(t / 60), s = t - m * 60; return m + ':' + (s < 10 ? '0' : '') + s.toFixed(2); };

/* ---------- save data ---------- */
const SAVE_KEY = 'turborush.save.v1';
const DEFAULT_SAVE = {
  coins: 800, driver: 0, car: 0, paint: 0, ownedCars: [0, 1], ownedTracks: [0, 1], upg: {}, best: {}, wins: 0, races: 0,
  set: { quality: 'auto', sound: true, tilt: false, cam: 0, fps: false, auto: TOUCH, kmh: true, qv: 1 },
};
function loadSave() {
  let s = null;
  try { s = JSON.parse(localStorage.getItem(SAVE_KEY)); } catch (e) { s = null; }
  const o = JSON.parse(JSON.stringify(DEFAULT_SAVE));
  if (s && typeof s === 'object') { for (const k in o) if (s[k] !== undefined) o[k] = (typeof o[k] === 'object' && !Array.isArray(o[k]) && o[k]) ? Object.assign(o[k], s[k]) : s[k]; }
  return o;
}
const SAVE = loadSave();
function save() { try { localStorage.setItem(SAVE_KEY, JSON.stringify(SAVE)); } catch (e) { /* storage blocked */ } }

/* ---------- quality tiers ---------- */
const QUAL = {
  low:    { pr: 1.0, shadows: false, post: false, traffic: 22, props: 0.45, parts: 140, spot: false, lights: 24, far: 650, env: false },
  medium: { pr: 1.25, shadows: false, post: false, traffic: 34, props: 0.75, parts: 260, spot: true, lights: 60, far: 900, env: true },
  high:   { pr: 2.0, shadows: true, post: true, traffic: 44, props: 1.0, parts: 420, spot: true, lights: 140, far: 1300, env: true },
};
function autoQuality() {
  const mem = navigator.deviceMemory || 4, cores = navigator.hardwareConcurrency || 4;
  if (TOUCH) return (mem >= 8 && cores >= 8) ? 'medium' : 'low';
  return (mem >= 8 && cores >= 8) ? 'high' : 'medium';
}
function curQ() { const k = SAVE.set.quality === 'auto' ? autoQuality() : SAVE.set.quality; return QUAL[k] ? k : 'medium'; }

/* ---------- geometry builder (merged static meshes) ---------- */
class GB {
  constructor() { this.p = []; this.n = []; this.c = []; this.u = []; this.i = []; this.v = 0; }
  quad(a, b, c, d, col, uv) {
    // a,b,c,d counter-clockwise seen from the front; uv = [u0,v0,u1,v1]
    const ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2], vx = d[0] - a[0], vy = d[1] - a[1], vz = d[2] - a[2];
    let nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx; const l = Math.hypot(nx, ny, nz) || 1; nx /= l; ny /= l; nz /= l;
    const q = uv || [0, 0, 1, 1];
    const P = [a, b, c, d], U = [[q[0], q[1]], [q[2], q[1]], [q[2], q[3]], [q[0], q[3]]];
    for (let k = 0; k < 4; k++) { this.p.push(P[k][0], P[k][1], P[k][2]); this.n.push(nx, ny, nz); this.c.push(col[0], col[1], col[2]); this.u.push(U[k][0], U[k][1]); }
    this.i.push(this.v, this.v + 1, this.v + 2, this.v, this.v + 2, this.v + 3); this.v += 4;
  }
  box(cx, cy, cz, sx, sy, sz, col, ry = 0, tile = 0, topCol = null) {
    // centre cx,cy,cz (cy = centre height); sx,sy,sz full sizes; ry yaw; tile = metres per texture repeat (0 = unit uv)
    const hx = sx / 2, hy = sy / 2, hz = sz / 2, c = Math.cos(ry), s = Math.sin(ry);
    const T = (x, y, z) => [cx + x * c + z * s, cy + y, cz - x * s + z * c];
    const A = T(-hx, -hy, hz), B = T(hx, -hy, hz), C = T(hx, hy, hz), D = T(-hx, hy, hz), E = T(-hx, -hy, -hz), F = T(hx, -hy, -hz), G = T(hx, hy, -hz), H = T(-hx, hy, -hz);
    const k = tile > 0 ? 1 / tile : 1;
    const ux = tile > 0 ? sx * k : 1, uz = tile > 0 ? sz * k : 1, uy = tile > 0 ? sy * k : 1;
    this.quad(A, B, C, D, col, [0, 0, ux, uy]); // +z
    this.quad(F, E, H, G, col, [0, 0, ux, uy]); // -z
    this.quad(B, F, G, C, col, [0, 0, uz, uy]); // +x
    this.quad(E, A, D, H, col, [0, 0, uz, uy]); // -x
    this.quad(D, C, G, H, topCol || col, [0, 0, ux, uz]); // top
    this.quad(E, F, B, A, col, [0, 0, ux, uz]); // bottom
  }
  cyl(cx, cy0, cz, r, h, seg, col, rTop = null) {
    const r2 = rTop === null ? r : rTop;
    for (let i = 0; i < seg; i++) {
      const a0 = i / seg * TAU, a1 = (i + 1) / seg * TAU;
      const A = [cx + Math.cos(a0) * r, cy0, cz + Math.sin(a0) * r], B = [cx + Math.cos(a1) * r, cy0, cz + Math.sin(a1) * r];
      const C = [cx + Math.cos(a1) * r2, cy0 + h, cz + Math.sin(a1) * r2], D = [cx + Math.cos(a0) * r2, cy0 + h, cz + Math.sin(a0) * r2];
      this.quad(B, A, D, C, col, [i / seg, 0, (i + 1) / seg, 1]);
    }
  }
  build() {
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.Float32BufferAttribute(this.p, 3));
    g.setAttribute('normal', new THREE.Float32BufferAttribute(this.n, 3));
    g.setAttribute('color', new THREE.Float32BufferAttribute(this.c, 3));
    g.setAttribute('uv', new THREE.Float32BufferAttribute(this.u, 2));
    g.setIndex(this.v > 65535 ? new THREE.Uint32BufferAttribute(this.i, 1) : new THREE.Uint16BufferAttribute(this.i, 1));
    g.computeBoundingSphere(); g.computeBoundingBox();
    return g;
  }
  get empty() { return this.v === 0; }
}
const hex3 = (h) => { const c = new THREE.Color(h); return [c.r, c.g, c.b]; };
const mulCol = (c, f) => [c[0] * f, c[1] * f, c[2] * f];

/* ---------- canvas texture helper ---------- */
function canvasTex(w, h, draw, srgb = true, rep = null) {
  const cv = document.createElement('canvas'); cv.width = w; cv.height = h; const g = cv.getContext('2d'); draw(g, w, h);
  const t = new THREE.CanvasTexture(cv); if (srgb) t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 4;
  if (rep) { t.wrapS = t.wrapT = THREE.RepeatWrapping; t.repeat.set(rep[0], rep[1]); }
  return t;
}

/* ---------- global state ---------- */
const G = { mode: 'boot', paused: false, dyn: 1, time: 0, ready: false, q: 'medium', loading: 0 };
/* ============ data: drivers, cars, tracks, items ============ */
const DRIVERS = [
  { id: 'rex', name: 'REX BLAZE', title: 'Stunt Legend', file: 'hero', anim: 'Standing Idle', h: 1.85, perk: 'Drift boosts last 40% longer', mods: { drift: 1.4 }, bio: 'Jumps first, brakes never.', col: '#ff7a18' },
  { id: 'vega', name: 'OFFICER VEGA', title: 'Highway Patrol', file: 'cop', anim: 'Breathing Idle', h: 1.8, perk: 'Shield lasts 50% longer, tougher in crashes', mods: { shield: 1.5, impact: 0.8 }, bio: 'Knows every shortcut and every ticket.', col: '#3da5ff' },
  { id: 'mia', name: 'MIA VOLT', title: 'Nitro Engineer', file: 'mannequin', anim: 'Idle_Loop', h: 1.7, suit: '#ff2d9a', trim: '#19e3ff', helmet: '#19e3ff', perk: 'Nitro recharges 35% faster', mods: { nitroRegen: 1.35 }, bio: 'Built her own turbo. Twice.', col: '#ff2d9a' },
  { id: 'boris', name: 'BORIS TANK', title: 'Heavy Hitter', file: 'mannequin', anim: 'Dance_Loop', h: 1.95, suit: '#ff8a00', trim: '#222831', helmet: '#222831', perk: 'Loses far less speed in crashes', mods: { impact: 0.5 }, bio: 'Walls are just suggestions.', col: '#ff8a00' },
  { id: 'zed', name: 'ZED LUCKY', title: 'High Roller', file: 'mannequin', anim: 'Idle_Loop', h: 1.78, suit: '#17c964', trim: '#ffd23f', helmet: '#ffd23f', perk: 'Better power-ups and a stronger coin magnet', mods: { luck: 1, magnet: 1.6 }, bio: 'Never reads the odds.', col: '#17c964' },
];

const CARS = [
  { id: 'kaze', name: 'KAZE 74', cls: 'RETRO GT', file: 'bluecar', paintable: true, len: 4.55, vmax: 74, acc: 19.5, hnd: 1.0, nit: 1.0, stats: [74, 90, 70], desc: 'Lightweight classic coupe. Razor sharp in the corners.', price: 0 },
  { id: 'apex', name: 'APEX GT', cls: 'MUSCLE', file: 'car2', paintable: false, len: 4.8, vmax: 80, acc: 21, hnd: 0.86, nit: 1.1, stats: [88, 68, 82], desc: 'Big power, big spoiler. Fast on the straights, wild in the bends.', price: 0 },
];
const PAINTS = ['#2f6fb0', '#d62839', '#f7b32b', '#1fa97a', '#ff5ea8', '#e8eaf0', '#2b2d42', '#ff7a18'];

const UPG = [
  { id: 'eng', name: 'ENGINE', desc: '+3.5% top speed & acceleration' },
  { id: 'nit', name: 'NITRO', desc: '+10% nitro tank & recharge' },
  { id: 'hnd', name: 'HANDLING', desc: '+4% steering & grip' },
];
const UPG_MAX = 5;
const upgCost = (lvl) => Math.round(260 * Math.pow(lvl + 1, 1.55));
function upgLevel(carIdx, id) { return (SAVE.upg[carIdx + ':' + id] | 0); }

const TRACKS = [
  { id: 'neon', name: 'NEON HARBOR RUN', sub: 'Night city viaduct', theme: 'city', price: 0, diff: 1, laps: 3, seed: 11,
    shape: { R: 640, ax: 1.32, az: 0.84, h: [[2, 0.22, 0.7], [3, 0.15, 2.0], [5, 0.075, 0.3], [8, 0.02, 1.4]] }, rng: 11,
    sky: ['#05030f', '#140a34', '#5a1e6e', '#e0457b'], fog: '#150a2c', fogD: 0.0021, sun: '#8fa0ff', sunI: 0.9, hemi: ['#4a50b8', '#1a1030'], hemiI: 1.6, exposure: 1.05, stars: true, wet: true, sunAz: 4.0, sunEl: 0.5, ground: '#0b0c16', lampC: '#ffb25a', hazard: 1.0 },
  { id: 'coast', name: 'SUNSET COAST', sub: 'Golden hour sea highway', theme: 'coast', price: 0, diff: 2, laps: 3, seed: 7,
    shape: { R: 700, ax: 1.35, az: 0.82, h: [[2, 0.22, 2.4], [3, 0.14, 0.9], [4, 0.08, 1.7], [6, 0.045, 0.5]] }, rng: 29,
    sky: ['#2a5a96', '#e9a15c', '#ff7a45', '#ffd08a'], fog: '#e9a46a', fogD: 0.0014, sun: '#ffb070', sunI: 2.2, hemi: ['#9bc1ff', '#b8793c'], hemiI: 0.85, exposure: 1.0, stars: false, wet: false, sunAz: 1.1, sunEl: 0.16, ground: '#2a6f8c', lampC: '#ffe0a0', hazard: 1.2 },
  { id: 'canyon', name: 'RED CANYON RUSH', sub: 'Desert canyon, zero mercy', theme: 'canyon', price: 1800, diff: 3, laps: 3, seed: 5,
    shape: { R: 740, ax: 1.30, az: 0.86, h: [[2, 0.23, 1.2], [3, 0.16, 0.2], [5, 0.09, 2.2], [7, 0.04, 1.1]] }, rng: 53,
    sky: ['#3d7bd4', '#9cc5ee', '#ffe2b8', '#ffefd2'], fog: '#e8c9a0', fogD: 0.0013, sun: '#fff1d6', sunI: 2.6, hemi: ['#bcd8ff', '#c07a4a'], hemiI: 0.9, exposure: 1.02, stars: false, wet: false, sunAz: 2.3, sunEl: 0.85, ground: '#9a5b34', lampC: '#ffffff', hazard: 1.45 },
];

const ITEMS = {
  rocket: { name: 'HOMING ROCKET', col: '#ff4d3d', w: 26 },
  shield: { name: 'SHIELD', col: '#3da5ff', w: 20 },
  oil: { name: 'OIL SLICK', col: '#8a6a3a', w: 18 },
  shock: { name: 'SHOCKWAVE', col: '#b46bff', w: 14 },
  magnet: { name: 'COIN MAGNET', col: '#ffd23f', w: 12 },
  mega: { name: 'MEGA NITRO', col: '#19e3ff', w: 10 },
};
const ITEM_KEYS = Object.keys(ITEMS);
function rollItem(rng, rank, luck) {
  // trailing racers get stronger items
  const w = {}; let tot = 0;
  for (const k of ITEM_KEYS) {
    let x = ITEMS[k].w;
    if (k === 'rocket') x *= rank === 0 ? 0.35 : 1 + rank * 0.18;
    if (k === 'oil') x *= rank === 0 ? 1.6 : 0.8;
    if (k === 'mega') x *= 0.6 + rank * 0.35 + (luck ? 1.2 : 0);
    if (k === 'shock') x *= rank === 0 ? 0.5 : 1;
    if (luck && (k === 'rocket' || k === 'shield')) x *= 1.4;
    w[k] = x; tot += x;
  }
  let r = rng() * tot;
  for (const k of ITEM_KEYS) { r -= w[k]; if (r <= 0) return k; }
  return 'shield';
}

const ROAD = { W: 22, HALF: 11, LANES: [-8.8, -4.4, 0, 4.4, 8.8], LIM: 10.0 };
const CARBOX = { HL: 2.3, HW: 0.95 };
const AINAMES = ['NOVA', 'KAIJU', 'RAVEN', 'DRIFTER', 'SPARK', 'TITAN', 'ECHO', 'GHOST', 'VIPER', 'COMET'];
/* ============ track geometry (pure maths, no three.js) ============ */
class Track {
  constructor(def) {
    this.def = def;
    const sh = def.shape, N = 5000, pts = [];
    for (let i = 0; i < N; i++) {
      const th = i / N * TAU; let r = 1;
      for (const h of sh.h) r += h[1] * Math.sin(h[0] * th + h[2]);
      r *= sh.R; pts.push([r * Math.cos(th) * sh.ax, r * Math.sin(th) * sh.az]);
    }
    const cum = [0];
    for (let i = 1; i <= N; i++) { const a = pts[i - 1], b = pts[i % N]; cum.push(cum[i - 1] + Math.hypot(b[0] - a[0], b[1] - a[1])); }
    const total = cum[N], M = Math.round(total / 3);
    this.M = M; this.ds = total / M; this.L = total;
    let px = new Float32Array(M), pz = new Float32Array(M), j = 0;
    for (let i = 0; i < M; i++) {
      const s = i * this.ds; while (cum[j + 1] < s) j++;
      const f = (s - cum[j]) / (cum[j + 1] - cum[j] || 1), a = pts[j], b = pts[(j + 1) % N];
      px[i] = lerp(a[0], b[0], f); pz[i] = lerp(a[1], b[1], f);
    }
    // tangents, then curvature (positive = turning toward the right vector r = (-tz, tx)), smoothed
    const tx0 = new Float32Array(M), tz0 = new Float32Array(M);
    for (let i = 0; i < M; i++) { const a = (i + M - 1) % M, b = (i + 1) % M; const dx = px[b] - px[a], dz = pz[b] - pz[a], l = Math.hypot(dx, dz) || 1; tx0[i] = dx / l; tz0[i] = dz / l; }
    const k = new Float32Array(M);
    for (let i = 0; i < M; i++) { const a = (i + M - 3) % M, b = (i + 3) % M; k[i] = ((tx0[b] - tx0[a]) * -tz0[i] + (tz0[b] - tz0[a]) * tx0[i]) / (6 * this.ds); }
    const ks = new Float32Array(M);
    for (let i = 0; i < M; i++) { let s = 0; for (let w = -4; w <= 4; w++) s += k[(i + w + M) % M]; ks[i] = s / 9; }
    // choose the start: the straightest 360 m window
    const W = Math.round(360 / this.ds); let best = 1e9, bi = 0;
    for (let i = 0; i < M; i += 3) { let s = 0; for (let w = 0; w < W; w += 4) s += Math.abs(ks[(i + w) % M]); if (s < best) { best = s; bi = i; } }
    const rot = (a) => { const o = new Float32Array(M); for (let i = 0; i < M; i++) o[i] = a[(i + bi) % M]; return o; };
    this.x = rot(px); this.z = rot(pz); this.k = rot(ks); this.tx = rot(tx0); this.tz = rot(tz0);
    // heights (periodic)
    const L = this.L, y = new Float32Array(M), H1 = 9 + (def.diff || 1) * 1.5, H2 = 3.2, ph = (def.seed || 1) * 1.7;
    for (let i = 0; i < M; i++) { const u = i * this.ds / L * TAU; y[i] = 18 + H1 * Math.sin(2 * u + ph) + H2 * Math.sin(5 * u + ph * 2.3); }
    const fl = Math.round(260 / this.ds); // level start grid
    for (let i = 0; i < M; i++) { const a = Math.min(i, M - i); if (a < fl) { const t = a / fl; y[i] = lerp(y[0], y[i], t * t * (3 - 2 * t)); } }
    this.y = y; this.sl = new Float32Array(M);
    for (let i = 0; i < M; i++) { const a = (i + M - 1) % M, b = (i + 1) % M; this.sl[i] = (y[b] - y[a]) / (2 * this.ds); }
    this.minR = 1e9; for (let i = 0; i < M; i++) this.minR = Math.min(this.minR, 1 / (Math.abs(this.k[i]) + 1e-6));
  }
  at(s, o) {
    o = o || {}; const f0 = mod(s, this.L) / this.ds, i = Math.floor(f0) % this.M, f = f0 - Math.floor(f0), j = (i + 1) % this.M;
    o.x = lerp(this.x[i], this.x[j], f); o.z = lerp(this.z[i], this.z[j], f); o.y = lerp(this.y[i], this.y[j], f);
    let tx = lerp(this.tx[i], this.tx[j], f), tz = lerp(this.tz[i], this.tz[j], f); const l = Math.hypot(tx, tz) || 1; tx /= l; tz /= l;
    o.tx = tx; o.tz = tz; o.rx = -tz; o.rz = tx; o.k = lerp(this.k[i], this.k[j], f); o.sl = lerp(this.sl[i], this.sl[j], f); return o;
  }
  pos(s, d, o) { o = this.at(s, o); o.x += o.rx * d; o.z += o.rz * d; return o; }
  /** minimum distance between far-apart parts of the loop (sanity check) */
  clearance() {
    const cell = 260, map = new Map(); let best = 1e9;
    const key = (a, b) => a + ',' + b;
    for (let i = 0; i < this.M; i += 2) { const k = key(Math.floor(this.x[i] / cell), Math.floor(this.z[i] / cell)); if (!map.has(k)) map.set(k, []); map.get(k).push(i); }
    for (let i = 0; i < this.M; i += 4) {
      const cx = Math.floor(this.x[i] / cell), cz = Math.floor(this.z[i] / cell);
      for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) { const l = map.get(key(cx + a, cz + b)); if (!l) continue; for (const j of l) { let di = Math.abs(i - j); di = Math.min(di, this.M - di); if (di * this.ds < 500) continue; best = Math.min(best, Math.hypot(this.x[i] - this.x[j], this.z[i] - this.z[j])); } }
    }
    return best;
  }
}

/* ---------- road events: obstacles, pickups, ramps, traffic ---------- */
function makeLayout(trk, def) {
  const r = mulberry(def.rng || 1), L = trk.L, haz = def.hazard || 1, LN = ROAD.LANES;
  const lay = { L, obst: [], boxes: [], coins: [], ramps: [], zones: [], traffic: [], oil: [], rollers: [], signs: [] };
  const lane = () => Math.floor(r() * 5);
  const pickRow = (s) => {
    const used = new Set(); const n = 3;
    while (used.size < n) used.add(lane());
    for (const l of used) lay.boxes.push({ t: 'item', s: s + (r() - 0.5) * 6, d: LN[l], on: true, rs: 0 });
  };
  const coinLine = (s, l, n, h) => { for (let i = 0; i < n; i++) lay.coins.push({ s: s + i * 8, d: LN[l], h: h ? Math.sin(i / (n - 1) * Math.PI) * h : 0, on: true }); };
  let s = 460, last = '', guard = 0;
  while (s < L - 560 && guard++ < 80) {
    pickRow(s); if (r() < 0.65) coinLine(s + 40, lane(), 8); s += 160 + r() * 90;
    const w = { onc: last === 'onc' ? 0 : 2.2 * haz, cons: 3 * haz, barrel: last === 'barrel' ? 0 : 2 * haz, ramp: 2.2, calm: 0.8 };
    let tot = 0; for (const k in w) tot += w[k]; let x = r() * tot, ev = 'calm'; for (const k in w) { x -= w[k]; if (x <= 0) { ev = k; break; } }
    last = ev;
    if (ev === 'onc') {
      const len = 520 + r() * 220; lay.zones.push({ t: 'onc', s0: s, s1: s + len });
      for (let q = s + 40; q < s + len - 60; q += 130 + r() * 50) { lay.boxes.push({ t: 'nitro', s: q, d: LN[r() < 0.5 ? 0 : 1], on: true, rs: 0 }); coinLine(q + 20, r() < 0.5 ? 0 : 1, 6); }
      const nOnc = Math.round(len / 105);
      for (let q = 0; q < nOnc; q++) lay.traffic.push({ s: s + 40 + (q + r() * 0.8) * (len - 80) / nOnc, d: LN[q % 2], v: -(34 + r() * 14), dir: -1, kind: Math.floor(r() * 3), col: Math.floor(r() * 8), z0: s, z1: s + len });
      s += len;
    } else if (ev === 'cons') {
      const len = 150; lay.zones.push({ t: 'cons', s0: s, s1: s + len });
      const nb = 2 + (r() < 0.5 ? 1 : 0), blocked = new Set(); while (blocked.size < nb) blocked.add(lane());
      const second = new Set(); const open1 = [0, 1, 2, 3, 4].filter((l) => !blocked.has(l)); // second row blocks a different set but leaves one open
      while (second.size < nb) second.add(lane()); if (second.size === 5) second.clear();
      for (let l = 0; l < 5; l++) {
        if (blocked.has(l)) lay.obst.push({ t: 'barrier', s: s + 70, d: LN[l], hl: 1.1, hw: 1.95, on: true });
        if (second.has(l) && !(open1.length === 1 && l === open1[0])) lay.obst.push({ t: 'barrier', s: s + 112, d: LN[l], hl: 1.1, hw: 1.95, on: true });
      }
      for (let q = 0; q < 12; q++) { const ss = s + q * 5; const l = lane(); if (!blocked.has(l)) lay.obst.push({ t: 'cone', s: ss, d: LN[l] + (r() < 0.5 ? -2.2 : 2.2) * 0.98, hl: 0.4, hw: 0.4, on: true }); }
      for (let l = 0; l < 4; l++) for (let q = 0; q < 10; q++) if (blocked.has(l) !== blocked.has(l + 1) || second.has(l) !== second.has(l + 1)) lay.obst.push({ t: 'cone', s: s + 8 + q * 7, d: (LN[l] + LN[l + 1]) / 2, hl: 0.4, hw: 0.4, on: true });
      lay.signs.push({ t: 'arrow', s: s - 25, d: 0 }); lay.boxes.push({ t: 'item', s: s + len + 30, d: LN[lane()], on: true, rs: 0 });
      s += len;
    } else if (ev === 'barrel') {
      const len = 260; lay.zones.push({ t: 'barrel', s0: s, s1: s + len });
      for (let q = 0; q < 4; q++) lay.rollers.push({ s: s + 40 + q * 55, d: (r() - 0.5) * 16, vd: (r() < 0.5 ? -1 : 1) * (3.2 + r() * 2.6), hl: 0.55, hw: 0.55, on: true, t: 'roller', z0: s, z1: s + len });
      for (let q = 0; q < 3; q++) lay.oil.push({ s: s + 30 + r() * (len - 60), d: LN[lane()] + (r() - 0.5) * 2, hl: 3.6, hw: 2.4, t: 'oil' });
      lay.signs.push({ t: 'barrelwarn', s: s - 30, d: 0 }); s += len;
    } else if (ev === 'ramp') {
      const l = 1 + Math.floor(r() * 3); lay.ramps.push({ s: s, d: LN[l], len: 16, hw: 3.4, h: 1.9 });
      coinLine(s + 22, l, 9, 3.4); lay.boxes.push({ t: 'nitro', s: s + 60, d: LN[l], on: true, rs: 0 });
      s += 90;
    }
    s += 130 + r() * 200;
  }
  // forward traffic: lanes 2..4 only (left two lanes are the fast, risky lanes)
  const nT = Math.round(L / 160);
  for (let q = 0; q < nT; q++) {
    const l = 2 + Math.floor(r() * 3), ts = 380 + r() * (L - 520);
    let ok = true; for (const t of lay.traffic) if (t.dir > 0 && t.d === LN[l] && Math.abs(t.s - ts) < 70) ok = false; if (!ok) continue;
    lay.traffic.push({ s: ts, d: LN[l], v: 27 + r() * 12, dir: 1, kind: Math.floor(r() * 3), col: Math.floor(r() * 8) });
  }
  lay.obst.sort((a, b) => a.s - b.s); lay.zones.sort((a, b) => a.s0 - b.s0);
  lay.obst.forEach((o, i) => { o.id = i; }); lay.boxes.forEach((o, i) => { o.id = i; }); lay.coins.forEach((o, i) => { o.id = i; });
  lay.traffic.forEach((t, i) => { t.id = i; t.hl = t.kind === 2 ? 4.2 : t.kind === 1 ? 2.7 : 2.3; t.hw = t.kind === 2 ? 1.2 : 1.0; });
  return lay;
}
/** vertical offset of the road surface from ramps */
function rampH(lay, s, d) {
  const L = lay.L;
  for (const rp of lay.ramps) {
    let ds = s - rp.s; if (L) { ds = mod(ds + L / 2, L) - L / 2; }
    if (ds >= 0 && ds <= rp.len && Math.abs(d - rp.d) < rp.hw) return rp.h * ds / rp.len;
  }
  return 0;
}
function zoneAt(lay, s, L) { s = mod(s, L); for (const z of lay.zones) if (s >= z.s0 && s <= z.s1) return z; return null; }
function zoneAhead(lay, s, L, dist) { s = mod(s, L); for (const z of lay.zones) { const a = z.s0 - s; if (a > 0 && a < dist) return z; } return null; }
/* ============ driving simulation (track-relative / Frenet frame, no three.js) ============ */
function newCar(o) {
  return Object.assign({
    kind: 'ai', name: '', s: 0, prog: 0, d: 0, vs: 0, vd: 0, psi: 0, y: 0, vy: 0, air: false, gy: 0,
    steer: 0, thr: 0, brk: 0, sIn: 0, drift: false, driftT: 0, boostT: 0, boostMax: 1, nitro: 35, nitroOn: false,
    spin: 0, spinAng: 0, invuln: 0, shield: 0, magnet: 0, mega: 0, slow: 0, slick: 0, item: null, itemT: 0,
    lap: 0, finished: false, finishT: 0, rank: 0, wheel: 0, roll: 0, pitch: 0, scrape: 0, hitFx: 0,
    st: { vmax: 74, acc: 19.5, hnd: 1, nitroCap: 100, nitroRegen: 1, drift: 1, shield: 1, impact: 1, luck: 0, magnet: 1 },
    coins: 0, hitsTaken: 0, speed: 0, slip: 0, lastNear: -9, gear: 1,
  }, o);
}
const _tp = {};
const SIM = { g: 24, wallBounce: 0.28 };

function stepCar(c, inp, trk, lay, dt) {
  const P = trk.at(c.s, _tp), om = P.k * c.vs;
  // --- timers
  c.spin = Math.max(0, c.spin - dt); c.invuln = Math.max(0, c.invuln - dt); c.shield = Math.max(0, c.shield - dt);
  c.magnet = Math.max(0, c.magnet - dt); c.mega = Math.max(0, c.mega - dt); c.slow = Math.max(0, c.slow - dt); c.slick = Math.max(0, c.slick - dt);
  c.boostT = Math.max(0, c.boostT - dt); c.hitFx = Math.max(0, c.hitFx - dt);
  let thr = inp.thr, brk = inp.brk, steerT = inp.steer;
  if (c.spin > 0) { thr = 0; brk = 0.3; steerT = 0; }
  if (c.finished) { thr = 0; brk = 0.35; steerT = 0; }
  // smoothed steering (keyboard friendly)
  const rate = Math.abs(steerT) > Math.abs(c.sIn) || steerT * c.sIn < 0 ? 6.5 : 9;
  c.sIn = inp.analog ? steerT : damp(c.sIn, steerT, rate, dt);
  let steer = c.sIn;
  if (c.slick > 0) steer += Math.sin(c.slick * 22) * 0.35;
  // --- velocity components in heading frame
  const cp = Math.cos(c.psi), sp = Math.sin(c.psi);
  let vf = c.vs * cp + c.vd * sp, vl = -c.vs * sp + c.vd * cp;
  const speed = Math.hypot(c.vs, c.vd); c.speed = speed;
  // --- nitro
  const wantN = !!inp.nitro && c.spin <= 0 && vf > 6 && (c.nitro > 0.5 || c.mega > 0);
  c.nitroOn = wantN;
  if (wantN && c.mega <= 0) c.nitro = Math.max(0, c.nitro - 31 * dt);
  const nb = wantN ? 1 : 0, bb = c.boostT > 0 ? 1 : 0;
  const slowF = c.slow > 0 ? 0.62 : 1;
  const vmaxE = c.st.vmax * (1 + 0.28 * nb + 0.07 * bb * c.boostMax) * slowF;
  // --- longitudinal
  if (!c.air) {
    let a = 0;
    if (thr > 0) { const r = clamp(vf / vmaxE, 0, 1.2); a = c.st.acc * (1 + 0.65 * nb + 1.1 * bb) * (1 - Math.pow(r, 2.3)) * thr; if (r >= 1) a = -(r - 1) * 30; }
    if (brk > 0) { if (vf > 0.5) a -= 44 * brk; else a -= 10 * brk; }
    a -= (0.35 + 0.0005 * vf * vf) * (thr > 0 ? 0.7 : 1.3) * sgn(vf);
    if (c.slick > 0) a -= 3;
    vf += a * dt; vf = Math.max(vf, -9);
    // lateral grip
    let grip = 9.5 * (0.9 + 0.1 * c.st.hnd);
    if (c.drift) { grip = 2.5; const slip = Math.abs(Math.atan2(vl, Math.max(vf, 1))); if (slip > 0.85) grip = 7.5; }
    if (c.slick > 0) grip = 1.4;
    vl *= Math.exp(-grip * dt);
    vf -= Math.abs(vl) * 0.12 * dt * 8 * (c.drift ? 0.5 : 1); // scrub
  }
  // --- drift state & charge
  const slipA = Math.atan2(vl, Math.max(Math.abs(vf), 1)); c.slip = slipA;
  if (!c.air && c.spin <= 0 && !c.finished) {
    if (!c.drift && inp.drift && vf > 24 && Math.abs(c.sIn) > 0.2) { c.drift = true; c.driftT = 0; c.driftDir = sgn(c.sIn); }
    if (!c.drift && inp.brkDrift && vf > 34 && Math.abs(c.sIn) > 0.55) { c.drift = true; c.driftT = 0; c.driftDir = sgn(c.sIn); }
  }
  if (c.drift) {
    if (c.air || c.spin > 0 || vf < 15 || !(inp.drift || inp.brkDrift)) {
      if (c.driftT > 0.9 && vf > 15) { const lvl = c.driftT > 3.4 ? 3 : c.driftT > 2.0 ? 2 : 1; c.boostT = Math.max(c.boostT, (0.55 + lvl * 0.55) * c.st.drift); c.boostMax = 0.8 + lvl * 0.25; c.boostLvl = lvl; c.nitro = Math.min(c.st.nitroCap, c.nitro + lvl * 8); c.driftEnd = lvl; } else c.driftEnd = 0;
      c.drift = false; c.driftT = 0;
    } else if (Math.abs(slipA) > 0.09) { c.driftT += dt; c.nitro = Math.min(c.st.nitroCap, c.nitro + 9 * c.st.nitroRegen * dt); }
  }
  // passive nitro regen
  if (!wantN && c.mega <= 0) c.nitro = Math.min(c.st.nitroCap, c.nitro + 1.8 * c.st.nitroRegen * dt * (vf > 20 ? 1 : 0.3));
  if (c.mega > 0) c.nitro = c.st.nitroCap;
  // --- steering / yaw
  const av = Math.abs(vf);
  let yawMax = c.st.hnd * (1.62 / (1 + Math.pow(av / 28, 1.7))) + 0.17;
  if (c.drift) yawMax *= 1.34;
  yawMax *= clamp(av / 6, 0, 1);
  let yaw = steer * yawMax * (vf < -0.5 ? -1 : 1);
  if (!c.air) yaw += om * (Math.abs(steer) < 0.05 ? 0.72 : 0.3);
  if (c.spin > 0) { c.spinAng += (TAU / 1.0) * dt * (c.spinDir || 1); }
  else c.spinAng = damp(c.spinAng, 0, 9, dt);
  if (c.air) yaw = steer * 0.35;
  c.psi += (yaw - om) * dt;
  if (!c.drift && !c.air && c.spin <= 0) c.psi *= Math.exp(-0.12 * dt); // slight self-aligning
  c.psi = clamp(c.psi, -1.25, 1.25);
  // --- recompose velocity (heading frame -> track frame), then rotate frame with the road
  const cp2 = Math.cos(c.psi), sp2 = Math.sin(c.psi);
  let vs = vf * cp2 - vl * sp2, vd = vf * sp2 + vl * cp2;
  vs += om * vd * dt; vd -= om * vs * dt;
  c.vs = vs; c.vd = vd;
  // --- integrate position
  const kd = clamp(1 - P.k * c.d, 0.55, 1.6);
  const ds = vs * dt / kd; c.s = mod(c.s + ds, trk.L); c.prog += ds; c.d += vd * dt;
  // --- walls
  c.scrape = Math.max(0, c.scrape - dt * 4);
  if (Math.abs(c.d) > ROAD.LIM) {
    const side = sgn(c.d); const into = c.vd * side;
    c.d = side * ROAD.LIM;
    if (into > 0) {
      c.vd = -into * SIM.wallBounce * side; c.vs *= (1 - Math.min(0.35, into * 0.012 + 0.03) * c.st.impact);
      c.psi *= 0.6; c.scrape = 1; if (into > 4 && !c.wallHit) c.wallHit = into;
      c.drift = false;
    }
    c.vs *= (1 - 0.7 * dt * c.st.impact); // scraping
    c.scrape = 1;
  }
  // --- vertical (ramps, jumps)
  const P2 = trk.at(c.s, _tp); const gnd = P2.y + rampH(lay, c.s, c.d); c.gy = gnd;
  if (!c.air) {
    const prev = c.y; c.y = gnd;
    const vyG = (gnd - (c.lastGnd === undefined ? gnd : c.lastGnd)) / Math.max(dt, 1e-3);
    if (c.lastGnd !== undefined && vyG < -9 && prev - gnd > 0.15) { c.air = true; c.vy = clamp((c.lastVy || 0) * 1.35, 0, 18); c.y = prev; c.airT = 0; }
    c.lastVy = vyG;
  } else {
    c.airT += dt; c.vy -= SIM.g * dt; c.y += c.vy * dt;
    if (c.y <= gnd) { c.y = gnd; c.air = false; c.landed = Math.max(0, -c.vy); c.vy = 0; c.lastVy = 0; }
  }
  c.lastGnd = gnd;
  // --- visual pitch/roll
  const latAcc = clamp((vl) * 0.0 + steer * av * 0.004 + (c.drift ? slipA * 0.5 : 0), -0.4, 0.4);
  c.roll = damp(c.roll, -latAcc, 8, dt);
  c.pitch = damp(c.pitch, c.air ? clamp(-c.vy * 0.025, -0.45, 0.45) : -P2.sl * 0.9 * 0 + (thr > 0 ? 0.015 : 0) - brk * 0.03, 6, dt);
  c.wheel += vf * dt / 0.37;
}

/* ---------- AI driver ---------- */
const _ap = {};
function aiThink(c, g, dt) {
  const trk = g.trk, lay = g.lay, L = trk.L, A = c.ai;
  A.t -= dt;
  if (A.t <= 0) { // choose a lane every 0.22 s
    A.t = 0.2 + Math.random() * 0.08;
    const look = 26 + c.vs * 1.05, costs = [0, 0, 0, 0, 0];
    const near = (o, hlO, hwO, vO) => {
      let dsO = mod(o.s - c.s + L / 2, L) - L / 2; if (dsO < -3 || dsO > look) return;
      const w = 1 - clamp(dsO / look, 0, 1);
      for (let l = 0; l < 5; l++) { const dd = Math.abs(ROAD.LANES[l] - o.d); if (dd < hwO + 1.4) costs[l] += 6 * (0.4 + w) + (vO < 0 ? 12 : 0); }
    };
    for (const o of g.obstNear(c.s, look + 6)) if (o.on) near(o, o.hl, o.hw, 0);
    for (const t of g.trafficNear(c.s, look + 6)) near(t, t.hl, t.hw, t.dir < 0 ? -1 : 1);
    for (const o of lay.oil) near(o, o.hl, o.hw, 0);
    for (const o of lay.rollers) near(o, o.hl + 0.8, o.hw + 1.8, 0);
    for (const o of g.cars) if (o !== c) { const dsO = mod(o.s - c.s + L / 2, L) - L / 2; if (dsO > 0 && dsO < 22 + c.vs * 0.5 && o.vs < c.vs + 10) near(o, 2.3, 1.0, 0); }
    const z = zoneAt(lay, c.s + look * 0.5, L); if (z && z.t === 'onc') { costs[0] += 30; costs[1] += 26; }
    // box / coin appeal & road-line bias
    for (const b of g.boxNear(c.s, 120)) { if (!b.on) continue; const dsB = mod(b.s - c.s + L / 2, L) - L / 2; if (dsB > 15 && dsB < 110) for (let l = 0; l < 5; l++) if (Math.abs(ROAD.LANES[l] - b.d) < 1.2) costs[l] -= 1.1 * A.greed; }
    let bi = A.lane, bc = 1e9;
    for (let l = 0; l < 5; l++) { const cc = costs[l] + Math.abs(l - A.lane) * 0.55 + Math.abs(ROAD.LANES[l] - c.d) * 0.05 + (l === A.pref ? -0.6 : 0) + (l === 0 || l === 4 ? 0.5 : 0); if (cc < bc) { bc = cc; bi = l; } }
    A.lane = bi;
  }
  const dT = ROAD.LANES[A.lane];
  // speed target from curvature ahead
  let kmax = 0; const lk = 18 + c.vs * 1.5;
  for (let q = 0; q <= 4; q++) { const P = trk.at(c.s + 8 + lk * q / 4, _ap); kmax = Math.max(kmax, Math.abs(P.k)); }
  const aLat = 19 * A.skill;
  let vt = Math.min(c.st.vmax * A.pace * (c.nitroOn ? 1.2 : 1), kmax > 1e-4 ? Math.sqrt(aLat / kmax) : 999);
  vt = Math.max(vt, 24);
  if (c.slick > 0) vt *= 0.8;
  const P0 = trk.at(c.s, _ap), om = P0.k * c.vs;
  const psiT = clamp(Math.atan((dT - c.d) * 0.11), -0.4, 0.4);
  const yawMax = c.st.hnd * (1.62 / (1 + Math.pow(Math.abs(c.vs) / 28, 1.7))) + 0.17;
  let steer = (psiT - c.psi) * 3.3 + (om * 0.7) / Math.max(yawMax, 0.2);
  const inp = { thr: 0, brk: 0, steer: clamp(steer, -1, 1), nitro: false, drift: false, analog: true };
  if (c.vs < vt) inp.thr = 1; else { inp.brk = clamp((c.vs - vt) / 9, 0, 1); }
  if (c.vs > vt * 1.1) inp.thr = 0;
  const longStraight = kmax < 0.0012;
  if (longStraight && c.nitro > 55 && A.nitroOn <= 0 && Math.random() < dt * 0.9) A.nitroOn = 1.6 + Math.random() * 1.4;
  A.nitroOn -= dt; inp.nitro = A.nitroOn > 0 && longStraight;
  if (A.nitroOn > 0 && !longStraight) A.nitroOn = 0;
  // drift through long tight corners
  if (kmax > 0.006 && c.vs > 36 && A.skill > 0.9 && Math.abs(om) > 0.18) { inp.drift = true; inp.steer = clamp(inp.steer + sgn(om) * 0.35, -1, 1); }
  return inp;
}
function newAI(skill, pace, pref) { return { t: 0, lane: 2, pref, skill, pace, greed: 0.6 + Math.random(), nitroOn: 0 }; }
/* ============ renderer, sky, lights, post ============ */
const R = { ready: false, shadow: false, exposure: 1 };
function initRender() {
  const cv = $('gl');
  R.renderer = new THREE.WebGLRenderer({ canvas: cv, antialias: !TOUCH, powerPreference: 'high-performance', alpha: false, stencil: false });
  R.renderer.outputColorSpace = THREE.SRGBColorSpace;
  R.renderer.toneMapping = THREE.ACESFilmicToneMapping;
  R.renderer.toneMappingExposure = 1.0;
  R.cam = new THREE.PerspectiveCamera(62, 1, 0.3, 1300);
  R.scene = new THREE.Scene();
  R.sh = new THREE.Scene(); R.shCam = new THREE.PerspectiveCamera(36, 1, 0.1, 200);
  R.active = R.sh; R.activeCam = R.shCam;
  R.pmrem = new THREE.PMREMGenerator(R.renderer);
  R.studioEnv = R.pmrem.fromScene(new RoomEnvironment(), 0.04).texture;
  buildShowroom();
  applyQuality();
  window.addEventListener('resize', () => resize());
  resize();
  R.ready = true;
}
function applyQuality() {
  G.q = curQ(); const q = QUAL[G.q];
  R.renderer.shadowMap.enabled = q.shadows; R.renderer.shadowMap.type = THREE.PCFSoftShadowMap; R.shadow = q.shadows;
  R.cam.far = q.far; R.cam.updateProjectionMatrix();
  if (q.post) {
    if (!R.composer) {
      const rt = new THREE.WebGLRenderTarget(4, 4, { type: THREE.HalfFloatType, samples: 4 });
      R.composer = new EffectComposer(R.renderer, rt);
      R.rp = new RenderPass(R.active, R.activeCam); R.composer.addPass(R.rp);
      R.bloom = new UnrealBloomPass(new THREE.Vector2(512, 512), 0.55, 0.65, 0.82); R.composer.addPass(R.bloom);
      R.composer.addPass(new OutputPass());
    }
  } else R.composer = null, R.rp = null, R.bloom = null;
  R.sunLight && (R.sunLight.castShadow = q.shadows);
  resize();
}
function resize() {
  const q = QUAL[G.q || 'medium'], w = window.innerWidth, h = window.innerHeight;
  const pr = Math.max(0.55, Math.min(window.devicePixelRatio || 1, q.pr) * G.dyn);
  R.renderer.setPixelRatio(pr); R.renderer.setSize(w, h, false);
  R.cam.aspect = w / h; R.cam.updateProjectionMatrix(); R.shCam.aspect = w / h; R.shCam.updateProjectionMatrix();
  if (R.composer) { R.composer.setPixelRatio(pr); R.composer.setSize(w, h); }
}
function setActive(scene, cam) {
  R.active = scene; R.activeCam = cam;
  if (R.rp) { R.rp.scene = scene; R.rp.camera = cam; }
}
function drawFrame() {
  if (!R.ready) return;
  if (R.composer && R.active === R.scene) R.composer.render(); else R.renderer.render(R.active, R.activeCam);
}

/* ---------- sky dome ---------- */
function makeSkyTexture(def) {
  return canvasTex(1024, 512, (g, w, h) => {
    const gr = g.createLinearGradient(0, 0, 0, h);
    gr.addColorStop(0, def.sky[0]); gr.addColorStop(0.46, def.sky[1]); gr.addColorStop(0.495, def.sky[2]); gr.addColorStop(0.52, def.sky[3]); gr.addColorStop(0.55, def.sky[2]); gr.addColorStop(1, def.sky[1]);
    g.fillStyle = gr; g.fillRect(0, 0, w, h);
    const rr = mulberry(def.seed * 7 + 3);
    if (def.stars) { for (let i = 0; i < 520; i++) { g.globalAlpha = 0.25 + rr() * 0.75; g.fillStyle = '#fff'; const y = rr() * h * 0.46, s = rr() < 0.08 ? 2 : 1; g.fillRect(rr() * w, y, s, s); } g.globalAlpha = 1; }
    // soft cloud bands
    for (let i = 0; i < 26; i++) { const x = rr() * w, y = h * (0.2 + rr() * 0.26), rw = 80 + rr() * 220, rh = 8 + rr() * 22; const cg = g.createRadialGradient(x, y, 0, x, y, rw); cg.addColorStop(0, def.stars ? 'rgba(120,70,150,0.16)' : 'rgba(255,255,255,0.20)'); cg.addColorStop(1, 'rgba(255,255,255,0)'); g.save(); g.translate(x, y); g.scale(1, rh / rw); g.translate(-x, -y); g.fillStyle = cg; g.beginPath(); g.arc(x, y, rw, 0, TAU); g.fill(); g.restore(); }
    // sun / moon disc
    const sx = mod((Math.PI - def.sunAz) / TAU, 1) * w, sy = h * (0.5 - def.sunEl / Math.PI);
    const sg = g.createRadialGradient(sx, sy, 0, sx, sy, def.stars ? 60 : 190); sg.addColorStop(0, def.stars ? 'rgba(220,230,255,0.95)' : 'rgba(255,240,200,1)'); sg.addColorStop(def.stars ? 0.12 : 0.04, def.stars ? 'rgba(160,180,255,0.5)' : 'rgba(255,200,120,0.9)'); sg.addColorStop(1, 'rgba(255,160,80,0)');
    g.fillStyle = sg; g.fillRect(sx - 220, sy - 220, 440, 440);
    if (sx < 220) { g.save(); g.translate(w, 0); g.fillStyle = sg; g.fillRect(sx - 220, sy - 220, 440, 440); g.restore(); }
  });
}
function makeSky(def) {
  const m = new THREE.Mesh(new THREE.SphereGeometry(1000, 40, 24), new THREE.MeshBasicMaterial({ map: makeSkyTexture(def), side: THREE.BackSide, fog: false, depthWrite: false, toneMapped: false }));
  m.renderOrder = -10; m.frustumCulled = false; return m;
}

/* ---------- glow texture ---------- */
let _glowTex = null;
function glowTex() {
  if (_glowTex) return _glowTex;
  _glowTex = canvasTex(64, 64, (g) => { const gr = g.createRadialGradient(32, 32, 0, 32, 32, 32); gr.addColorStop(0, 'rgba(255,255,255,1)'); gr.addColorStop(0.25, 'rgba(255,255,255,0.55)'); gr.addColorStop(1, 'rgba(255,255,255,0)'); g.fillStyle = gr; g.fillRect(0, 0, 64, 64); });
  return _glowTex;
}

/* ---------- showroom (menus) ---------- */
const SHOW = { obj: null, spin: 0, drag: 0, t: 0 };
function buildShowroom() {
  const sc = R.sh; sc.background = new THREE.Color('#06080f'); sc.fog = new THREE.Fog('#06080f', 14, 40);
  sc.environment = R.studioEnv; sc.environmentIntensity = 0.9;
  const floor = new THREE.Mesh(new THREE.CircleGeometry(30, 64), new THREE.MeshStandardMaterial({ color: '#10131c', roughness: 0.22, metalness: 0.7, envMapIntensity: 0.6 }));
  floor.rotation.x = -Math.PI / 2; sc.add(floor);
  const ring = new THREE.Mesh(new THREE.RingGeometry(2.7, 2.85, 96), new THREE.MeshBasicMaterial({ color: '#19e3ff', toneMapped: false, side: THREE.DoubleSide }));
  ring.rotation.x = -Math.PI / 2; ring.position.y = 0.012; sc.add(ring);
  const ring2 = new THREE.Mesh(new THREE.RingGeometry(3.6, 3.66, 96), new THREE.MeshBasicMaterial({ color: '#ff7a18', toneMapped: false, transparent: true, opacity: 0.8, side: THREE.DoubleSide }));
  ring2.rotation.x = -Math.PI / 2; ring2.position.y = 0.012; sc.add(ring2); SHOW.ring2 = ring2;
  const key = new THREE.SpotLight('#ffffff', 90, 40, 0.5, 0.6, 1.4); key.position.set(5, 9, 6); key.target.position.set(0, 0.6, 0); sc.add(key, key.target);
  const rim = new THREE.SpotLight('#19e3ff', 70, 40, 0.6, 0.7, 1.4); rim.position.set(-7, 5, -6); rim.target.position.set(0, 1, 0); sc.add(rim, rim.target);
  const rim2 = new THREE.SpotLight('#ff7a18', 55, 40, 0.6, 0.7, 1.4); rim2.position.set(7, 4, -5); rim2.target.position.set(0, 1, 0); sc.add(rim2, rim2.target);
  sc.add(new THREE.HemisphereLight('#6a7aa8', '#0a0a12', 0.7));
  // backdrop light bars
  const bars = new THREE.Group();
  for (let i = 0; i < 9; i++) { const b = new THREE.Mesh(new THREE.BoxGeometry(0.12, 5 + (i % 3), 0.12), new THREE.MeshBasicMaterial({ color: i % 2 ? '#19e3ff' : '#ff2d9a', toneMapped: false })); const a = (i / 9 - 0.5) * 2.4 + Math.PI; b.position.set(Math.sin(a) * 13, 2.6, Math.cos(a) * 13); bars.add(b); }
  sc.add(bars);
  SHOW.pivot = new THREE.Group(); sc.add(SHOW.pivot);
}
function showOn(obj, mode) {
  if (SHOW.obj) SHOW.pivot.remove(SHOW.obj);
  SHOW.obj = obj; if (obj) SHOW.pivot.add(obj); SHOW.mode = mode; SHOW.spin = mode === 'driver' ? 0 : 0.6; SHOW.pivot.rotation.y = 0;
}
function updateShowroom(dt) {
  SHOW.t += dt;
  if (SHOW.mode === 'driver') { SHOW.pivot.rotation.y = Math.sin(SHOW.t * 0.5) * 0.45 + SHOW.drag; R.shCam.position.set(0, 1.35, 4.6); R.shCam.lookAt(0, 1.0, 0); R.shCam.fov = 34; }
  else { SHOW.pivot.rotation.y += (SHOW.spin * dt) + SHOW.drag; R.shCam.position.set(0, 1.55, 7.2); R.shCam.lookAt(0, 0.65, 0); R.shCam.fov = 36; }
  SHOW.drag *= 0.9; R.shCam.updateProjectionMatrix();
  if (SHOW.ring2) SHOW.ring2.rotation.z += dt * 0.3;
  if (SHOW.mixer) SHOW.mixer.update(dt);
}
/* ============ world builder: road, scenery, hazards, pickups (three.js) ============ */
const NEON_WORDS = ['NEXUS', 'OCTANE', 'TURBO', 'HYPER', 'NITRO', 'VOLT', 'DRIFT', 'KAIJU'];
const NEON_COLS = ['#19e3ff', '#ff2d9a', '#ffd23f', '#7cff6b', '#ff7a18', '#b46bff', '#19e3ff', '#ff4d3d'];
function atlasTex() {
  return canvasTex(1024, 512, (g, w, h) => {
    g.fillStyle = '#0a0a14'; g.fillRect(0, 0, w, h);
    for (let i = 0; i < 8; i++) {
      const x = (i % 4) * 256, y = Math.floor(i / 4) * 256;
      g.fillStyle = '#10121e'; g.fillRect(x + 6, y + 6, 244, 244);
      g.strokeStyle = NEON_COLS[i]; g.lineWidth = 8; g.strokeRect(x + 14, y + 14, 228, 228);
      g.fillStyle = NEON_COLS[i]; g.font = '900 54px Orbitron, Arial Black, Impact, sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.shadowColor = NEON_COLS[i]; g.shadowBlur = 18;
      g.fillText(NEON_WORDS[i], x + 128, y + 128); g.shadowBlur = 0;
    }
  });
}
function atlasUV(i) { const c = i % 4, r = Math.floor(i / 4); return [c / 4, 1 - (r + 1) / 2, (c + 1) / 4, 1 - r / 2]; }
function roadTexture(def) {
  const mk = (rough) => canvasTex(512, 512, (g, w, h) => {
    const rr = mulberry(def.seed * 13 + 5), m2px = (m) => (m + 11) / 22 * w;
    if (rough) { g.fillStyle = def.wet ? 'rgb(112,112,112)' : 'rgb(150,150,150)'; g.fillRect(0, 0, w, h); }
    else { g.fillStyle = def.theme === 'canyon' ? '#4a4540' : def.theme === 'coast' ? '#3b3c42' : '#26272e'; g.fillRect(0, 0, w, h); }
    for (let i = 0; i < 9000; i++) { const v = rough ? 90 + rr() * 90 : 20 + rr() * 50; g.fillStyle = rough ? `rgb(${v},${v},${v})` : `rgba(${v + 20},${v + 20},${v + 24},0.22)`; g.fillRect(rr() * w, rr() * h, 1 + rr() * 2, 1 + rr() * 2); }
    // wheel tracks
    for (const lc of ROAD.LANES) for (const o of [-0.95, 0.95]) { const x = m2px(lc + o), gr = g.createLinearGradient(x - 14, 0, x + 14, 0); const c = rough ? (def.wet ? 'rgba(40,40,40,' : 'rgba(110,110,110,') : 'rgba(0,0,0,'; gr.addColorStop(0, c + '0)'); gr.addColorStop(0.5, c + (rough ? '0.7)' : '0.22)')); gr.addColorStop(1, c + '0)'); g.fillStyle = gr; g.fillRect(x - 14, 0, 28, h); }
    if (def.wet && rough) for (let i = 0; i < 16; i++) { const x = rr() * w, y = rr() * h, r = 12 + rr() * 34; const gr = g.createRadialGradient(x, y, 0, x, y, r); gr.addColorStop(0, 'rgba(10,10,10,0.9)'); gr.addColorStop(1, 'rgba(10,10,10,0)'); g.fillStyle = gr; g.fillRect(x - r, y - r, r * 2, r * 2); }
    if (rough) { g.fillStyle = 'rgb(70,70,70)'; } else g.fillStyle = '#e8e8e8';
    const lw = 5;
    for (const m of [-10.4, 10.4]) g.fillRect(m2px(m) - lw / 2, 0, lw, h);
    for (const m of [-6.6, -2.2, 2.2, 6.6]) for (const y0 of [0, 256]) g.fillRect(m2px(m) - 2.5, y0, 5, 64);
    if (!rough) { g.fillStyle = 'rgba(255,255,255,0.05)'; for (let i = 0; i < 6; i++) g.fillRect(rr() * w, rr() * h, 60 + rr() * 80, 1); }
  }, !rough, null);
  const tex = mk(false), rtex = mk(true);
  for (const t of [tex, rtex]) { t.wrapS = t.wrapT = THREE.RepeatWrapping; t.anisotropy = 8; }
  return { tex, rtex };
}
function windowTex(def, emissive) {
  return canvasTex(256, 256, (g, w, h) => {
    const rr = mulberry(def.seed * 31 + (emissive ? 1 : 2));
    g.fillStyle = emissive ? '#000' : '#1b1e2b'; g.fillRect(0, 0, w, h);
    for (let cx = 0; cx < 8; cx++) for (let cy = 0; cy < 8; cy++) {
      const x = cx * 32 + 5, y = cy * 32 + 6;
      if (emissive) { if (rr() < 0.42) { const t = rr(); g.fillStyle = t < 0.6 ? '#ffd9a0' : t < 0.85 ? '#9fd8ff' : '#ff9ad0'; g.globalAlpha = 0.55 + rr() * 0.45; g.fillRect(x, y, 22, 20); g.globalAlpha = 1; } }
      else { g.fillStyle = '#0d0f19'; g.fillRect(x, y, 22, 20); g.fillStyle = 'rgba(120,150,200,0.18)'; g.fillRect(x, y, 22, 6); }
    }
  }, true, null);
}
function signTex(kind) {
  return canvasTex(512, 160, (g, w, h) => {
    const arrows = kind === 'danger';
    g.fillStyle = arrows ? '#b3121c' : kind === 'green' ? '#0c6b3a' : '#0b3d91'; g.fillRect(0, 0, w, h);
    g.strokeStyle = '#fff'; g.lineWidth = 6; g.strokeRect(8, 8, w - 16, h - 16);
    g.fillStyle = '#fff'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.font = '900 44px Orbitron, Arial Black, sans-serif';
    if (arrows) { g.fillText('WRONG WAY', w / 2, 56); g.font = '700 28px Orbitron, Arial, sans-serif'; g.fillText('ONCOMING TRAFFIC  ◄ ◄', w / 2, 116); }
    else if (kind === 'green') { g.fillText('TURBO CITY', w / 2, 56); g.font = '700 28px Orbitron, Arial, sans-serif'; g.fillText('EXIT 12  ▲  5 KM', w / 2, 116); }
    else { g.fillText('HAZARD AHEAD', w / 2, 56); g.font = '700 28px Orbitron, Arial, sans-serif'; g.fillText('MERGE RIGHT  ►', w / 2, 116); }
  }, true, null);
}
function stripeTex(a, b) {
  return canvasTex(128, 128, (g, w, h) => { g.fillStyle = a; g.fillRect(0, 0, w, h); g.fillStyle = b; for (let i = -4; i < 8; i++) { g.beginPath(); g.moveTo(i * 32, h); g.lineTo(i * 32 + 16, h); g.lineTo(i * 32 + 16 + h, 0); g.lineTo(i * 32 + h, 0); g.fill(); } }, true, [1, 1]);
}

function buildWorld(trk, lay, def, q) {
  const W = { group: new THREE.Group(), envMats: [], anim: [], tunnels: [] };
  const L = trk.L, rr = mulberry(def.seed * 101 + 7), P = {};
  const seg = 6, nS = Math.round(L / seg), sS = L / nS;
  const pt = (s, d, h) => { trk.pos(s, d, P); return [P.x, P.y + h, P.z]; };
  const add = (m) => { W.group.add(m); return m; };
  const mk = (g, m, o) => { const x = new THREE.Mesh(g.build ? g.build() : g, m); if (o && o.cast) x.castShadow = true; if (o && o.recv) x.receiveShadow = true; return x; };
  const env = (m) => { W.envMats.push(m); return m; };
  const night = !!def.stars;
  const accent = night ? hex3('#ff7a18') : def.theme === 'coast' ? hex3('#ff5a3c') : hex3('#d95a1e');
  const concrete = night ? [0.42, 0.42, 0.47] : [0.62, 0.6, 0.57];

  /* ---- road ---- */
  const rt = roadTexture(def);
  const roadMat = env(new THREE.MeshStandardMaterial({ map: rt.tex, roughnessMap: rt.rtex, roughness: 1, metalness: def.wet ? 0.22 : 0.05, envMapIntensity: def.wet ? 1.3 : 0.7 }));
  const road = new GB();
  for (let i = 0; i < nS; i++) { const s0 = i * sS, s1 = (i + 1) * sS; road.quad(pt(s0, -11, 0), pt(s0, 11, 0), pt(s1, 11, 0), pt(s1, -11, 0), [1, 1, 1], [0, s0 / 24, 1, s1 / 24]); }
  add(mk(road, roadMat, { recv: true }));

  /* ---- danger-lane overlays (oncoming zones) ---- */
  const dTex = canvasTex(256, 256, (g, w, h) => { g.fillStyle = 'rgba(200,16,24,0.34)'; g.fillRect(0, 0, w, h); g.fillStyle = 'rgba(255,214,0,0.5)'; for (let i = -2; i < 6; i++) { g.beginPath(); g.moveTo(i * 64, h); g.lineTo(i * 64 + 22, h); g.lineTo(i * 64 + 22 + h * 0.6, 0); g.lineTo(i * 64 + h * 0.6, 0); g.fill(); } }, true, null);
  dTex.wrapS = dTex.wrapT = THREE.RepeatWrapping;
  const dng = new GB();
  for (const z of lay.zones) if (z.t === 'onc') {
    for (let s = z.s0; s < z.s1; s += seg) { const s1 = Math.min(s + seg, z.s1); dng.quad(pt(s, -10.9, 0.04), pt(s, -2.3, 0.04), pt(s1, -2.3, 0.04), pt(s1, -10.9, 0.04), [1, 1, 1], [0, s / 8, 1, s1 / 8]); }
    // double yellow line
    for (const o of [-2.45, -2.15]) for (let s = z.s0; s < z.s1; s += seg) { const s1 = Math.min(s + seg, z.s1); dng.quad(pt(s, o - 0.08, 0.05), pt(s, o + 0.08, 0.05), pt(s1, o + 0.08, 0.05), pt(s1, o - 0.08, 0.05), [1, 0.82, 0], [0, 0, 1, 1]); }
  }
  if (!dng.empty) { const m = mk(dng, new THREE.MeshBasicMaterial({ map: dTex, vertexColors: true, transparent: true, depthWrite: false, polygonOffset: true, polygonOffsetFactor: -2, polygonOffsetUnits: -2, fog: true })); m.renderOrder = 2; add(m); }
  // start / finish line + grid boxes
  const sf = new GB();
  for (let q = 0; q < 22; q++) for (let r = 0; r < 2; r++) { const d0 = -11 + q, s0 = r * 1.0 - 0.5; sf.quad(pt(s0, d0, 0.045), pt(s0, d0 + 1, 0.045), pt(s0 + 1, d0 + 1, 0.045), pt(s0 + 1, d0, 0.045), (q + r) % 2 ? [1, 1, 1] : [0.05, 0.05, 0.05], [0, 0, 1, 1]); }
  add(mk(sf, new THREE.MeshBasicMaterial({ vertexColors: true, polygonOffset: true, polygonOffsetFactor: -3, polygonOffsetUnits: -3 })));

  /* ---- barriers, slab sides, pillars ---- */
  const bar = new GB(), slab = new GB(), pil = new GB();
  const slabCol = night ? [0.14, 0.14, 0.17] : [0.45, 0.43, 0.41];
  for (let i = 0; i < nS; i++) {
    const s0 = i * sS, s1 = (i + 1) * sS, band = (i % 6 === 0);
    for (const sd of [-1, 1]) {
      const di = sd * 11.0, dout = sd * 11.7, c = band ? accent : concrete, h = 1.05;
      bar.quad(pt(s0, di, h), pt(s0, dout, h), pt(s1, dout, h), pt(s1, di, h), mulCol(c, 1.1));
      bar.quad(pt(s0, di, 0), pt(s0, di, h), pt(s1, di, h), pt(s1, di, 0), c);
      bar.quad(pt(s0, dout, h), pt(s0, dout, 0), pt(s1, dout, 0), pt(s1, dout, h), mulCol(c, 0.8));
      slab.quad(pt(s0, dout, 0), pt(s0, dout, -1.7), pt(s1, dout, -1.7), pt(s1, dout, 0), slabCol);
      slab.quad(pt(s0, sd * 11.7, -1.7), pt(s0, 0, -1.7), pt(s1, 0, -1.7), pt(s1, sd * 11.7, -1.7), mulCol(slabCol, 0.55));
    }
  }
  for (let s = 12; s < L - 6; s += 36) {
    trk.pos(s, 0, P); const yb = P.y - 1.7; if (yb < 1.5) continue;
    pil.cyl(P.x, 0, P.z, 2.0, yb, 9, mulCol(slabCol, 0.9), 1.5);
    const ang = Math.atan2(-P.rz, P.rx); pil.box(P.x, yb + 0.1, P.z, 24, 1.1, 3.2, slabCol, ang);
  }
  const matCon = env(new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.75, metalness: 0.05, side: THREE.DoubleSide, envMapIntensity: 0.5 }));
  add(mk(bar, matCon, { cast: true, recv: true })); add(mk(slab, matCon)); add(mk(pil, new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.9, metalness: 0 }), { cast: true }));

  /* ---- ground ---- */
  let gMat;
  if (def.theme === 'coast') gMat = env(new THREE.MeshStandardMaterial({ color: def.ground, roughness: 0.07, metalness: 0.15, envMapIntensity: 1.6 }));
  else if (def.theme === 'city') {
    const gt = canvasTex(512, 512, (g, w, h) => { const r2 = mulberry(77); g.fillStyle = '#080913'; g.fillRect(0, 0, w, h); g.fillStyle = '#171a2c'; for (let i = 0; i < 4; i++) { g.fillRect(i * 128 + 56, 0, 16, h); g.fillRect(0, i * 128 + 56, w, 16); } for (let i = 0; i < 420; i++) { const c = r2(); g.fillStyle = c < 0.5 ? '#ffb25a' : c < 0.8 ? '#7fd0ff' : '#ff4fa3'; g.globalAlpha = 0.5 + r2() * 0.5; g.fillRect(r2() * w, r2() * h, 2, 2); } g.globalAlpha = 1; }, true, [30, 30]);
    gMat = new THREE.MeshBasicMaterial({ map: gt, color: '#b0b0b0' }); W.groundTex = gt;
  } else {
    const gt = canvasTex(512, 512, (g, w, h) => { const r2 = mulberry(91); g.fillStyle = def.ground; g.fillRect(0, 0, w, h); for (let i = 0; i < 4000; i++) { const v = r2(); g.fillStyle = v < 0.5 ? 'rgba(80,35,15,0.18)' : 'rgba(255,220,170,0.14)'; g.fillRect(r2() * w, r2() * h, 2 + r2() * 5, 1 + r2() * 3); } }, true, [30, 30]);
    gMat = new THREE.MeshStandardMaterial({ map: gt, roughness: 1, metalness: 0 }); W.groundTex = gt;
  }
  const ground = new THREE.Mesh(new THREE.PlaneGeometry(6000, 6000), gMat); ground.rotation.x = -Math.PI / 2; ground.position.y = -0.2; ground.receiveShadow = true; W.ground = add(ground);

  /* ---- theme scenery ---- */
  const chunks = {}; const chunk = (s, tag) => { const k = tag + Math.floor(s / 700); return chunks[k] || (chunks[k] = new GB()); };
  const atlas = atlasTex(), neon = new GB();
  const yawOf = (o) => Math.atan2(-o.rz, o.rx);
  if (def.theme === 'city') {
    const nb = Math.round(1 * q.props * 100) / 100;
    for (let s = 0; s < L; s += (24 + rr() * 18) / Math.max(0.5, nb)) for (const sd of [-1, 1]) {
      const off = 24 + rr() * (rr() < 0.3 ? 120 : 60), wdt = 16 + rr() * 22, dep = 16 + rr() * 24, hgt = 55 + rr() * 150 * (0.4 + off / 160);
      trk.pos(s, sd * (11 + off + dep / 2), P); const ang = yawOf(P);
      const g = 0.5 + rr() * 0.5, col = [0.2 * g, 0.22 * g, 0.3 * g];
      chunk(s, 'b').box(P.x, hgt / 2 - 0.2, P.z, wdt, hgt, dep, col, ang, 16, mulCol(col, 0.5));
      if (rr() < 0.35 && off < 70) { // neon sign facing the road
        const i = Math.floor(rr() * 8), uv = atlasUV(i), sw = 9, sh = 9, sy = 14 + rr() * Math.min(60, hgt - 22), dd = sd * (11 + off - 0.15);
        const a = pt0(trk, s - sw / 2, dd, P, sy), b = pt0(trk, s + sw / 2, dd, P, sy), c = pt0(trk, s + sw / 2, dd, P, sy + sh), d = pt0(trk, s - sw / 2, dd, P, sy + sh);
        sd > 0 ? neon.quad(b, a, d, c, [1, 1, 1], [uv[0], uv[1], uv[2], uv[3]]) : neon.quad(a, b, c, d, [1, 1, 1], [uv[0], uv[1], uv[2], uv[3]]);
      }
    }
    const bm = new THREE.MeshStandardMaterial({ vertexColors: true, map: windowTex(def, false), emissiveMap: windowTex(def, true), emissive: '#ffffff', emissiveIntensity: 1.15, roughness: 0.55, metalness: 0.2 });
    for (const k in chunks) if (k[0] === 'b') add(mk(chunks[k], bm, { cast: false }));
  } else if (def.theme === 'coast') {
    for (let s = 0; s < L; s += 70 + rr() * 90) for (const sd of [-1, 1]) {
      const off = 30 + rr() * 220, r0 = 8 + rr() * 22, hh = 18 + rr() * 60; trk.pos(s, sd * (11 + off), P);
      const cs = chunk(s, 'r'); const c1 = [0.5 + rr() * 0.12, 0.38, 0.28], c2 = [0.36, 0.3, 0.24];
      cs.cyl(P.x, -0.2, P.z, r0 * 1.15, hh * 0.45, 7, c2, r0); cs.cyl(P.x, hh * 0.45 - 0.2, P.z, r0, hh * 0.55, 7, c1, r0 * 0.55);
    }
    for (let q2 = 0; q2 < 14; q2++) { const a = rr() * TAU, dist = 700 + rr() * 900, x = Math.cos(a) * dist, z = Math.sin(a) * dist, r0 = 60 + rr() * 140, hh = 25 + rr() * 80; const cs = chunk(q2 * 500, 'r'); cs.cyl(x, -0.2, z, r0, hh, 9, [0.24, 0.3, 0.26], r0 * 0.25); }
    for (let q2 = 0; q2 < 6; q2++) { const s = (q2 + 0.5) / 6 * L; const sd = q2 % 2 ? 1 : -1; trk.pos(s, sd * (40 + rr() * 80), P); const cs = chunk(s, 'r'); for (let b = 0; b < 6; b++) cs.cyl(P.x, -0.2 + b * 9, P.z, 4.2 - b * 0.15, 9, 10, b % 2 ? [0.85, 0.12, 0.12] : [0.95, 0.95, 0.95]); cs.box(P.x, 54, P.z, 7, 4, 7, [0.2, 0.2, 0.22], 0); const lh = new GB(); lh.box(P.x, 54, P.z, 4, 3, 4, [1, 0.9, 0.5], 0); add(mk(lh, new THREE.MeshBasicMaterial({ vertexColors: true, toneMapped: false }))); }
    const rm = new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.95, metalness: 0 });
    for (const k in chunks) if (k[0] === 'r') add(mk(chunks[k], rm, { cast: true }));
  } else {
    for (let s = 0; s < L; s += 55 + rr() * 80) for (const sd of [-1, 1]) {
      const off = 26 + rr() * 260, r0 = 14 + rr() * 50, hh = 38 + rr() * 100; trk.pos(s, sd * (11 + off), P);
      const cs = chunk(s, 'm'); let y = -0.2, rad = r0 * 1.2; const bands = 3 + Math.floor(rr() * 3);
      for (let b = 0; b < bands; b++) { const bh = hh / bands, col = b % 2 ? [0.62, 0.27, 0.13] : [0.78, 0.38, 0.17]; const g2 = 0.8 + rr() * 0.3; cs.cyl(P.x, y, P.z, rad, bh, 8, mulCol(col, g2), rad * (b === bands - 1 ? 0.82 : 0.93)); y += bh; rad *= 0.9; }
    }
    const rm = new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 1, metalness: 0 });
    for (const k in chunks) if (k[0] === 'm') add(mk(chunks[k], rm, { cast: true }));
  }
  if (!neon.empty) add(mk(neon, new THREE.MeshBasicMaterial({ map: atlas, vertexColors: true, toneMapped: false, side: THREE.DoubleSide })));

  /* ---- ad boards along the barrier ---- */
  const ads = new GB();
  for (let s = 40; s < L - 40; s += 54 + rr() * 30) { const sd = rr() < 0.5 ? -1 : 1, i = Math.floor(rr() * 8), uv = atlasUV(i), w2 = 9, h0 = 1.15, h1 = 3.6, dd = sd * 12.6;
    const a = pt0(trk, s - w2 / 2, dd, P, h0), b = pt0(trk, s + w2 / 2, dd, P, h0), c = pt0(trk, s + w2 / 2, dd, P, h1), d = pt0(trk, s - w2 / 2, dd, P, h1);
    sd > 0 ? ads.quad(b, a, d, c, [1, 1, 1], uv) : ads.quad(a, b, c, d, [1, 1, 1], uv);
    const p1 = pt0(trk, s - w2 / 2 + 0.3, dd, P, 0), p2 = pt0(trk, s + w2 / 2 - 0.3, dd, P, 0); ads.box(p1[0], p1[1] + 0.6, p1[2], 0.16, 1.2, 0.16, [0.15, 0.15, 0.18]); ads.box(p2[0], p2[1] + 0.6, p2[2], 0.16, 1.2, 0.16, [0.15, 0.15, 0.18]); }
  add(mk(ads, new THREE.MeshBasicMaterial({ map: atlas, vertexColors: true, toneMapped: false, side: THREE.DoubleSide })));

  /* ---- lamps + light pools (night & coast) ---- */
  const lampPts = [];
  if (def.theme !== 'canyon') {
    const lp = new GB(), lh = new GB(), pools = new GB(); const lc = hex3(def.lampC);
    const step = night ? 40 : 70;
    for (let s = 20, k = 0; s < L; s += step, k++) {
      const sd = k % 2 ? 1 : -1; trk.pos(s, sd * 12.4, P); const x = P.x, z = P.z, y = P.y;
      lp.cyl(x, y, z, 0.16, 9, 6, [0.16, 0.16, 0.19]);
      const ang = yawOf(P), ax = x - P.rx * sd * 1.2, az = z - P.rz * sd * 1.2;
      lp.box((x + ax) / 2, y + 9.1, (z + az) / 2, 0.14, 0.14, 1.4, [0.16, 0.16, 0.19], ang + Math.PI / 2 * 0);
      lh.box(ax, y + 8.95, az, 0.5, 0.14, 0.9, lc, ang);
      lampPts.push(ax, y + 8.8, az);
      if (night) { trk.pos(s, sd * -3.0, P); const a = pt0(trk, s - 9, sd * -2 - 5.5, P, 0.06), b = pt0(trk, s - 9, sd * -2 + 5.5, P, 0.06), c = pt0(trk, s + 9, sd * -2 + 5.5, P, 0.06), d = pt0(trk, s + 9, sd * -2 - 5.5, P, 0.06); pools.quad(a, b, c, d, [lc[0] * 0.5, lc[1] * 0.5, lc[2] * 0.5], [0, 0, 1, 1]); }
    }
    add(mk(lp, new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.6, metalness: 0.4 })));
    add(mk(lh, new THREE.MeshBasicMaterial({ vertexColors: true, toneMapped: false })));
    if (night && !pools.empty) { const pm = mk(pools, new THREE.MeshBasicMaterial({ map: glowTex(), vertexColors: true, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, polygonOffset: true, polygonOffsetFactor: -2, polygonOffsetUnits: -2 })); pm.renderOrder = 3; add(pm); }
  }
  if (lampPts.length) {
    const pg = new THREE.BufferGeometry(); pg.setAttribute('position', new THREE.Float32BufferAttribute(lampPts, 3));
    const pm = new THREE.Points(pg, new THREE.PointsMaterial({ map: glowTex(), color: def.lampC, size: night ? 12 : 8, sizeAttenuation: true, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: night ? 0.95 : 0.55 }));
    pm.frustumCulled = false; add(pm);
  }

  /* ---- tunnels ---- */
  const tg = new GB(), tl = new GB(), tcol = def.theme === 'canyon' ? [0.5, 0.26, 0.15] : night ? [0.2, 0.2, 0.24] : [0.62, 0.62, 0.64];
  const tunnelList = [[0.2, 300], [0.57, 340], [0.82, 260]];
  for (const [f, len] of tunnelList) {
    const s0 = Math.round(f * L / seg) * seg, s1 = s0 + len; W.tunnels.push({ s0, s1 });
    for (let s = s0; s < s1; s += seg) {
      const a = s, b = s + seg, hgt = 8.2, wd = 12.3;
      for (const sd of [-1, 1]) tg.quad(pt(a, sd * wd, 0), pt(a, sd * wd, hgt), pt(b, sd * wd, hgt), pt(b, sd * wd, 0), mulCol(tcol, 0.85));
      tg.quad(pt(a, -wd, hgt), pt(a, wd, hgt), pt(b, wd, hgt), pt(b, -wd, hgt), mulCol(tcol, 0.55));
      if (Math.round((s - s0) / seg) % 2 === 0) for (const o of [-5.5, 5.5]) tl.box(...pt(s + seg / 2, o, hgt - 0.12), 0.35, 0.1, 3.2, def.theme === 'canyon' ? [1, 0.7, 0.35] : [1, 0.96, 0.85], yawAtS(trk, s + seg / 2, P));
    }
    for (const sP of [s0, s1]) { trk.pos(sP, 0, P); const ang = yawOf(P); tg.box(P.x, P.y + 8.9, P.z, 27, 1.8, 2.4, mulCol(tcol, 1.1), ang); for (const sd of [-1, 1]) tg.box(P.x + P.rx * sd * 12.9, P.y + 4.5, P.z + P.rz * sd * 12.9, 1.6, 9, 2.4, mulCol(tcol, 1.1), ang); }
  }
  W.tunnelMesh = add(mk(tg, new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.8, metalness: 0.1, side: THREE.DoubleSide }), { cast: true }));
  add(mk(tl, new THREE.MeshBasicMaterial({ vertexColors: true, toneMapped: false })));
  lay.tunnels = W.tunnels;

  /* ---- gantry signs ---- */
  const gantry = (s, kind) => {
    trk.pos(s, 0, P); const ang = yawOf(P), y = P.y, gg = new GB();
    for (const sd of [-1, 1]) gg.box(P.x + P.rx * sd * 12.4, y + 3.8, P.z + P.rz * sd * 12.4, 0.5, 7.6, 0.5, [0.25, 0.25, 0.28], ang);
    gg.box(P.x, y + 7.6, P.z, 25.5, 0.5, 0.6, [0.25, 0.25, 0.28], ang); add(mk(gg, new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.6, metalness: 0.5 })));
    const sg = new THREE.Mesh(new THREE.PlaneGeometry(11, 3.4), new THREE.MeshBasicMaterial({ map: signTex(kind), side: THREE.DoubleSide, toneMapped: false }));
    sg.position.set(P.x - P.rx * 0, y + 5.7, P.z); sg.rotation.y = Math.atan2(-P.tx, -P.tz); add(sg);
    if (kind === 'danger') { for (const sd of [-1, 1]) { const l = new THREE.Mesh(new THREE.SphereGeometry(0.28, 8, 6), new THREE.MeshBasicMaterial({ color: '#ff2020', toneMapped: false })); l.position.set(P.x + P.rx * sd * 4.4, y + 7.0, P.z + P.rz * sd * 4.4); add(l); W.anim.push((t) => { l.visible = Math.sin(t * 9 + sd) > 0; }); } }
  };
  let gi = 0; for (let s = 800; s < L - 400; s += 760) gantry(s, gi++ % 2 ? 'green' : 'blue');
  for (const z of lay.zones) if (z.t === 'onc') gantry(z.s0 - 50, 'danger'); else if (z.t === 'cons') gantry(z.s0 - 60, 'blue');
  // finish arch
  { trk.pos(0, 0, P); const ang = yawOf(P), y = P.y, g = new GB(); for (const sd of [-1, 1]) g.box(P.x + P.rx * sd * 12.4, y + 4.5, P.z + P.rz * sd * 12.4, 0.9, 9, 0.9, [0.9, 0.9, 0.92], ang); g.box(P.x, y + 9, P.z, 26, 1.8, 1.2, [0.08, 0.08, 0.1], ang); add(mk(g, new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.4, metalness: 0.6 })));
    const sg = new THREE.Mesh(new THREE.PlaneGeometry(22, 1.5), new THREE.MeshBasicMaterial({ map: canvasTex(512, 40, (c, w, h) => { c.fillStyle = '#000'; c.fillRect(0, 0, w, h); c.fillStyle = '#19e3ff'; c.font = '900 30px Orbitron, Arial Black, sans-serif'; c.textAlign = 'center'; c.textBaseline = 'middle'; c.fillText('TURBO RUSH  ·  START / FINISH', w / 2, h / 2 + 2); }), toneMapped: false, side: THREE.DoubleSide })); sg.position.set(P.x, y + 9, P.z); sg.rotation.y = Math.atan2(-P.tx, -P.tz); add(sg); }

  /* ---- ramps ---- */
  const hz = stripeTex('#f4c20d', '#1a1a1a'); hz.wrapS = hz.wrapT = THREE.RepeatWrapping;
  const rg = new GB();
  for (const rp of lay.ramps) {
    const s0 = rp.s, s1 = rp.s + rp.len, a = pt(s0, rp.d - rp.hw, 0.02), b = pt(s0, rp.d + rp.hw, 0.02), c = pt(s1, rp.d + rp.hw, rp.h), d = pt(s1, rp.d - rp.hw, rp.h);
    rg.quad(a, b, c, d, [1, 1, 1], [0, 0, 2, 3]);
    const e = pt(s1, rp.d - rp.hw, 0.02), f = pt(s1, rp.d + rp.hw, 0.02);
    rg.quad(e, d, c, f, [0.4, 0.4, 0.4]); rg.quad(a, d, e, a, [0.3, 0.3, 0.3]);
  }
  if (!rg.empty) add(mk(rg, new THREE.MeshStandardMaterial({ map: hz, vertexColors: true, roughness: 0.6, metalness: 0.1, side: THREE.DoubleSide }), { cast: true }));

  /* ---- dynamic instanced objects ---- */
  const yawT = (s) => { trk.at(s, P); return Math.atan2(-P.tz, P.rx) * 0 + Math.atan2(-P.tx, -P.tz); };
  const place = (im, i, s, d, h, ry, sx, sy, sz) => { trk.pos(s, d, P); const dummy = place.d || (place.d = new THREE.Object3D()); dummy.position.set(P.x, P.y + h + rampH(lay, s, d), P.z); dummy.rotation.set(0, Math.atan2(-P.tx, -P.tz) + (ry || 0), 0); dummy.scale.set(sx || 1, sy || 1, sz || 1); dummy.updateMatrix(); im.setMatrixAt(i, dummy.matrix); };
  const cones = lay.obst.filter((o) => o.t === 'cone'), bars = lay.obst.filter((o) => o.t === 'barrier');
  const cg = new GB(); cg.box(0, 0.04, 0, 0.7, 0.08, 0.7, [0.1, 0.1, 0.1]); cg.cyl(0, 0.08, 0, 0.27, 0.62, 10, [1, 0.38, 0.05], 0.06); cg.cyl(0, 0.34, 0, 0.17, 0.1, 10, [1, 1, 1], 0.14);
  W.cones = new THREE.InstancedMesh(cg.build(), new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.5, emissive: '#ff5a00', emissiveIntensity: 0.12 }), Math.max(1, cones.length)); cones.forEach((o, i) => { o._i = i; place(W.cones, i, o.s, o.d, 0, 0); }); W.cones.frustumCulled = false; W.cones.count = cones.length; add(W.cones); W.coneList = cones;
  const bt = stripeTex('#d8d8d8', '#d8261c'); bt.wrapS = bt.wrapT = THREE.RepeatWrapping;
  const bgm = new THREE.BoxGeometry(3.85, 1.2, 2.0);
  W.bars = new THREE.InstancedMesh(bgm, new THREE.MeshStandardMaterial({ map: bt, roughness: 0.6, metalness: 0.1, emissive: '#ff2a1a', emissiveIntensity: 0.22 }), Math.max(1, bars.length)); bars.forEach((o, i) => { o._i = i; place(W.bars, i, o.s, o.d, 0.6, 0); }); W.bars.frustumCulled = false; W.bars.count = bars.length; add(W.bars); W.barList = bars;
  const rollers = lay.rollers;
  W.roll = new THREE.InstancedMesh(new THREE.CylinderGeometry(0.52, 0.52, 1.0, 12), new THREE.MeshStandardMaterial({ map: stripeTex('#d8261c', '#f4c20d'), roughness: 0.5, metalness: 0.3, emissive: '#552200', emissiveIntensity: 0.3 }), Math.max(1, rollers.length)); W.roll.frustumCulled = false; W.roll.count = rollers.length; add(W.roll);
  const oils = lay.oil; W.oil = new THREE.InstancedMesh(new THREE.CircleGeometry(1, 20), new THREE.MeshStandardMaterial({ color: '#050508', roughness: 0.04, metalness: 0.6, transparent: true, opacity: 0.88, polygonOffset: true, polygonOffsetFactor: -4, polygonOffsetUnits: -4 }), Math.max(1, oils.length));
  oils.forEach((o, i) => { trk.pos(o.s, o.d, P); const dm = new THREE.Object3D(); dm.position.set(P.x, P.y + 0.06, P.z); dm.rotation.set(-Math.PI / 2, 0, Math.atan2(P.tx, P.tz)); dm.scale.set(o.hw, o.hl, 1); dm.updateMatrix(); W.oil.setMatrixAt(i, dm.matrix); }); W.oil.count = oils.length; W.oil.frustumCulled = false; add(W.oil);
  // item boxes, nitro canisters, coins
  const ib = lay.boxes.filter((b) => b.t === 'item'), nb2 = lay.boxes.filter((b) => b.t === 'nitro');
  W.itemM = new THREE.InstancedMesh(new THREE.BoxGeometry(1.5, 1.5, 1.5), new THREE.MeshStandardMaterial({ color: '#2de3ff', emissive: '#14b8ff', emissiveIntensity: 1.4, roughness: 0.15, metalness: 0.2, transparent: true, opacity: 0.72 }), Math.max(1, ib.length)); W.itemM.frustumCulled = false; W.itemM.count = ib.length; add(W.itemM); W.itemList = ib;
  W.gemM = new THREE.InstancedMesh(new THREE.OctahedronGeometry(0.5), new THREE.MeshBasicMaterial({ color: '#ffd23f', toneMapped: false }), Math.max(1, ib.length)); W.gemM.frustumCulled = false; W.gemM.count = ib.length; add(W.gemM);
  W.nitM = new THREE.InstancedMesh(new THREE.CylinderGeometry(0.42, 0.42, 1.5, 12), new THREE.MeshStandardMaterial({ color: '#2a7bff', emissive: '#2f7bff', emissiveIntensity: 1.6, roughness: 0.3, metalness: 0.6 }), Math.max(1, nb2.length)); W.nitM.frustumCulled = false; W.nitM.count = nb2.length; add(W.nitM); W.nitList = nb2;
  const cgm = new THREE.CylinderGeometry(0.55, 0.55, 0.12, 14); cgm.rotateZ(Math.PI / 2);
  W.coinM = new THREE.InstancedMesh(cgm, new THREE.MeshStandardMaterial({ color: '#ffc928', emissive: '#d89a00', emissiveIntensity: 0.9, roughness: 0.25, metalness: 0.9 }), Math.max(1, lay.coins.length)); W.coinM.frustumCulled = false; W.coinM.count = lay.coins.length; add(W.coinM);
  // glow sprites at pickups (one Points object)
  const gp = []; for (const b of lay.boxes) { trk.pos(b.s, b.d, P); gp.push(P.x, P.y + 1.2, P.z); }
  const gg = new THREE.BufferGeometry(); gg.setAttribute('position', new THREE.Float32BufferAttribute(gp, 3));
  W.pickGlow = new THREE.Points(gg, new THREE.PointsMaterial({ map: glowTex(), color: '#4fd8ff', size: 6, sizeAttenuation: true, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0.7 })); W.pickGlow.frustumCulled = false; add(W.pickGlow);
  W.signMeshes = [];
  for (const sg of lay.signs) { trk.pos(sg.s, 0, P); const m = new THREE.Mesh(new THREE.PlaneGeometry(7, 2.6), new THREE.MeshBasicMaterial({ map: signTex(sg.t === 'arrow' ? 'blue' : 'blue'), side: THREE.DoubleSide, toneMapped: false })); m.position.set(P.x + P.rx * 9.5, P.y + 2.6, P.z + P.rz * 9.5); m.rotation.y = Math.atan2(-P.tx, -P.tz) - 0.15; add(m); }

  /* ---- lights ---- */
  const sunDir = new THREE.Vector3(Math.cos(def.sunEl) * Math.cos(def.sunAz), Math.sin(def.sunEl), Math.cos(def.sunEl) * Math.sin(def.sunAz)).normalize();
  W.sunDir = sunDir;
  W.hemi = new THREE.HemisphereLight(def.hemi[0], def.hemi[1], def.hemiI); W.group.add(W.hemi);
  W.sun = new THREE.DirectionalLight(def.sun, def.sunI); W.sun.castShadow = q.shadows;
  W.sun.shadow.mapSize.set(2048, 2048); const sc2 = W.sun.shadow.camera; sc2.left = -60; sc2.right = 60; sc2.top = 60; sc2.bottom = -60; sc2.near = 1; sc2.far = 320; W.sun.shadow.bias = -0.0006; W.sun.shadow.normalBias = 0.05;
  W.group.add(W.sun, W.sun.target); R.sunLight = W.sun;
  W.baseHemi = def.hemiI; W.baseSun = def.sunI;
  W.sky = makeSky(def);
  // environment map for reflections
  const es = new THREE.Scene(); es.add(makeSky(def)); const envRT = R.pmrem.fromScene(es, 0.02); W.envTex = envRT.texture;
  for (const m of W.envMats) m.envMap = W.envTex;
  return W;
}
function pt0(trk, s, d, P, h) { trk.pos(s, d, P); return [P.x, P.y + h, P.z]; }
function yawAtS(trk, s, P) { trk.at(s, P); return Math.atan2(-P.rz, P.rx); }
/* ============ cars, traffic, drivers ============ */
const GLBC = {}; const _gl = new GLTFLoader();
function loadGLB(url) {
  if (!GLBC[url]) GLBC[url] = new Promise((res, rej) => _gl.load(url + '?v=' + CFG.VERSION, res, undefined, rej));
  return GLBC[url];
}
const CARV = []; // every live car visual (for env intensity changes)

/** builds a car visual from the baked GLB. returns {root, tilt, wheels[], ...} */
async function makeCarVisual(carIdx, paintIdx, o = {}) {
  const def = CARS[carIdx], gl = await loadGLB('assets/cars/' + def.file + '.glb');
  const model = gl.scene.clone(true), tails = [], paints = [];
  model.traverse((n) => {
    if (!n.isMesh) return;
    n.castShadow = true; n.receiveShadow = false;
    const m = n.material.clone(); n.material = m;
    if (m.name === 'paint') { m.color.set(PAINTS[paintIdx] || PAINTS[0]); m.clearcoat = 1; m.clearcoatRoughness = 0.06; paints.push(m); }
    if (m.name === 'tail') tails.push(m);
    if (m.map) m.map.anisotropy = 4;
    if (def.file === 'car2' && m.map) { m.transparent = true; m.alphaTest = 0.02; m.depthWrite = true; m.side = THREE.FrontSide; }
    m.envMapIntensity = 1.1; if (o.env) m.envMap = o.env;
  });
  // swap in physical paint for the paintable body
  const wheels = ['FL', 'FR', 'RL', 'RR'].map((k) => { const w = model.getObjectByName('wheel_' + k); if (w) w.rotation.order = 'YXZ'; return w; });
  const tilt = new THREE.Group(); tilt.add(model);
  const root = new THREE.Group(); root.add(tilt);
  // blob shadow
  const blob = new THREE.Mesh(new THREE.PlaneGeometry(def.len * 1.25, 2.9), new THREE.MeshBasicMaterial({ map: blobTex(), transparent: true, depthWrite: false, opacity: 0.8, polygonOffset: true, polygonOffsetFactor: -5, polygonOffsetUnits: -5 }));
  blob.rotation.x = -Math.PI / 2; blob.position.y = 0.04; blob.renderOrder = 4; root.add(blob);
  // nitro flames
  const flames = [];
  for (const sx of [-0.55, 0.55]) {
    const f = new THREE.Mesh(new THREE.ConeGeometry(0.2, 1.8, 10, 1, true), new THREE.MeshBasicMaterial({ color: '#4aa8ff', transparent: true, opacity: 0.85, blending: THREE.AdditiveBlending, depthWrite: false, side: THREE.DoubleSide, toneMapped: false }));
    f.rotation.x = -Math.PI / 2; f.position.set(sx, 0.42, def.len / 2 + 0.55); f.visible = false; tilt.add(f); flames.push(f);
  }
  // head / tail glows
  const glow = [];
  const mkGlow = (x, z, col, s) => { const sp = new THREE.Sprite(new THREE.SpriteMaterial({ map: glowTex(), color: col, blending: THREE.AdditiveBlending, depthWrite: false, transparent: true, toneMapped: false })); sp.scale.set(s, s, 1); sp.position.set(x, 0.62, z); tilt.add(sp); glow.push(sp); return sp; };
  const hz = -def.len / 2 + 0.1, tz = def.len / 2 - 0.1;
  const heads = [mkGlow(-0.62, hz, '#fff2c8', 1.5), mkGlow(0.62, hz, '#fff2c8', 1.5)], tailsG = [mkGlow(-0.65, tz, '#ff2a2a', 1.1), mkGlow(0.65, tz, '#ff2a2a', 1.1)];
  tailsG.forEach((g) => { g.material.opacity = 0.55; });
  const vis = { root, tilt, model, wheels, tails, paints, blob, flames, heads, tailsG, def, camY: 1.4, smoke: 0 };
  CARV.push(vis); return vis;
}
let _blob = null;
function blobTex() { return _blob || (_blob = canvasTex(64, 64, (g) => { const gr = g.createRadialGradient(32, 32, 2, 32, 32, 31); gr.addColorStop(0, 'rgba(0,0,0,0.85)'); gr.addColorStop(0.6, 'rgba(0,0,0,0.4)'); gr.addColorStop(1, 'rgba(0,0,0,0)'); g.fillStyle = gr; g.fillRect(0, 0, 64, 64); })); }

const _cp = {};
function poseCar(vis, c, trk, dt, night) {
  trk.pos(c.s, c.d, _cp); const P = _cp;
  const hx = Math.cos(c.psi) * P.tx + Math.sin(c.psi) * P.rx, hz = Math.cos(c.psi) * P.tz + Math.sin(c.psi) * P.rz;
  const yaw = Math.atan2(-hx, -hz) + (c.spinAng || 0);
  vis.root.position.set(P.x, c.y + 0.0, P.z); vis.root.rotation.set(0, yaw, 0);
  // road pitch from slope, jump pitch, roll
  const slope = c.air ? -c.vy / Math.max(8, c.vs) : P.sl * Math.cos(c.psi);
  vis.tilt.rotation.set(-Math.atan(slope) * 0.9 - c.pitch, 0, c.roll + (c.spin > 0 ? Math.sin(c.spin * 12) * 0.05 : 0), 'YXZ');
  vis.tilt.position.y = c.nitroOn ? 0.015 : 0;
  const st = clamp(c.sIn, -1, 1) * 0.42;
  if (vis.wheels[0]) { vis.wheels[0].rotation.y = st; vis.wheels[1].rotation.y = st; }
  for (const w of vis.wheels) if (w) w.rotation.x = c.wheel;
  const f = c.nitroOn;
  for (const fl of vis.flames) { fl.visible = f; if (f) { const k = 0.8 + Math.random() * 0.5; fl.scale.set(k, k, 0.9 + Math.random() * 0.4); } }
  const br = c.brk > 0.1 || c.finished;
  for (const t of vis.tails) t.emissiveIntensity = br ? 3.2 : 0.7;
  for (const g of vis.tailsG) g.material.opacity = br ? 1 : 0.5;
  for (const g of vis.heads) g.visible = !!night;
  vis.blob.position.y = 0.04 + (c.gy - c.y);
  vis.blob.material.opacity = c.air ? clamp(0.8 - (c.y - c.gy) * 0.08, 0.15, 0.8) : 0.8;
  vis.root.visible = true;
}

/* ---------- traffic vehicles ---------- */
const TRAFFIC_COLS = ['#d8d8dc', '#1b1b20', '#a3202b', '#2d5fa6', '#d9b13a', '#3a7d4b', '#7a7d84', '#c5651f'];
const _tgeo = {};
function trafficGeo(kind, colIdx) {
  const key = kind + ':' + colIdx; if (_tgeo[key]) return _tgeo[key];
  const g = new GB(), c = hex3(TRAFFIC_COLS[colIdx % 8]), dark = [0.04, 0.04, 0.05], glass = [0.03, 0.05, 0.08], head = [5, 5, 4.2], tail = [4, 0.15, 0.1];
  const wheel = (x, z, r = 0.36) => g.box(x, r, z, 0.28, r * 2, r * 2, dark);
  if (kind === 0) { // sedan
    g.box(0, 0.62, 0, 1.8, 0.62, 4.4, c); g.box(0, 1.2, 0.2, 1.55, 0.55, 2.3, glass); g.box(0, 1.2, 0.2, 1.5, 0.5, 2.2, c, 0, 0, c);
    wheel(-0.9, -1.4); wheel(0.9, -1.4); wheel(-0.9, 1.4); wheel(0.9, 1.4);
    g.box(-0.62, 0.7, -2.2, 0.4, 0.16, 0.06, head); g.box(0.62, 0.7, -2.2, 0.4, 0.16, 0.06, head); g.box(-0.62, 0.75, 2.2, 0.4, 0.16, 0.06, tail); g.box(0.62, 0.75, 2.2, 0.4, 0.16, 0.06, tail);
  } else if (kind === 1) { // van
    g.box(0, 1.05, 0, 1.95, 1.5, 5.2, c); g.box(0, 1.5, -1.9, 1.85, 0.6, 1.2, glass); wheel(-0.95, -1.7); wheel(0.95, -1.7); wheel(-0.95, 1.7); wheel(0.95, 1.7);
    g.box(-0.65, 0.78, -2.62, 0.4, 0.2, 0.06, head); g.box(0.65, 0.78, -2.62, 0.4, 0.2, 0.06, head); g.box(-0.7, 0.85, 2.62, 0.35, 0.3, 0.06, tail); g.box(0.7, 0.85, 2.62, 0.35, 0.3, 0.06, tail);
  } else { // truck
    g.box(0, 1.7, 1.2, 2.45, 2.6, 6.8, mulCol(c, 0.9)); g.box(0, 1.35, -3.15, 2.3, 1.9, 2.1, c); g.box(0, 1.9, -3.9, 2.1, 0.8, 0.5, glass);
    for (const z of [-3.2, 1.0, 2.6, 4.0]) { wheel(-1.1, z, 0.5); wheel(1.1, z, 0.5); }
    g.box(-0.85, 0.85, -4.22, 0.45, 0.22, 0.06, head); g.box(0.85, 0.85, -4.22, 0.45, 0.22, 0.06, head); g.box(-0.9, 0.9, 4.62, 0.4, 0.3, 0.06, tail); g.box(0.9, 0.9, 4.62, 0.4, 0.3, 0.06, tail);
  }
  return (_tgeo[key] = g.build());
}
let _tmat = null;
function trafficMat() { return _tmat || (_tmat = new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.4, metalness: 0.35, envMapIntensity: 0.9 })); }

/* ---------- drivers (menu showroom) ---------- */
async function makeDriver(idx) {
  const d = DRIVERS[idx], gl = await loadGLB('assets/' + (d.file === 'mannequin' ? 'mannequin' : 'avatars/' + d.file) + '.glb');
  const obj = SkeletonUtils.clone(gl.scene);
  obj.traverse((n) => { if (n.isMesh || n.isSkinnedMesh) { n.frustumCulled = false; n.castShadow = true; if (d.suit) { n.material = n.material.clone(); n.material.color.set(d.suit); n.material.roughness = 0.45; n.material.metalness = 0.15; } } });
  const box = new THREE.Box3().setFromObject(obj), sz = box.getSize(new THREE.Vector3());
  const k = d.h / Math.max(0.01, sz.y); obj.scale.multiplyScalar(k); obj.updateMatrixWorld(true);
  const b2 = new THREE.Box3().setFromObject(obj); obj.position.y -= b2.min.y; const wrap = new THREE.Group(); wrap.add(obj);
  if (d.file === 'mannequin') {
    let head = null; obj.traverse((n) => { if (n.isBone && /^head$/i.test(n.name)) head = n; });
    if (head) {
      const hm = new THREE.Mesh(new THREE.SphereGeometry(0.15 / k, 20, 14), new THREE.MeshStandardMaterial({ color: d.helmet, roughness: 0.25, metalness: 0.5 })); hm.position.set(0, 0.07 / k, 0.01 / k); hm.scale.set(1, 1.08, 1.1);
      const vz = new THREE.Mesh(new THREE.SphereGeometry(0.1 / k, 16, 10, 0, TAU, 0, Math.PI * 0.5), new THREE.MeshStandardMaterial({ color: '#05060a', roughness: 0.05, metalness: 0.9 })); vz.rotation.x = Math.PI * 0.5; vz.position.set(0, 0.075 / k, 0.075 / k); vz.scale.set(1.15, 1, 0.7);
      head.add(hm, vz);
    }
  }
  let mixer = null;
  if (gl.animations && gl.animations.length) { mixer = new THREE.AnimationMixer(obj); const clip = gl.animations.find((a) => a.name === d.anim) || gl.animations[0]; mixer.clipAction(clip).play(); }
  return { obj: wrap, mixer };
}
/* ============ particles + screen fx ============ */
class Parts {
  constructor(n, additive) {
    this.n = n; this.i = 0;
    this.pos = new Float32Array(n * 3); this.vel = new Float32Array(n * 3); this.life = new Float32Array(n); this.max = new Float32Array(n).fill(1);
    this.s0 = new Float32Array(n); this.s1 = new Float32Array(n); this.col = new Float32Array(n * 4); this.grav = new Float32Array(n);
    this.aSize = new Float32Array(n); this.aCol = new Float32Array(n * 4);
    const g = new THREE.BufferGeometry(); this.gPos = new THREE.BufferAttribute(this.pos, 3); this.gSize = new THREE.BufferAttribute(this.aSize, 1); this.gCol = new THREE.BufferAttribute(this.aCol, 4);
    g.setAttribute('position', this.gPos); g.setAttribute('aSize', this.gSize); g.setAttribute('aCol', this.gCol);
    this.mat = new THREE.ShaderMaterial({
      uniforms: { uScale: { value: 600 } }, transparent: true, depthWrite: false, blending: additive ? THREE.AdditiveBlending : THREE.NormalBlending,
      vertexShader: 'attribute float aSize; attribute vec4 aCol; varying vec4 vC; uniform float uScale; void main(){ vC=aCol; vec4 mv=modelViewMatrix*vec4(position,1.0); gl_PointSize=clamp(aSize*uScale/max(0.5,-mv.z),0.0,160.0); gl_Position=projectionMatrix*mv; }',
      fragmentShader: 'varying vec4 vC; void main(){ vec2 p=gl_PointCoord-0.5; float d=length(p)*2.0; float a=smoothstep(1.0,0.0,d); a*=a; gl_FragColor=vec4(vC.rgb,vC.a*a); if(gl_FragColor.a<0.01) discard; }',
    });
    this.mesh = new THREE.Points(g, this.mat); this.mesh.frustumCulled = false; this.mesh.renderOrder = additive ? 6 : 5;
    for (let k = 0; k < n; k++) this.pos[k * 3 + 1] = -9999;
  }
  emit(x, y, z, vx, vy, vz, life, s0, s1, r, g, b, a, grav) {
    const k = this.i; this.i = (this.i + 1) % this.n; const p = k * 3;
    this.pos[p] = x; this.pos[p + 1] = y; this.pos[p + 2] = z; this.vel[p] = vx; this.vel[p + 1] = vy; this.vel[p + 2] = vz;
    this.life[k] = life; this.max[k] = life; this.s0[k] = s0; this.s1[k] = s1; this.col[k * 4] = r; this.col[k * 4 + 1] = g; this.col[k * 4 + 2] = b; this.col[k * 4 + 3] = a; this.grav[k] = grav || 0;
  }
  update(dt) {
    for (let k = 0; k < this.n; k++) {
      if (this.life[k] <= 0) { if (this.aSize[k] !== 0) { this.aSize[k] = 0; this.pos[k * 3 + 1] = -9999; } continue; }
      this.life[k] -= dt; const t = 1 - Math.max(0, this.life[k]) / this.max[k], p = k * 3;
      this.vel[p + 1] -= this.grav[k] * dt; this.pos[p] += this.vel[p] * dt; this.pos[p + 1] += this.vel[p + 1] * dt; this.pos[p + 2] += this.vel[p + 2] * dt;
      this.aSize[k] = lerp(this.s0[k], this.s1[k], t);
      this.aCol[k * 4] = this.col[k * 4]; this.aCol[k * 4 + 1] = this.col[k * 4 + 1]; this.aCol[k * 4 + 2] = this.col[k * 4 + 2]; this.aCol[k * 4 + 3] = this.col[k * 4 + 3] * (1 - t) * Math.min(1, t * 12 + 0.2);
    }
    this.gPos.needsUpdate = true; this.gSize.needsUpdate = true; this.gCol.needsUpdate = true;
  }
}
const FX = { smoke: null, fire: null, lines: [], shake: 0, flash: 0, speedK: 0 };
function initFX(scene, q) {
  FX.smoke = new Parts(q.parts, false); FX.fire = new Parts(Math.round(q.parts * 0.7), true);
  scene.add(FX.smoke.mesh, FX.fire.mesh);
  const cv = $('fx'); FX.cv = cv; FX.g = cv.getContext('2d');
  FX.lines = []; for (let i = 0; i < 46; i++) FX.lines.push({ a: Math.random() * TAU, r: Math.random(), l: Math.random() });
}
function fxUpdate(dt) {
  if (!FX.smoke) return;
  const h = R.renderer.domElement.height, sc = h / (2 * Math.tan(R.cam.fov * Math.PI / 360));
  FX.smoke.mat.uniforms.uScale.value = sc; FX.fire.mat.uniforms.uScale.value = sc;
  FX.smoke.update(dt); FX.fire.update(dt);
  FX.shake = Math.max(0, FX.shake - dt * 3); FX.flash = Math.max(0, FX.flash - dt * 2.5);
}
function fxSmoke(x, y, z, vx, vz, s, a, col) { const c = col || [0.8, 0.8, 0.82]; FX.smoke.emit(x, y + 0.2, z, vx + (Math.random() - 0.5) * 1.5, 0.8 + Math.random() * 1.2, vz + (Math.random() - 0.5) * 1.5, 0.9 + Math.random() * 0.6, s * 0.5, s * 2.2, c[0], c[1], c[2], a, 0); }
function fxSpark(x, y, z, vx, vy, vz) { FX.fire.emit(x, y, z, vx + (Math.random() - 0.5) * 6, vy + Math.random() * 4, vz + (Math.random() - 0.5) * 6, 0.35 + Math.random() * 0.3, 0.35, 0.05, 1, 0.75, 0.3, 1, 18); }
function fxBoom(x, y, z) { for (let i = 0; i < 22; i++) { const a = Math.random() * TAU, b = Math.random() * 7; FX.fire.emit(x, y, z, Math.cos(a) * b, 3 + Math.random() * 7, Math.sin(a) * b, 0.5 + Math.random() * 0.4, 2.2, 0.4, 1, 0.5 + Math.random() * 0.3, 0.15, 1, 4); } for (let i = 0; i < 10; i++) FX.smoke.emit(x, y, z, (Math.random() - 0.5) * 6, 2 + Math.random() * 3, (Math.random() - 0.5) * 6, 1.4, 1.5, 5, 0.25, 0.25, 0.28, 0.7, 0); }
function fxLines(dt, k) {
  if (!FX.cv) { FX.cv = $('fx'); FX.g = FX.cv && FX.cv.getContext('2d'); if (!FX.g) return; }
  const cv = FX.cv, g = FX.g, w = cv.width = window.innerWidth, h = cv.height = window.innerHeight;
  g.clearRect(0, 0, w, h); FX.speedK = damp(FX.speedK, k, 5, dt);
  if (FX.flash > 0.01) { g.fillStyle = `rgba(255,255,255,${FX.flash * 0.35})`; g.fillRect(0, 0, w, h); }
  if (FX.speedK < 0.04) return;
  const cx = w / 2, cy = h * 0.46, R0 = Math.hypot(w, h) / 2; g.lineWidth = 2; g.lineCap = 'round';
  for (const l of FX.lines) {
    l.r += dt * (1.2 + FX.speedK * 2.4); if (l.r > 1) { l.r = 0.18 + Math.random() * 0.2; l.a = Math.random() * TAU; l.l = Math.random(); }
    const r0 = R0 * (0.28 + l.r * 0.8), r1 = r0 + R0 * (0.06 + 0.22 * l.l) * FX.speedK * (0.4 + l.r);
    g.strokeStyle = `rgba(190,230,255,${0.45 * FX.speedK * (1 - l.r * 0.5)})`; g.beginPath(); g.moveTo(cx + Math.cos(l.a) * r0, cy + Math.sin(l.a) * r0); g.lineTo(cx + Math.cos(l.a) * r1, cy + Math.sin(l.a) * r1); g.stroke();
  }
}
/* ============ procedural audio (Web Audio) ============ */
const Snd = {
  ctx: null, ok: false, eng: null,
  init() {
    if (this.ctx || !SAVE.set.sound) return;
    try {
      const A = window.AudioContext || window.webkitAudioContext; if (!A) return; const c = this.ctx = new A();
      this.master = c.createGain(); this.master.gain.value = 0.55; this.master.connect(c.destination);
      const nb = c.createBuffer(1, c.sampleRate * 2, c.sampleRate), d = nb.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1; this.noiseBuf = nb;
      // engine: two detuned saws + square through lowpass
      const o1 = c.createOscillator(), o2 = c.createOscillator(), o3 = c.createOscillator(); o1.type = 'sawtooth'; o2.type = 'sawtooth'; o3.type = 'square';
      const lp = c.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 600; lp.Q.value = 3; const g = c.createGain(); g.gain.value = 0;
      o1.connect(lp); o2.connect(lp); o3.connect(lp); lp.connect(g); g.connect(this.master); o1.start(); o2.start(); o3.start();
      this.eng = { o1, o2, o3, lp, g };
      // wind
      const ws = c.createBufferSource(); ws.buffer = nb; ws.loop = true; const wf = c.createBiquadFilter(); wf.type = 'bandpass'; wf.frequency.value = 700; wf.Q.value = 0.6; const wg = c.createGain(); wg.gain.value = 0; ws.connect(wf); wf.connect(wg); wg.connect(this.master); ws.start(); this.wind = { wf, wg };
      // tyre squeal
      const ts = c.createBufferSource(); ts.buffer = nb; ts.loop = true; const tf = c.createBiquadFilter(); tf.type = 'bandpass'; tf.frequency.value = 1900; tf.Q.value = 6; const tg = c.createGain(); tg.gain.value = 0; ts.connect(tf); tf.connect(tg); tg.connect(this.master); ts.start(); this.tyre = { tf, tg };
      // nitro roar
      const ns = c.createBufferSource(); ns.buffer = nb; ns.loop = true; const nf = c.createBiquadFilter(); nf.type = 'lowpass'; nf.frequency.value = 1200; const ng = c.createGain(); ng.gain.value = 0; ns.connect(nf); nf.connect(ng); ng.connect(this.master); ns.start(); this.nit = { nf, ng };
      this.ok = true;
    } catch (e) { this.ok = false; }
  },
  resume() { if (this.ctx && this.ctx.state === 'suspended') this.ctx.resume(); },
  set(p, v, t = 0.06) { try { if (Number.isFinite(v)) p.setTargetAtTime(v, this.ctx.currentTime, t); } catch (e) { /* ignore */ } },
  drive(c, on) {
    if (!this.ok) return; const e = this.eng, v = fin(c.speed), vmax = c.st.vmax * 1.2;
    if (!on) { this.set(e.g.gain, 0); this.set(this.wind.wg.gain, 0); this.set(this.tyre.tg.gain, 0); this.set(this.nit.ng.gain, 0); return; }
    const gears = [0, 20, 36, 50, 62, 74, 90], gi = clamp(gears.findIndex((x, i) => v < gears[i + 1] || i === gears.length - 2), 0, gears.length - 2);
    const f = clamp((v - gears[gi]) / (gears[gi + 1] - gears[gi]), 0, 1); c.gear = gi + 1;
    const rpm = 0.18 + f * 0.82 + (c.nitroOn ? 0.08 : 0), base = 38 + rpm * 120 * (1 + gi * 0.0);
    this.set(e.o1.frequency, base); this.set(e.o2.frequency, base * 1.005 + 0.8); this.set(e.o3.frequency, base * 0.5);
    this.set(e.lp.frequency, 320 + rpm * 1500 + (c.thr > 0 ? 500 : 0)); this.set(e.g.gain, 0.11 + (c.thr > 0 ? 0.07 : 0));
    this.set(this.wind.wg.gain, clamp(v / vmax, 0, 1) ** 2 * 0.35); this.set(this.wind.wf.frequency, 400 + v * 12);
    this.set(this.tyre.tg.gain, c.drift && !c.air ? clamp(Math.abs(c.slip) * 1.6, 0, 0.3) : 0, 0.05);
    this.set(this.nit.ng.gain, c.nitroOn ? 0.32 : 0, 0.08); this.set(this.nit.nf.frequency, 500 + v * 14);
  },
  tone(f0, f1, dur, type = 'sine', vol = 0.2, delay = 0) {
    if (!this.ok) return; const c = this.ctx, t = c.currentTime + delay, o = c.createOscillator(), g = c.createGain(); o.type = type;
    o.frequency.setValueAtTime(Math.max(20, fin(f0, 440)), t); o.frequency.exponentialRampToValueAtTime(Math.max(20, fin(f1, 440)), t + dur);
    g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(Math.max(0.0002, fin(vol, 0.1)), t + 0.012); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    o.connect(g); g.connect(this.master); o.start(t); o.stop(t + dur + 0.05);
  },
  noise(dur, f, vol = 0.3, type = 'lowpass', delay = 0) {
    if (!this.ok) return; const c = this.ctx, t = c.currentTime + delay, s = c.createBufferSource(); s.buffer = this.noiseBuf; const fl = c.createBiquadFilter(); fl.type = type; fl.frequency.value = Math.max(40, fin(f, 800)); const g = c.createGain();
    g.gain.setValueAtTime(Math.max(0.0002, fin(vol, 0.1)), t); g.gain.exponentialRampToValueAtTime(0.0001, t + dur); s.connect(fl); fl.connect(g); g.connect(this.master); s.start(t, Math.random()); s.stop(t + dur + 0.05);
  },
  beep(go) { this.tone(go ? 1180 : 620, go ? 1180 : 620, go ? 0.55 : 0.2, 'square', 0.16); },
  pickup() { this.tone(660, 990, 0.12, 'triangle', 0.2); this.tone(990, 1480, 0.14, 'triangle', 0.18, 0.08); },
  coin() { this.tone(1200, 1800, 0.08, 'square', 0.07); },
  hit(sev) { const s = clamp(sev, 0.2, 1); this.noise(0.25 + s * 0.3, 500 + s * 500, 0.5 * s + 0.15); this.tone(110, 40, 0.3, 'sine', 0.4 * s + 0.1); },
  boom() { this.noise(0.8, 400, 0.7); this.tone(90, 30, 0.7, 'sawtooth', 0.35); },
  whoosh() { this.noise(0.5, 1800, 0.18, 'bandpass'); },
  rocket() { this.noise(0.6, 2600, 0.2, 'bandpass'); this.tone(300, 900, 0.5, 'sawtooth', 0.06); },
  shield() { this.tone(400, 1200, 0.35, 'sine', 0.2); },
  boost() { this.noise(0.45, 2200, 0.28, 'bandpass'); this.tone(200, 700, 0.4, 'sawtooth', 0.08); },
  near() { this.tone(900, 1500, 0.1, 'triangle', 0.1); },
  ui() { this.tone(520, 780, 0.07, 'triangle', 0.1); },
  win() { [523, 659, 784, 1046].forEach((f, i) => this.tone(f, f, 0.25, 'triangle', 0.2, i * 0.12)); },
  warn() { this.tone(500, 500, 0.12, 'square', 0.1); this.tone(500, 500, 0.12, 'square', 0.1, 0.18); },
};
/* ============ race manager ============ */
const IN = { steer: 0, thr: 0, brk: 0, nitro: false, drift: false, item: false, reset: false, analog: false, tilt: 0, kL: 0, kR: 0, tL: 0, tR: 0 };
let RC = null; // current race
const _v = {}; const _Z = new THREE.Matrix4().makeScale(0, 0, 0);
const _o3 = new THREE.Object3D(), _q1 = new THREE.Quaternion(), _q2 = new THREE.Quaternion(), _q3 = new THREE.Quaternion(), _ax = new THREE.Vector3();
const dsig = (a, b, L) => mod(a - b + L / 2, L) - L / 2; // signed distance a-b along the loop

function disposeRace() {
  if (!RC) return;
  R.scene.remove(RC.world.group, RC.world.sky);
  for (const c of RC.cars) { R.scene.remove(c.vis.root); const i = CARV.indexOf(c.vis); if (i >= 0) CARV.splice(i, 1); }
  for (const t of RC.traffic) R.scene.remove(t.mesh);
  if (FX.smoke) R.scene.remove(FX.smoke.mesh, FX.fire.mesh);
  RC.world.group.traverse((o) => { if (o.geometry) o.geometry.dispose(); });
  R.scene.fog = null; RC = null;
}

async function startRace(trackIdx, laps) {
  G.mode = 'loading'; UI.loading(true, 'BUILDING TRACK…', 0.1);
  await new Promise((r) => setTimeout(r, 30));
  disposeRace();
  const def = TRACKS[trackIdx], q = QUAL[G.q], trk = new Track(def), lay = makeLayout(trk, def);
  const world = buildWorld(trk, lay, def, q);
  UI.loading(true, 'BUILDING TRACK…', 0.4);
  R.scene.add(world.group, world.sky);
  R.scene.fog = new THREE.FogExp2(def.fog, def.fogD * (G.q === 'low' ? 1.25 : 1));
  R.scene.background = new THREE.Color(def.fog);
  R.renderer.toneMappingExposure = def.exposure;
  initFX(R.scene, q);
  const rng = mulberry((Date.now() & 0xffff) + 17);
  // ---- cars
  const cars = [], grid = [];
  const nCars = 8; const playerSlot = 4;
  const names = AINAMES.slice().sort(() => rng() - 0.5);
  for (let i = 0; i < nCars; i++) {
    const isP = i === playerSlot, ci = isP ? SAVE.car : (i % 2), pi = isP ? SAVE.paint : Math.floor(rng() * PAINTS.length);
    UI.loading(true, 'LOADING CARS…', 0.4 + 0.5 * i / nCars);
    const vis = await makeCarVisual(ci, pi, { env: world.envTex }); R.scene.add(vis.root);
    const cd = CARS[ci];
    const c = newCar({ kind: isP ? 'player' : 'ai', name: isP ? 'YOU' : names[i % names.length], carIdx: ci, vis, idx: i });
    const col = Math.floor(i / 3), row = i % 3; c.prog = -6 - col * 9.5; c.s = mod(c.prog, trk.L); c.d = ROAD.LANES[1 + row];
    if (isP) {
      const dm = DRIVERS[SAVE.driver].mods, ue = upgLevel(SAVE.car, 'eng'), un = upgLevel(SAVE.car, 'nit'), uh = upgLevel(SAVE.car, 'hnd');
      c.st = { vmax: cd.vmax * (1 + 0.035 * ue), acc: cd.acc * (1 + 0.035 * ue), hnd: cd.hnd * (1 + 0.04 * uh), nitroCap: 100 * cd.nit * (1 + 0.1 * un), nitroRegen: (dm.nitroRegen || 1) * (1 + 0.1 * un), drift: dm.drift || 1, shield: dm.shield || 1, impact: dm.impact || 1, luck: dm.luck || 0, magnet: dm.magnet || 1 };
      c.nitro = 40; c.driverIdx = SAVE.driver;
    } else {
      const skill = 0.88 + def.diff * 0.045 + rng() * 0.07, pace = 0.90 + def.diff * 0.03 + rng() * 0.03;
      c.st = { vmax: cd.vmax * (0.97 + rng() * 0.05), acc: cd.acc, hnd: cd.hnd * 1.02, nitroCap: 100, nitroRegen: 1, drift: 1, shield: 1, impact: 1, luck: 0, magnet: 1 };
      c.ai = newAI(skill, pace, 1 + Math.floor(rng() * 3)); c.ai.lane = 1 + row; c.nitro = 30 + rng() * 40;
    }
    c.y = trk.at(c.s, _v).y; c.gy = c.y; c.invuln = 0; cars.push(c);
  }
  const player = cars[playerSlot];
  // shield bubble
  const bubble = new THREE.Mesh(new THREE.SphereGeometry(2.9, 20, 14), new THREE.MeshBasicMaterial({ color: '#3da5ff', transparent: true, opacity: 0.22, blending: THREE.AdditiveBlending, depthWrite: false, side: THREE.DoubleSide, toneMapped: false }));
  bubble.visible = false; bubble.scale.set(0.8, 0.6, 1.1); player.vis.tilt.add(bubble); bubble.position.y = 0.7; player.bubble = bubble;
  if (q.spot) {
    const sp = new THREE.SpotLight('#fff1d0', 0, 110, 0.55, 0.7, 1.1); sp.position.set(0, 0.9, -1.6); sp.target.position.set(0, 0.2, -30); player.vis.tilt.add(sp, sp.target); player.spot = sp;
  }
  // ---- traffic
  const traffic = []; const keep = lay.traffic.filter((t, i) => t.dir < 0 || (i % 40) < Math.round(q.traffic / lay.traffic.length * 40) + 8);
  for (const t of keep) {
    const mesh = new THREE.Mesh(trafficGeo(t.kind, t.col), trafficMat()); mesh.castShadow = false; mesh.frustumCulled = true; R.scene.add(mesh);
    t.mesh = mesh; t.ghost = 0; t.nearDone = -9; t.vBase = Math.abs(t.v); traffic.push(t);
  }
  UI.loading(true, 'READY', 1);
  RC = { def, trk, lay, world, cars, player, traffic, rng, laps: laps || def.laps, L: trk.L, t: 0, state: 'intro', stateT: 0, goT: 0, results: null, projectiles: [], dynOil: [], popupT: 0, camDir: new THREE.Vector2(0, -1), camInit: false, fov: 62, tunnelF: 1, lastEnv: 1, hudT: 0, coinsGot: 0, bestLap: 0, lapStart: 0, nearCount: 0, shocks: [], items: 0, startBoost: false, finishAt: 0, wrongT: 0, stuckT: 0, warned: 0, camMode: SAVE.set.cam | 0, rubber: 0 };
  RC.g = { trk, lay, cars, obstNear: (s, r) => lay.obst.filter((o) => o.on && Math.abs(dsig(o.s, s, trk.L)) < r), trafficNear: (s, r) => traffic.filter((t) => Math.abs(dsig(t.s, s, trk.L)) < r), boxNear: (s, r) => lay.boxes.filter((b) => b.on && Math.abs(dsig(b.s, s, trk.L)) < r) };
  RC.dynOilMesh = new THREE.InstancedMesh(new THREE.CircleGeometry(1, 20), new THREE.MeshStandardMaterial({ color: '#050508', roughness: 0.05, metalness: 0.5, transparent: true, opacity: 0.9, polygonOffset: true, polygonOffsetFactor: -4, polygonOffsetUnits: -4 }), 8); RC.dynOilMesh.count = 0; RC.dynOilMesh.frustumCulled = false; R.scene.add(RC.dynOilMesh);
  RC.rocketMeshes = []; for (let i = 0; i < 6; i++) { const m = new THREE.Group(); const b = new THREE.Mesh(new THREE.CylinderGeometry(0.18, 0.18, 1.5, 8), new THREE.MeshStandardMaterial({ color: '#d8d8dc', metalness: 0.7, roughness: 0.3 })); b.rotation.x = Math.PI / 2; const n = new THREE.Mesh(new THREE.ConeGeometry(0.18, 0.5, 8), new THREE.MeshStandardMaterial({ color: '#ff3d2e', emissive: '#ff2a1a', emissiveIntensity: 0.5 })); n.rotation.x = -Math.PI / 2; n.position.z = -1.0; const gl = new THREE.Sprite(new THREE.SpriteMaterial({ map: glowTex(), color: '#ff8a3a', blending: THREE.AdditiveBlending, depthWrite: false, transparent: true, toneMapped: false })); gl.scale.set(2.5, 2.5, 1); gl.position.z = 0.9; m.add(b, n, gl); m.visible = false; R.scene.add(m); RC.rocketMeshes.push(m); }
  RC.shockMesh = new THREE.Mesh(new THREE.RingGeometry(0.9, 1.0, 40), new THREE.MeshBasicMaterial({ color: '#b46bff', transparent: true, opacity: 0.8, side: THREE.DoubleSide, blending: THREE.AdditiveBlending, depthWrite: false, toneMapped: false })); RC.shockMesh.visible = false; R.scene.add(RC.shockMesh);
  for (const b of lay.boxes) { b.on = true; b.rs = 0; } for (const o of lay.obst) o.on = true; for (const c of lay.coins) c.on = true;
  for (const c of cars) poseCar(c.vis, c, trk, 0, def.stars);
  setActive(R.scene, R.cam); if (R.rp) { R.rp.scene = R.scene; R.rp.camera = R.cam; }
  G.mode = 'race'; UI.loading(false); UI.showHud(true); applyQuality();
  G.dyn = 1; resize();
  Snd.init(); Snd.resume();
  UI.setCountdown('');
}

/* ---------- helpers ---------- */
function rankCars(RCx) {
  const arr = RCx.cars.slice().sort((a, b) => (a.finished && b.finished ? a.finishT - b.finishT : a.finished ? -1 : b.finished ? 1 : b.prog - a.prog));
  arr.forEach((c, i) => { c.rank = i; }); return arr;
}
function giveItem(c) {
  if (c.item || c.itemT > 0) return;
  c.itemT = c.kind === 'player' ? 1.1 : 0.2; c.pendingItem = rollItem(RC.rng, c.rank, c.st.luck);
}
function useItem(c) {
  const it = c.item; if (!it || c.itemT > 0) return; c.item = null; const T = RC;
  if (c.kind === 'player') UI.popup(ITEMS[it].name, 'item');
  if (it === 'shield') { c.shield = 7 * c.st.shield; if (c.kind === 'player') Snd.shield(); }
  else if (it === 'mega') { c.mega = 4.5; c.boostT = Math.max(c.boostT, 1.2); c.boostMax = 1.2; if (c.kind === 'player') { Snd.boost(); FX.flash = 0.7; } }
  else if (it === 'magnet') { c.magnet = 9 * (c.st.magnet > 1 ? 1.2 : 1); if (c.kind === 'player') Snd.pickup(); }
  else if (it === 'oil') {
    if (T.dynOil.length >= 8) T.dynOil.shift(); T.dynOil.push({ s: mod(c.s - 7, T.L), d: c.d, t: 14, own: c, grace: 0.8, hl: 3.2, hw: 2.1 }); if (c.kind === 'player') Snd.whoosh();
  } else if (it === 'shock') {
    T.shocks.push({ s: c.s, d: c.d, t: 0, own: c, y: c.y }); if (c.kind === 'player') { Snd.boom(); FX.shake = 0.6; }
    for (const o of T.cars) { if (o === c) continue; if (Math.abs(dsig(o.s, c.s, T.L)) < 75) { if (o.shield > 0) { o.shield = 0; } else { o.slow = 2.4; o.vs *= 0.72; if (o.kind === 'player') { UI.popup('SHOCKED!', 'bad'); FX.shake = 0.8; } } } }
  } else if (it === 'rocket') {
    let tgt = null, best = 1e9; for (const o of T.cars) { if (o === c || o.finished) continue; const dd = dsig(o.s, c.s, T.L); if (dd > 4 && dd < 260) { const sc = dd + Math.abs(o.d - c.d) * 6; if (sc < best) { best = sc; tgt = o; } } }
    T.projectiles.push({ s: mod(c.s + 4, T.L), d: c.d, v: Math.max(c.vs + 55, 95), tgt, own: c, ttl: 6, mesh: null });
    if (c.kind === 'player') Snd.rocket();
  }
}
function hurt(c, o) { // damage / spin-out
  if (c.invuln > 0) return false; if (c.shield > 0) { c.shield = Math.max(0, c.shield - 2.5); return false; }
  return true;
}
function spinOut(c, dur, keep) {
  c.spin = dur; c.spinDir = Math.random() < 0.5 ? -1 : 1; c.vs *= keep; c.vd *= 0.3; c.invuln = dur + 0.8; c.drift = false;
  if (c.kind === 'player') { FX.shake = 1; Snd.hit(0.9); UI.popup('CRASH!', 'bad'); }
}

/* ---------- main update ---------- */
function updateRace(dt) {
  const T = RC; if (!T) return; const trk = T.trk, lay = T.lay, L = T.L, P = T.player, def = T.def;
  T.t += dt; T.stateT += dt;
  // --- state machine
  if (T.state === 'intro') { if (T.stateT > 3.0) { T.state = 'count'; T.stateT = 0; T.lastN = 4; } }
  else if (T.state === 'count') {
    const n = 3 - Math.floor(T.stateT); if (n !== T.lastN) { T.lastN = n; if (n >= 1) { UI.setCountdown(String(n)); Snd.beep(false); } }
    if (T.stateT >= 3) { T.state = 'go'; T.stateT = 0; UI.setCountdown('GO!'); Snd.beep(true); T.lapStart = 0; T.goT = 0; if (T.startHeld) { P.boostT = 2.0; P.boostMax = 1.3; UI.popup('PERFECT START!', 'good'); FX.flash = 0.5; } setTimeout(() => UI.setCountdown(''), 900); }
    if (T.stateT > 2.2 && (IN.thr > 0 || IN.gThr || (SAVE.set.auto && TOUCH))) { if (T.stateT < 2.95) T.startHeld = true; }
    if (T.stateT < 2.2) T.startHeld = false;
  } else if (T.state === 'go') T.goT += dt;
  const racing = T.state === 'go' || T.state === 'finish';
  // --- input
  const pin = { thr: 0, brk: 0, steer: 0, nitro: false, drift: false, brkDrift: false, analog: false };
  if (racing && !P.finished) {
    const kb = IN.kR - IN.kL + IN.tR - IN.tL; pin.steer = IN.gSteer ? IN.gSteer : (IN.analog && SAVE.set.tilt) ? IN.steer : clamp(kb, -1, 1); pin.analog = !!(IN.gSteer || (IN.analog && SAVE.set.tilt));
    const brk = (IN.brk || IN.gBrk) ? 1 : 0; pin.thr = (IN.thr > 0 || IN.gThr || (SAVE.set.auto && TOUCH && !brk)) ? 1 : 0; pin.brk = brk; pin.nitro = IN.nitro || !!IN.gNit; pin.drift = IN.drift || !!IN.gDr; pin.brkDrift = brk > 0.5 && Math.abs(pin.steer) > 0.5;
  }
  if (racing && IN.item) { IN.item = false; useItem(P); } else IN.item = false;
  if (IN.reset) { IN.reset = false; P.psi = 0; P.vd = 0; P.vs = Math.max(P.vs, 14); P.spin = 0; P.spinAng = 0; P.d = clamp(P.d, -8, 8); P.invuln = 1; }
  // rubber band toward player
  const ranked = rankCars(T);
  // --- cars
  for (const c of T.cars) {
    let inp;
    if (c === P) inp = pin;
    else if (racing && !c.finished) { inp = aiThink(c, T.g, dt); c.ai.pace0 = c.ai.pace0 || c.ai.pace; const gap = (P.prog - c.prog) / 500; c.ai.pace = c.ai.pace0 * (1 + clamp(gap * 0.06, -0.05, 0.07)); aiItems(c, T); }
    else inp = { thr: 0, brk: 0.2, steer: 0, nitro: false, drift: false, analog: true };
    if (c.finished && c !== P) { inp = { thr: 0.6, brk: 0, steer: 0, nitro: false, drift: false, analog: true }; if (!c.ai) c.ai = newAI(1, 0.8, 2); inp = aiThink(c, T.g, dt); }
    stepCar(c, inp, trk, lay, dt);
    c.thr = inp.thr; c.brk = inp.brk;
    if (c.itemT > 0) { c.itemT -= dt; if (c.itemT <= 0) { c.item = c.pendingItem; c.pendingItem = null; if (c.kind === 'player') { Snd.pickup(); } } }
    if (c.landed) { if (c.landed > 6) { if (c.kind === 'player') { c.nitro = Math.min(c.st.nitroCap, c.nitro + 18); UI.popup('PERFECT LANDING +NITRO', 'good'); FX.shake = 0.5; } } c.landed = 0; }
    if (c.wallHit) { if (c.kind === 'player') { FX.shake = Math.max(FX.shake, 0.5); Snd.hit(clamp(c.wallHit / 20, 0.2, 0.8)); } const p = c.vis.root.position; for (let i = 0; i < 6; i++) fxSpark(p.x, p.y + 0.5, p.z, 0, 2, 0); c.wallHit = 0; }
    if (c.scrape > 0.5 && !c.air) { const p = c.vis.root.position; if (Math.random() < 0.5) fxSpark(p.x, p.y + 0.4, p.z, 0, 1, 0); }
    // lap / finish
    if (c.prog >= T.laps * L && !c.finished) { c.finished = true; c.finishT = Math.max(0.1, T.t - 6.0); if (c === P) { T.state = 'finish'; T.stateT = 0; UI.popup('FINISH!', 'good'); Snd.win(); } }
    const lp = Math.floor(c.prog / L); if (lp > c.lap && lp >= 1) { c.lap = lp; if (c === P && lp < T.laps) { const lt = T.t - 6 - T.lapStart; T.lapStart = T.t - 6; if (!T.bestLap || lt < T.bestLap) T.bestLap = lt; UI.popup('LAP ' + (lp + 1) + ' / ' + T.laps, 'good'); Snd.pickup(); } }
  }
  if (T.state === 'finish' && T.stateT > 3.2 && !T.results) finishRace();
  // --- traffic
  for (const t of T.traffic) {
    t.ghost = Math.max(0, t.ghost - dt);
    t.s += t.v * dt;
    if (t.dir < 0) { if (t.s < t.z0) t.s = t.z1 - Math.random() * 30; } else t.s = mod(t.s, L);
    t.s = mod(t.s, L);
  }
  // --- rollers
  for (const r of lay.rollers) { r.d += r.vd * dt; if (r.d > 9.4) { r.d = 9.4; r.vd = -Math.abs(r.vd); } if (r.d < -9.4) { r.d = -9.4; r.vd = Math.abs(r.vd); } }
  // --- interactions
  for (const c of T.cars) interact(c, T, dt);
  carCar(T, dt);
  updateProjectiles(T, dt);
  for (let i = T.dynOil.length - 1; i >= 0; i--) { const o = T.dynOil[i]; o.t -= dt; o.grace -= dt; if (o.t <= 0) T.dynOil.splice(i, 1); }
  for (const s of T.shocks) s.t += dt; T.shocks = T.shocks.filter((s) => s.t < 0.7);
  // box respawn
  for (const b of lay.boxes) if (!b.on) { b.rs -= dt; if (b.rs <= 0) b.on = true; }
  // wrong way / stuck
  if (racing && !P.finished) {
    if (Math.abs(P.psi) > 1.2 && P.speed < 18) T.wrongT += dt; else T.wrongT = 0;
    if (P.vs < 2 && P.spin <= 0 && T.state === 'go' && T.goT > 3) T.stuckT += dt; else T.stuckT = 0;
    if (T.wrongT > 1.6 || T.stuckT > 2.5) { IN.reset = true; T.wrongT = 0; T.stuckT = 0; }
  }
}
function aiItems(c, T) {
  if (!c.item || c.itemT > 0) return; c.ai.itemWait = (c.ai.itemWait || (1 + Math.random() * 3)) - 0.016; if (c.ai.itemWait > 0) return;
  const it = c.item; let use = false;
  if (it === 'rocket') { for (const o of T.cars) { const dd = dsig(o.s, c.s, T.L); if (o !== c && dd > 10 && dd < 150 && Math.abs(o.d - c.d) < 9) use = true; } }
  else if (it === 'oil') { for (const o of T.cars) { const dd = dsig(c.s, o.s, T.L); if (o !== c && dd > 5 && dd < 40) use = true; } }
  else if (it === 'shock') { let n = 0; for (const o of T.cars) if (o !== c && Math.abs(dsig(o.s, c.s, T.L)) < 60) n++; use = n >= 2; }
  else use = true;
  if (use) { useItem(c); c.ai.itemWait = 2 + Math.random() * 4; }
}

function interact(c, T, dt) {
  const L = T.L, lay = T.lay, isP = c.kind === 'player', cp = c.vis.root.position;
  // item boxes & nitro cans
  for (const b of lay.boxes) {
    if (!b.on) continue; const ds = dsig(b.s, c.s, L); if (Math.abs(ds) > 3) continue; if (Math.abs(b.d - c.d) > 2.3) continue; if (c.air && c.y - c.gy > 2.2) continue;
    b.on = false; b.rs = b.t === 'item' ? 7 : 10;
    if (b.t === 'item') { if (!c.item && c.itemT <= 0) giveItem(c); else { c.coins += 5; } if (isP) { Snd.pickup(); } }
    else { c.nitro = Math.min(c.st.nitroCap, c.nitro + 38); if (isP) { Snd.pickup(); UI.popup('+NITRO', 'good'); } }
    for (let i = 0; i < 8; i++) { const a = Math.random() * TAU; FX.fire.emit(cp.x, cp.y + 1, cp.z, Math.cos(a) * 5, 2 + Math.random() * 3, Math.sin(a) * 5, 0.5, 0.9, 0.1, 0.4, 0.9, 1, 1, 2); }
  }
  // coins
  if (isP || c.magnet > 0) {
    const mr = (c.magnet > 0 ? 16 * c.st.magnet : 2.2), md = (c.magnet > 0 ? 9 : 1.9);
    for (const k of lay.coins) { if (!k.on) continue; const ds = dsig(k.s, c.s, L); if (Math.abs(ds) > mr || Math.abs(k.d - c.d) > md) continue; if (k.h > 0.5 && Math.abs((c.y - c.gy) - k.h) > 3 && c.magnet <= 0) continue; k.on = false; if (isP) { T.coinsGot++; c.coins++; Snd.coin(); } }
  }
  // static obstacles
  if (c.air && c.y - c.gy > 1.1) return;
  for (const o of lay.obst) {
    if (!o.on) continue; const ds = dsig(o.s, c.s, L); if (Math.abs(ds) > CARBOX.HL + o.hl) continue; if (Math.abs(o.d - c.d) > CARBOX.HW + o.hw) continue;
    if (o.t === 'cone') { o.on = false; c.vs *= 0.94; T.coneHide = true; hideInst(T.world.cones, o); fxSpark(cp.x, cp.y + 0.5, cp.z, 0, 4, 0); if (isP) Snd.hit(0.2); }
    else if (o.t === 'barrier') {
      if (c.invuln > 0) continue; o.on = false; hideInst(T.world.bars, o); fxBoom(cp.x, cp.y + 1, cp.z - 2);
      if (c.shield > 0) { c.shield = Math.max(0, c.shield - 1.5); c.vs *= 0.92; if (isP) { Snd.boom(); FX.shake = 0.5; } } else spinOut(c, 1.0, 0.45 * (1 / c.st.impact) > 0.9 ? 0.9 : 0.45 + 0.1 * (1 - c.st.impact));
    }
  }
  for (const r of lay.rollers) {
    const ds = dsig(r.s, c.s, L); if (Math.abs(ds) > CARBOX.HL + 0.6) continue; if (Math.abs(r.d - c.d) > CARBOX.HW + 0.6) continue;
    if (c.invuln > 0) continue; r.vd = -r.vd; if (c.shield > 0) { c.shield = Math.max(0, c.shield - 1.5); c.vs *= 0.9; if (isP) Snd.hit(0.5); } else spinOut(c, 0.9, 0.5);
  }
  for (const o of lay.oil) { const ds = dsig(o.s, c.s, L); if (Math.abs(ds) < o.hl + 1 && Math.abs(o.d - c.d) < o.hw + 0.4 && c.shield <= 0 && c.slick < 0.3) { c.slick = 1.5; if (isP) UI.popup('OIL!', 'bad'); } }
  for (const o of T.dynOil) { if (o.own === c && o.grace > 0) continue; const ds = dsig(o.s, c.s, L); if (Math.abs(ds) < o.hl && Math.abs(o.d - c.d) < o.hw + 0.4 && c.shield <= 0 && c.slick < 0.3) { c.slick = 1.7; if (c.speed > 38) c.spin = 0.6, c.spinDir = 1; if (isP) UI.popup('OIL SLICK!', 'bad'); } }
  // traffic
  for (const t of T.traffic) {
    const ds = dsig(t.s, c.s, L); if (Math.abs(ds) > CARBOX.HL + t.hl + 1.5) continue; const dd = t.d - c.d; const ad = Math.abs(dd);
    if (ad > CARBOX.HW + t.hw + 1.1) continue;
    const touch = Math.abs(ds) < CARBOX.HL + t.hl && ad < CARBOX.HW + t.hw;
    if (!touch) { // near miss
      if (isP && c.speed > 35 && T.t - t.nearDone > 3 && Math.abs(ds) < 3.4) { t.nearDone = T.t; c.nitro = Math.min(c.st.nitroCap, c.nitro + (t.dir < 0 ? 16 : 9)); T.nearCount++; UI.popup(t.dir < 0 ? 'CLOSE CALL! +NITRO' : 'NEAR MISS', 'good'); Snd.near(); }
      continue;
    }
    if (t.ghost > 0 || c.invuln > 0 && c.spin > 0) continue;
    const rel = Math.abs(c.vs - t.v); t.ghost = 1.4;
    if (t.dir < 0) { // head-on
      fxBoom(cp.x, cp.y + 1, cp.z); if (c.shield > 0) { c.shield = Math.max(0, c.shield - 3); c.vs *= 0.85; if (isP) { Snd.boom(); FX.shake = 0.9; UI.popup('SHIELD BROKE', 'item'); } } else spinOut(c, 1.4, 0.22);
    } else {
      const rear = ds > 0 && ad < CARBOX.HW + t.hw - 0.3;
      if (rear) { if (c.shield > 0) { c.shield = Math.max(0, c.shield - 1.5); } else { const keep = lerp(1, clamp(t.v / Math.max(c.vs, 1), 0.3, 1), 0.85 * c.st.impact); c.vs *= keep; if (rel > 22 * (1 / c.st.impact)) spinOut(c, 0.9, keep); else if (isP) { FX.shake = 0.6; Snd.hit(0.6); } } t.v += 1.5; }
      else { c.vd -= sgn(dd) * 3.5; c.vs *= 0.95; c.psi += -sgn(dd) * 0.08; if (isP) { FX.shake = 0.35; Snd.hit(0.35); } for (let i = 0; i < 6; i++) fxSpark(cp.x, cp.y + 0.5, cp.z, 0, 2, 0); }
      if (isP) UI.popup('TRAFFIC HIT', 'bad'); c.invuln = Math.max(c.invuln, 0.5);
    }
  }
}
function carCar(T, dt) {
  const L = T.L, cs = T.cars;
  for (let i = 0; i < cs.length; i++) for (let j = i + 1; j < cs.length; j++) {
    const a = cs[i], b = cs[j], ds = dsig(b.s, a.s, L); if (Math.abs(ds) > 4.7) continue; const dd = b.d - a.d; if (Math.abs(dd) > 1.95) continue;
    if (a.air || b.air) continue;
    const front = ds > 0 ? b : a, back = ds > 0 ? a : b, side = Math.abs(ds) / 4.6 < Math.abs(dd) / 1.9;
    if (side) { const push = (1.95 - Math.abs(dd)) * 0.5 * sgn(dd); a.d -= push; b.d += push; a.vd -= sgn(dd) * 1.5; b.vd += sgn(dd) * 1.5; a.vs *= 0.997; b.vs *= 0.997; }
    else {
      const rel = back.vs - front.vs; if (rel > 0) { const sev = rel; back.vs -= sev * 0.55 * (back.st.impact); front.vs += sev * 0.18; if (sev > 14 && back.shield <= 0 && back.invuln <= 0 && front.shield <= 0) { if (back.kind === 'player') UI.popup('COLLISION', 'bad'); } }
      const pen = 4.6 - Math.abs(ds); const sgnS = ds > 0 ? 1 : -1; a.prog -= sgnS * pen * 0.3; b.prog += sgnS * pen * 0.3; a.s = mod(a.s - sgnS * pen * 0.3, L); b.s = mod(b.s + sgnS * pen * 0.3, L);
    }
    if (a.kind === 'player' || b.kind === 'player') { FX.shake = Math.max(FX.shake, 0.3); if (T.t - (T.lastCC || -1) > 0.25) { Snd.hit(0.35); T.lastCC = T.t; } }
    const p = a.vis.root.position; if (Math.random() < 0.6) fxSpark(p.x, p.y + 0.5, p.z, 0, 2, 0);
  }
}
function updateProjectiles(T, dt) {
  const L = T.L;
  for (let i = T.projectiles.length - 1; i >= 0; i--) {
    const m = T.projectiles[i]; m.ttl -= dt; let dead = m.ttl <= 0;
    if (m.tgt && !m.tgt.finished) { const dd = dsig(m.tgt.s, m.s, L); m.v = Math.max(m.v, m.tgt.vs + 28); m.d += clamp((m.tgt.d - m.d) * 4, -16, 16) * dt; if (Math.abs(dd) < 3.4 && Math.abs(m.tgt.d - m.d) < 2.1) { hitRocket(T, m); dead = true; } else if (dd < -10) m.tgt = null; }
    m.s = mod(m.s + m.v * dt, L); m.d = clamp(m.d, -ROAD.LIM, ROAD.LIM);
    for (const t of T.traffic) { if (t.ghost > 0) continue; if (Math.abs(dsig(t.s, m.s, L)) < 3 && Math.abs(t.d - m.d) < 1.6) { t.ghost = 2.2; const p = T.trk.pos(t.s, t.d, {}); fxBoom(p.x, p.y + 1, p.z); dead = true; if (m.own.kind === 'player') Snd.boom(); } }
    for (const o of T.lay.obst) if (o.on && o.t !== 'cone' && Math.abs(dsig(o.s, m.s, L)) < 2.5 && Math.abs(o.d - m.d) < o.hw + 0.5) { o.on = false; hideInst(o.t === 'barrier' ? T.world.bars : T.world.cones, o); const p = T.trk.pos(o.s, o.d, {}); fxBoom(p.x, p.y + 1, p.z); dead = true; }
    if (dead) T.projectiles.splice(i, 1);
  }
}
function hitRocket(T, m) {
  const c = m.tgt, p = c.vis.root.position; fxBoom(p.x, p.y + 1, p.z);
  if (c.kind === 'player') { Snd.boom(); }
  if (c.shield > 0) { c.shield = 0; if (c.kind === 'player') UI.popup('SHIELD BLOCKED', 'item'); return; }
  if (c.invuln > 0 && c.spin > 0) return;
  c.spin = 1.4; c.spinDir = 1; c.vs *= 0.35; c.invuln = 2.0; c.drift = false;
  if (c.kind === 'player') { FX.shake = 1; UI.popup('ROCKET HIT!', 'bad'); }
  else if (m.own.kind === 'player') UI.popup('HIT ' + c.name + '!', 'good');
}
function hideInst(im, o) { if (!im || o._i === undefined) return; im.setMatrixAt(o._i, _Z); im.instanceMatrix.needsUpdate = true; }

function finishRace() {
  const T = RC; const P = T.player; T.state = 'done';
  // estimate finish time for unfinished
  const rows = T.cars.map((c) => { let t = c.finishT; if (!c.finished) { const rem = T.laps * T.L - c.prog; t = (T.t - 6) + rem / Math.max(35, c.speed * 0.9); } return { c, t, name: c.name, you: c === P }; }).sort((a, b) => a.t - b.t);
  rows.forEach((r, i) => { r.pos = i + 1; });
  const pos = rows.findIndex((r) => r.you) + 1, rewardTbl = [900, 600, 450, 320, 240, 170, 120, 80];
  const reward = Math.round(rewardTbl[pos - 1] * (0.8 + T.def.diff * 0.25)) + T.coinsGot * 12 + T.nearCount * 15;
  SAVE.coins += reward; SAVE.races++; if (pos === 1) SAVE.wins++;
  const tt = rows.find((r) => r.you).t, key = T.def.id + ':' + T.laps; if (!SAVE.best[key] || tt < SAVE.best[key]) { SAVE.best[key] = tt; T.newBest = true; }
  save(); T.results = { rows, pos, reward, coinsGot: T.coinsGot, near: T.nearCount, time: tt, bestLap: T.bestLap, newBest: !!T.newBest };
  UI.showResults(T.results);
}

/* ---------- visuals / camera / hud ---------- */
function renderRace(dt) {
  const T = RC; if (!T) return; const trk = T.trk, P = T.player, def = T.def, night = !!def.stars, W = T.world;
  const cam = R.cam; const view = SAVE.set.cam | 0;
  // car visuals
  const pp = P.vis.root.position;
  for (const c of T.cars) {
    poseCar(c.vis, c, trk, dt, night);
    const dist = Math.abs(dsig(c.s, P.s, T.L)); c.vis.root.visible = dist < 600 || c === P;
    if (c.kind === 'ai' && !c.air && c.drift && Math.random() < 0.7) { const p = c.vis.root.position; fxSmoke(p.x, p.y + 0.1, p.z, 0, 0, 1.1, 0.35); }
  }
  // player fx
  const vp = P.vis; const wp = vp.root.position;
  if (P.drift && !P.air && Math.abs(P.slip) > 0.08) { for (const sx of [-0.9, 0.9]) { const wx = wp.x + Math.cos(vp.root.rotation.y) * sx + Math.sin(vp.root.rotation.y) * 1.4, wz = wp.z - Math.sin(vp.root.rotation.y) * sx + Math.cos(vp.root.rotation.y) * 1.4; fxSmoke(wx, wp.y, wz, 0, 0, 1.4, 0.5); if (Math.random() < 0.35) FX.fire.emit(wx, wp.y + 0.15, wz, 0, 1, 0, 0.3, 0.3, 0.05, 1, 0.8, 0.4, 0.8, 8); } }
  if (P.nitroOn) { const fw = vp.def.len / 2 + 0.5, yaw = vp.root.rotation.y; for (const sx of [-0.55, 0.55]) { const px = wp.x + Math.sin(yaw) * fw + Math.cos(yaw) * sx, pz = wp.z + Math.cos(yaw) * fw - Math.sin(yaw) * sx; FX.fire.emit(px, wp.y + 0.45, pz, 0, 0.3, 0, 0.22, 0.7, 0.1, 0.3, 0.6, 1, 0.8, 0); } }
  if (P.boostT > 0 && !P.nitroOn && Math.random() < 0.6) { const yaw = vp.root.rotation.y; FX.fire.emit(wp.x + Math.sin(yaw) * 2.4, wp.y + 0.45, wp.z + Math.cos(yaw) * 2.4, 0, 0.3, 0, 0.2, 0.6, 0.1, 1, 0.5, 0.2, 0.8, 0); }
  P.bubble.visible = P.shield > 0; if (P.shield > 0) P.bubble.material.opacity = P.shield < 1.5 ? 0.1 + 0.15 * (Math.sin(T.t * 25) > 0) : 0.22;
  vp.model.visible = view !== 2 || T.state === 'intro';
  // traffic meshes
  for (const t of T.traffic) {
    const d = dsig(t.s, P.s, T.L), vis = d > -90 && d < (QUAL[G.q].far * 0.6); t.mesh.visible = vis && !(t.ghost > 0 && Math.sin(T.t * 40) > 0);
    if (!vis) continue; trk.pos(t.s, t.d, _v); const hx = t.dir > 0 ? _v.tx : -_v.tx, hz = t.dir > 0 ? _v.tz : -_v.tz; t.mesh.position.set(_v.x, _v.y, _v.z); t.mesh.rotation.y = Math.atan2(-hx, -hz);
  }
  // dynamic instanced: boxes, coins, rollers, oil
  const tt = T.t, near = (s) => Math.abs(dsig(s, P.s, T.L)) < 380;
  const place = (im, i, s, d, h, rot, sx) => { trk.pos(s, d, _v); _o3.position.set(_v.x, _v.y + h + rampH(T.lay, s, d), _v.z); _o3.rotation.set(0, Math.atan2(-_v.tx, -_v.tz) + rot, 0); _o3.scale.setScalar(sx); _o3.updateMatrix(); im.setMatrixAt(i, _o3.matrix); };
  W.itemList.forEach((b, i) => { if (!b.on || !near(b.s)) { if (!b._h) { W.itemM.setMatrixAt(i, _Z); W.gemM.setMatrixAt(i, _Z); b._h = !b.on; } if (!b.on) return; if (!near(b.s)) return; } b._h = false; place(W.itemM, i, b.s, b.d, 1.5 + Math.sin(tt * 2 + b.s) * 0.2, tt * 1.2, 1); place(W.gemM, i, b.s, b.d, 1.5 + Math.sin(tt * 2 + b.s) * 0.2, -tt * 2.5, 1); });
  W.nitList.forEach((b, i) => { if (!b.on) { W.nitM.setMatrixAt(i, _Z); return; } if (!near(b.s)) return; place(W.nitM, i, b.s, b.d, 1.3 + Math.sin(tt * 3 + b.s) * 0.15, tt * 2, 1); });
  W.itemM.instanceMatrix.needsUpdate = true; W.gemM.instanceMatrix.needsUpdate = true; W.nitM.instanceMatrix.needsUpdate = true;
  T.lay.coins.forEach((k, i) => { if (!k.on) { if (!k._h) { W.coinM.setMatrixAt(i, _Z); k._h = true; } return; } if (!near(k.s)) return; place(W.coinM, i, k.s, k.d, 1.0 + k.h, tt * 3 + k.s, 1); });
  W.coinM.instanceMatrix.needsUpdate = true;
  T.lay.rollers.forEach((r, i) => { trk.pos(r.s, r.d, _v); _q1.setFromAxisAngle(_ax.set(0, 1, 0), Math.atan2(-_v.tx, -_v.tz)); _q2.setFromAxisAngle(_ax.set(1, 0, 0), Math.PI / 2); _q3.setFromAxisAngle(_ax.set(0, 1, 0), r.d * 2); _q1.multiply(_q2).multiply(_q3); _o3.position.set(_v.x, _v.y + 0.55, _v.z); _o3.quaternion.copy(_q1); _o3.scale.set(1, 1, 1); _o3.updateMatrix(); W.roll.setMatrixAt(i, _o3.matrix); }); W.roll.instanceMatrix.needsUpdate = true;
  const doil = RC.dynOilMesh; doil.count = T.dynOil.length; T.dynOil.forEach((o, i) => { trk.pos(o.s, o.d, _v); _o3.position.set(_v.x, _v.y + 0.07, _v.z); _o3.rotation.set(-Math.PI / 2, 0, Math.atan2(_v.tx, _v.tz)); _o3.scale.set(o.hw, o.hl, 1); _o3.updateMatrix(); doil.setMatrixAt(i, _o3.matrix); }); doil.instanceMatrix.needsUpdate = true;
  T.rocketMeshes.forEach((m, i) => { const r = T.projectiles[i]; if (!r) { m.visible = false; return; } m.visible = true; trk.pos(r.s, r.d, _v); m.position.set(_v.x, _v.y + 0.8, _v.z); m.rotation.y = Math.atan2(-_v.tx, -_v.tz); FX.fire.emit(_v.x, _v.y + 0.8, _v.z, 0, 0.2, 0, 0.35, 0.9, 0.1, 1, 0.55, 0.2, 0.7, 0); });
  const sk = T.shocks[0]; if (sk) { trk.pos(sk.s, sk.d, _v); T.shockMesh.visible = true; T.shockMesh.position.set(_v.x, _v.y + 0.5, _v.z); T.shockMesh.rotation.x = -Math.PI / 2; const k = sk.t / 0.7; T.shockMesh.scale.setScalar(2 + k * 75); T.shockMesh.material.opacity = 0.8 * (1 - k); } else T.shockMesh.visible = false;
  W.groundTex && W.ground.position.set(0, -0.2, 0); W.ground.position.x = cam.position.x; W.ground.position.z = cam.position.z;
  if (W.groundTex) { W.groundTex.offset.set(cam.position.x / 200, -cam.position.z / 200); }
  for (const f of W.anim) f(tt);
  // tunnel lighting
  let tf = 1; for (const tn of W.tunnels) { if (P.s > tn.s0 && P.s < tn.s1) { const depth = Math.min(P.s - tn.s0, tn.s1 - P.s); tf = Math.min(tf, 0.18 + 0.82 * clamp(1 - depth / 26, 0, 1)); } }
  T.tunnelF = damp(T.tunnelF, tf, 6, dt);
  W.hemi.intensity = W.baseHemi * (0.25 + 0.75 * T.tunnelF); W.sun.intensity = W.baseSun * T.tunnelF;
  if (Math.abs(T.lastEnv - T.tunnelF) > 0.03) { T.lastEnv = T.tunnelF; const k = 0.25 + 0.75 * T.tunnelF; for (const m of W.envMats) m.envMapIntensity = (m === W.envMats[0] ? (def.wet ? 1.3 : 0.7) : 0.6) * k; for (const v of CARV) v.model.traverse((n) => { if (n.isMesh) n.material.envMapIntensity = 1.1 * k; }); }
  if (P.spot) P.spot.intensity = (night ? 160 : 60 * (1 - T.tunnelF) * 3) * (view === 2 ? 0.6 : 1);
  W.sun.position.set(pp.x + W.sunDir.x * 160, pp.y + W.sunDir.y * 160, pp.z + W.sunDir.z * 160); W.sun.target.position.copy(pp); W.sun.target.updateMatrixWorld();
  W.sky.position.copy(cam.position);
  updateCamera(T, dt, view);
  // fx + hud
  fxUpdate(dt);
  const sK = clamp((P.speed - 52) / 45, 0, 1) * 0.8 + (P.nitroOn ? 0.55 : 0) + (P.boostT > 0 ? 0.25 : 0);
  fxLines(dt, clamp(sK, 0, 1));
  Snd.drive(P, G.mode === 'race' && T.state !== 'done' && !G.paused);
  T.hudT -= dt; UI.hudFrame(T, P, T.hudT <= 0); if (T.hudT <= 0) T.hudT = 0.07;
  // zone warnings
  const zn = zoneAhead(T.lay, P.s, T.L, 260), zi = zoneAt(T.lay, P.s, T.L); const wk = zi ? zi.t + zi.s0 : zn ? 'a' + zn.t + zn.s0 : '';
  if (wk !== T.warnKey) { T.warnKey = wk; const z = zi || zn; if (z) { const msg = z.t === 'onc' ? 'WRONG-WAY LANES · ONCOMING TRAFFIC' : z.t === 'cons' ? 'CONSTRUCTION ZONE · CHOOSE A GAP' : 'ROLLING BARRELS · OIL'; UI.warn(msg, z.t === 'onc'); if (T.state === 'go') Snd.warn(); } else UI.warn('', false); }
}
const _ttv = {}; function _tt(trk, s) { return trk.at(s, _ttv); }

function updateCamera(T, dt, view) {
  const P = T.player, cam = R.cam, trk = T.trk, wp = P.vis.root.position;
  const spk = clamp(P.speed / 90, 0, 1);
  trk.at(P.s, _v);
  const hx = Math.cos(P.psi) * _v.tx + Math.sin(P.psi) * _v.rx, hz = Math.cos(P.psi) * _v.tz + Math.sin(P.psi) * _v.rz;
  // intro orbit
  if (T.state === 'intro') {
    const k = T.stateT / 3.0, a = lerp(2.4, 0.2, k) + Math.PI, r = lerp(14, 9, k), x = wp.x + Math.sin(a) * r * 0.9 + _v.tx * 0, z = wp.z + Math.cos(a) * r;
    cam.position.set(x, wp.y + lerp(3.5, 2.2, k), z); cam.lookAt(wp.x, wp.y + 0.9, wp.z); cam.fov = 50; cam.updateProjectionMatrix(); T.camInit = false; return;
  }
  // smoothed look direction (blend heading and velocity)
  const vx = P.vs * _v.tx + P.vd * _v.rx, vz = P.vs * _v.tz + P.vd * _v.rz, vl = Math.hypot(vx, vz) || 1;
  let tx = hx * 0.65 + (vx / vl) * 0.35, tz = hz * 0.65 + (vz / vl) * 0.35; const tl = Math.hypot(tx, tz) || 1; tx /= tl; tz /= tl;
  if (!T.camInit) { T.camDir.set(tx, tz); T.camInit = true; }
  const k = 1 - Math.exp(-(view === 2 ? 14 : 5.2) * dt); T.camDir.x += (tx - T.camDir.x) * k; T.camDir.y += (tz - T.camDir.y) * k; const dl = Math.hypot(T.camDir.x, T.camDir.y) || 1; T.camDir.x /= dl; T.camDir.y /= dl;
  const dx = T.camDir.x, dz = T.camDir.y; let fov = 60 + spk * 10 + (P.nitroOn ? 9 : 0) + (P.boostT > 0 ? 4 : 0);
  if (view === 2) { cam.position.set(wp.x + dx * 0.35, wp.y + 1.18, wp.z + dz * 0.35); cam.lookAt(wp.x + dx * 30, wp.y + 1.1 + (P.air ? -P.vy * 0.05 : _v.sl * 8), wp.z + dz * 30); fov += 8; }
  else {
    const near = view === 1, dist = (near ? 5.0 : 6.7) + spk * 1.1 + (P.nitroOn ? 1.4 : 0), h = (near ? 1.7 : 2.25) + (P.air ? 0.8 : 0);
    let cx = wp.x - dx * dist, cz = wp.z - dz * dist, cy = wp.y + h + (P.air ? Math.max(0, P.y - P.gy) * 0.3 : 0);
    const sh = FX.shake * 0.22 * (0.5 + spk); cx += (Math.random() - 0.5) * sh; cy += (Math.random() - 0.5) * sh; cz += (Math.random() - 0.5) * sh;
    cam.position.set(cx, cy, cz); cam.lookAt(wp.x + dx * 8, wp.y + 1.05 + (P.air ? -P.vy * 0.06 : 0), wp.z + dz * 8);
  }
  if (T.state === 'finish' || T.state === 'done') { const a = T.stateT * 0.55; cam.position.set(wp.x + Math.sin(a) * 9, wp.y + 3, wp.z + Math.cos(a) * 9); cam.lookAt(wp.x, wp.y + 0.9, wp.z); fov = 55; }
  cam.fov = damp(cam.fov, fov, 4, dt); cam.updateProjectionMatrix();
}
/* ============ UI: menus, HUD, input ============ */
const ICONS = { rocket: '🚀', shield: '🛡️', oil: '🛢️', shock: '💥', magnet: '🧲', mega: '⚡' };
const CAMN = ['CHASE', 'CLOSE', 'HOOD'];
const FLOW = ['splash', 'menu', 'driverS', 'carS', 'trackS', 'results'];
const UI = {
  flow: 'race', dsel: 0, csel: 0, tsel: 0, laps: 2, drivers: {}, carVis: {}, busy: false, mini: null,
  screen(id) { for (const s of FLOW) $(s).classList.toggle('show', s === id); $('hud').classList.remove('show'); UI.cur = id; UI.refreshCoins(); },
  loading(on, txt, p) { const l = $('loading'); l.classList.toggle('show', !!on); if (txt) $('ld-txt').textContent = txt; if (p !== undefined) $('ld-fill').style.width = Math.round(p * 100) + '%'; },
  toast(t) { const e = $('toast'); e.textContent = t; e.style.display = 'block'; clearTimeout(UI._tt); UI._tt = setTimeout(() => { e.style.display = 'none'; }, 2200); },
  refreshCoins() { for (const e of document.querySelectorAll('.m-coins,#m-coins')) e.textContent = SAVE.coins; $('m-races').textContent = SAVE.races; $('m-wins').textContent = SAVE.wins; },
  showHud(on) { if (on) for (const s of FLOW) $(s).classList.remove('show'); $('hud').classList.toggle('show', on); $('touch').classList.toggle('on', TOUCH && on); $('touch').classList.toggle('tilt', !!SAVE.set.tilt); },
  setCountdown(t) { const e = $('h-count'); e.textContent = t; e.style.display = t ? 'block' : 'none'; if (t) { e.style.animation = 'none'; void e.offsetWidth; e.style.animation = ''; } },
  popup(text, cls) { const box = $('h-pops'); if (!box) return; while (box.children.length > 3) box.removeChild(box.firstChild); const d = document.createElement('div'); d.className = 'pop ' + (cls || ''); d.textContent = text; box.appendChild(d); setTimeout(() => d.remove(), 1700); },
  warn(msg, danger) { const w = $('h-warn'); w.style.display = msg ? 'block' : 'none'; w.textContent = msg; w.classList.toggle('danger', !!danger); },

  /* ---- showroom helpers ---- */
  async showDriver(i) {
    UI.dsel = (i + DRIVERS.length) % DRIVERS.length; const d = DRIVERS[UI.dsel], my = ++UI._dreq;
    $('d-name').textContent = d.name; $('d-title').textContent = d.title.toUpperCase(); $('d-perk').textContent = '★ ' + d.perk; $('d-bio').textContent = d.bio;
    $('d-dots').innerHTML = DRIVERS.map((_, k) => '<i class="' + (k === UI.dsel ? 'on' : '') + '"></i>').join('');
    if (!UI.drivers[UI.dsel]) { $('d-load').classList.remove('hidden'); try { UI.drivers[UI.dsel] = await makeDriver(UI.dsel); } catch (e) { UI.drivers[UI.dsel] = { obj: new THREE.Group(), mixer: null }; UI.toast('Could not load driver model'); } }
    if (my !== UI._dreq) return; $('d-load').classList.add('hidden');
    const dv = UI.drivers[UI.dsel]; showOn(dv.obj, 'driver'); SHOW.mixer = dv.mixer; Snd.ui();
  },
  async showCar(i) {
    UI.csel = (i + CARS.length) % CARS.length; const c = CARS[UI.csel], my = ++UI._creq;
    $('c-name').textContent = c.name; $('c-cls').textContent = c.cls; $('c-desc').textContent = c.desc;
    const up = (id) => upgLevel(UI.csel, id);
    $('s-spd').style.width = clamp(c.stats[0] + up('eng') * 2.5, 0, 100) + '%'; $('s-hnd').style.width = clamp(c.stats[1] + up('hnd') * 2.5, 0, 100) + '%'; $('s-nit').style.width = clamp(c.stats[2] + up('nit') * 2.5, 0, 100) + '%';
    const sw = $('c-paints'); sw.innerHTML = '';
    if (c.paintable) PAINTS.forEach((p, k) => { const e = document.createElement('div'); e.className = 'sw' + (SAVE.paint === k ? ' on' : ''); e.style.background = p; e.onclick = () => { SAVE.paint = k; save(); const v = UI.carVis[UI.csel]; if (v) for (const m of v.paints) m.color.set(p); sw.querySelectorAll('.sw').forEach((x, j) => x.classList.toggle('on', j === k)); Snd.ui(); }; sw.appendChild(e); });
    else sw.innerHTML = '<div class="bio">Factory livery</div>';
    const ub = $('c-upg'); ub.innerHTML = '';
    for (const u of UPG) {
      const lv = up(u.id), cost = upgCost(lv), maxed = lv >= UPG_MAX; const row = document.createElement('div'); row.className = 'up';
      row.innerHTML = '<div>' + u.name + '<small>' + u.desc + '</small><div class="pips">' + Array.from({ length: UPG_MAX }, (_, k) => '<i class="' + (k < lv ? 'on' : '') + '"></i>').join('') + '</div></div>';
      const b = document.createElement('button'); b.textContent = maxed ? 'MAX' : cost; b.disabled = maxed || SAVE.coins < cost;
      b.onclick = () => { if (SAVE.coins < cost || maxed) return; SAVE.coins -= cost; SAVE.upg[UI.csel + ':' + u.id] = lv + 1; save(); Snd.pickup(); UI.showCar(UI.csel); UI.refreshCoins(); };
      row.appendChild(b); ub.appendChild(row);
    }
    if (!UI.carVis[UI.csel]) { try { UI.carVis[UI.csel] = await makeCarVisual(UI.csel, SAVE.paint, { env: R.studioEnv }); UI.carVis[UI.csel].blob.visible = false; UI.carVis[UI.csel].heads.forEach((h) => { h.visible = false; }); UI.carVis[UI.csel].tailsG.forEach((h) => { h.visible = false; }); } catch (e) { UI.toast('Could not load car model'); return; } }
    if (my !== UI._creq) return; const v = UI.carVis[UI.csel]; for (const m of v.paints) m.color.set(PAINTS[SAVE.paint]);
    showOn(v.root, 'car'); Snd.ui();
  },
  buildTracks() {
    const box = $('t-cards'); box.innerHTML = '';
    TRACKS.forEach((t, i) => {
      const owned = SAVE.ownedTracks.includes(i), card = document.createElement('div'); card.className = 'card' + (i === UI.tsel ? ' on' : '');
      const best = SAVE.best[t.id + ':' + UI.laps];
      card.innerHTML = '<h3>' + t.name + '</h3><p>' + t.sub + '</p><div class="map"><canvas width="260" height="150"></canvas></div><div class="stars">' + '★'.repeat(t.diff) + '<span style="color:#26314f">' + '★'.repeat(3 - t.diff) + '</span></div><div class="best">BEST ' + fmtTime(best) + '</div>' + (owned ? '' : '<div class="lock">🔒 ' + t.price + '</div>');
      card.onclick = () => { UI.tsel = i; UI.buildTracks(); Snd.ui(); };
      box.appendChild(card); const cv = card.querySelector('canvas'); const g = cv.getContext('2d'); const trk = (UI._tr = UI._tr || {})[i] || (UI._tr[i] = new Track(t)); drawMini(g, trk, cv.width, cv.height, '#19e3ff', 3);
    });
    const t = TRACKS[UI.tsel], owned = SAVE.ownedTracks.includes(UI.tsel); $('t-ok').textContent = owned ? 'START RACE' : 'UNLOCK · ' + t.price;
    document.querySelectorAll('.chip').forEach((c) => c.classList.toggle('on', +c.dataset.l === UI.laps));
  },
  showResults(r) {
    $('r-pos').textContent = r.pos + (['ST', 'ND', 'RD'][r.pos - 1] || 'TH'); $('r-sub').textContent = r.pos === 1 ? 'VICTORY!' : r.pos <= 3 ? 'PODIUM FINISH' : 'RACE COMPLETE';
    $('r-list').innerHTML = r.rows.map((x) => '<div class="rr' + (x.you ? ' you' : '') + '"><b>' + x.pos + '</b><span>' + x.name + '</span><em>' + fmtTime(x.t) + '</em></div>').join('');
    $('r-rew').innerHTML = '+' + r.reward + ' COINS' + (r.newBest ? ' · NEW BEST TIME!' : '') + '<br><small style="color:#9fb4d8;font-size:12px">' + r.coinsGot + ' coins picked · ' + r.near + ' near-misses' + (r.bestLap ? ' · best lap ' + fmtTime(r.bestLap) : '') + '</small>';
    UI.showHud(false); $('results').classList.add('show'); UI.refreshCoins();
  },
  async toMenu() {
    disposeRace(); G.mode = 'menu'; G.paused = false; $('pause').classList.remove('show'); setActive(R.sh, R.shCam); fxLines(0, 0); Snd.drive({ speed: 0, st: { vmax: 70 } }, false);
    UI.screen('menu'); UI.showHud(false); $('hud').classList.remove('show'); UI.showCar(SAVE.car).catch(() => {}); UI.refreshCoins();
  },
  hudFrame(T, P, full) {
    const nitB = clamp(P.nitro / P.st.nitroCap, 0, 1); $('h-nit').style.width = (nitB * 100) + '%'; $('h-nit').parentElement.classList.toggle('on', P.nitroOn);
    if (!full) return;
    const k = SAVE.set.kmh ? 3.6 : 2.237; $('h-spd').textContent = Math.round(Math.max(0, P.speed) * k); document.querySelector('.h-speed span').textContent = SAVE.set.kmh ? 'KM/H' : 'MPH'; $('h-gear').textContent = P.gear || 1;
    const r = rankCars(T); $('h-pos').textContent = P.rank + 1;
    $('h-lap').textContent = Math.min(T.laps, Math.max(1, Math.floor(P.prog / T.L) + 1)) + '/' + T.laps;
    const t = Math.max(0, T.t - 6); $('h-time').textContent = fmtTime(T.state === 'go' || T.state === 'finish' ? t : 0); $('h-best').textContent = T.bestLap ? 'BEST LAP ' + fmtTime(T.bestLap) : '';
    $('h-coins').textContent = T.coinsGot;
    const d = $('h-drift').children, lvl = P.drift ? (P.driftT > 3.4 ? 3 : P.driftT > 2.0 ? 2 : P.driftT > 0.9 ? 1 : 0) : 0; for (let i = 0; i < 3; i++) d[i].className = i < lvl ? 'on' + lvl : '';
    const it = $('h-item'), ico = $('h-ico'); if (P.itemT > 0) { ico.textContent = ICONS[ITEM_KEYS[Math.floor(T.t * 14) % ITEM_KEYS.length]]; $('h-itn').textContent = '…'; it.classList.add('has'); } else if (P.item) { ico.textContent = ICONS[P.item]; $('h-itn').textContent = ITEMS[P.item].name; it.classList.add('has'); } else { ico.textContent = ''; $('h-itn').textContent = ''; it.classList.remove('has'); }
    // minimap
    const cv = $('mini'), g = cv.getContext('2d'); if (!UI.mini || UI.mini.T !== T) UI.mini = { T, base: miniBase(T.trk, 150, 150) };
    g.clearRect(0, 0, 150, 150); g.drawImage(UI.mini.base.cv, 0, 0); const m = UI.mini.base;
    for (const c of T.cars) { trkPt(T.trk, c.s, m); g.fillStyle = c === P ? '#ffffff' : '#ff5a5a'; g.beginPath(); g.arc(m.px, m.py, c === P ? 4.5 : 3, 0, TAU); g.fill(); }
    if (SAVE.set.fps && G.fps) $('fps').textContent = G.fps + ' fps · ' + G.q + ' · ' + G.dyn.toFixed(2) + 'x';
  },
};
UI._dreq = 0; UI._creq = 0;
function drawMini(g, trk, w, h, col, lw) {
  let mnx = 1e9, mxx = -1e9, mnz = 1e9, mxz = -1e9; for (let i = 0; i < trk.M; i += 4) { mnx = Math.min(mnx, trk.x[i]); mxx = Math.max(mxx, trk.x[i]); mnz = Math.min(mnz, trk.z[i]); mxz = Math.max(mxz, trk.z[i]); }
  const pad = 12, sc = Math.min((w - pad * 2) / (mxx - mnx), (h - pad * 2) / (mxz - mnz)), ox = (w - (mxx - mnx) * sc) / 2, oz = (h - (mxz - mnz) * sc) / 2;
  g.clearRect(0, 0, w, h); g.strokeStyle = col; g.lineWidth = lw; g.lineJoin = 'round'; g.beginPath();
  for (let i = 0; i <= trk.M; i += 2) { const k = i % trk.M, x = ox + (trk.x[k] - mnx) * sc, y = oz + (trk.z[k] - mnz) * sc; i ? g.lineTo(x, y) : g.moveTo(x, y); } g.stroke();
  g.fillStyle = '#fff'; g.beginPath(); g.arc(ox + (trk.x[0] - mnx) * sc, oz + (trk.z[0] - mnz) * sc, 4, 0, TAU); g.fill();
  return { mnx, mnz, sc, ox, oz };
}
function miniBase(trk, w, h) { const cv = document.createElement('canvas'); cv.width = w; cv.height = h; const g = cv.getContext('2d'); const m = drawMini(g, trk, w, h, 'rgba(25,227,255,.85)', 3); m.cv = cv; return m; }
const _mp = {}; function trkPt(trk, s, m) { trk.at(s, _mp); m.px = m.ox + (_mp.x - m.mnx) * m.sc; m.py = m.oz + (_mp.z - m.mnz) * m.sc; }

/* ---------- wiring ---------- */
function initUI() {
  const on = (id, fn) => { $(id).addEventListener('click', (e) => { Snd.init(); Snd.resume(); fn(e); }); };
  $('ver').textContent = 'v' + CFG.VERSION;
  on('b-start', () => { UI.toMenu(); });
  on('b-play', () => { UI.flow = 'race'; UI.screen('driverS'); UI.showDriver(SAVE.driver); });
  on('b-garage', () => { UI.flow = 'garage'; $('c-title').textContent = 'GARAGE'; $('c-ok').textContent = 'SAVE & EXIT'; UI.screen('carS'); UI.showCar(SAVE.car); });
  on('b-settings', () => { UI.settingsRefresh(); $('settings').classList.add('show'); });
  on('s-back', () => { $('settings').classList.remove('show'); save(); });
  document.querySelectorAll('.b-back').forEach((b) => b.addEventListener('click', () => { Snd.ui(); if (UI.cur === 'driverS') UI.toMenu(); else if (UI.cur === 'carS') { if (UI.flow === 'garage') UI.toMenu(); else { UI.screen('driverS'); UI.showDriver(SAVE.driver); } } else if (UI.cur === 'trackS') { UI.screen('carS'); UI.showCar(SAVE.car); } }));
  on('d-prev', () => UI.showDriver(UI.dsel - 1)); on('d-next', () => UI.showDriver(UI.dsel + 1));
  on('d-ok', () => { SAVE.driver = UI.dsel; save(); $('c-title').textContent = 'CHOOSE YOUR CAR'; $('c-ok').textContent = 'NEXT'; UI.screen('carS'); UI.showCar(SAVE.car); });
  on('c-prev', () => UI.showCar(UI.csel - 1)); on('c-next', () => UI.showCar(UI.csel + 1));
  on('c-ok', () => { SAVE.car = UI.csel; save(); if (UI.flow === 'garage') UI.toMenu(); else { UI.screen('trackS'); UI.buildTracks(); } });
  document.querySelectorAll('.chip').forEach((c) => c.addEventListener('click', () => { UI.laps = +c.dataset.l; UI.buildTracks(); }));
  on('t-ok', () => {
    const t = TRACKS[UI.tsel]; if (!SAVE.ownedTracks.includes(UI.tsel)) { if (SAVE.coins >= t.price) { SAVE.coins -= t.price; SAVE.ownedTracks.push(UI.tsel); save(); UI.refreshCoins(); UI.buildTracks(); Snd.pickup(); UI.toast('TRACK UNLOCKED!'); } else UI.toast('Not enough coins — win races to earn more'); return; }
    startRace(UI.tsel, UI.laps).catch((e) => { console.error(e); UI.loading(false); UI.toast('Failed to start race'); UI.toMenu(); });
  });
  on('r-again', () => { $('results').classList.remove('show'); startRace(UI.tsel, UI.laps).catch(() => UI.toMenu()); });
  on('r-garage', () => { $('results').classList.remove('show'); disposeRace(); setActive(R.sh, R.shCam); G.mode = 'menu'; UI.flow = 'garage'; $('c-title').textContent = 'GARAGE'; $('c-ok').textContent = 'SAVE & EXIT'; UI.screen('carS'); UI.showCar(SAVE.car); });
  on('r-menu', () => { $('results').classList.remove('show'); UI.toMenu(); });
  on('b-pause', () => UI.pause(true)); on('p-resume', () => UI.pause(false));
  on('p-restart', () => { UI.pause(false); startRace(UI.tsel, UI.laps).catch(() => UI.toMenu()); });
  on('p-quit', () => { UI.toMenu(); });
  on('p-cam', () => { SAVE.set.cam = ((SAVE.set.cam | 0) + 1) % 3; $('p-camv').textContent = CAMN[SAVE.set.cam]; save(); });
  // settings
  const cyc = (arr, v) => arr[(arr.indexOf(v) + 1) % arr.length];
  on('s-q', () => { SAVE.set.quality = cyc(['auto', 'low', 'medium', 'high'], SAVE.set.quality); applyQuality(); UI.settingsRefresh(); });
  on('s-snd', () => { SAVE.set.sound = !SAVE.set.sound; if (SAVE.set.sound) Snd.init(); else if (Snd.master) Snd.master.gain.value = 0; if (SAVE.set.sound && Snd.master) Snd.master.gain.value = 0.55; UI.settingsRefresh(); });
  on('s-tilt', async () => { SAVE.set.tilt = !SAVE.set.tilt; if (SAVE.set.tilt) { try { if (window.DeviceOrientationEvent && DeviceOrientationEvent.requestPermission) { const r = await DeviceOrientationEvent.requestPermission(); if (r !== 'granted') SAVE.set.tilt = false; } } catch (e) { SAVE.set.tilt = false; } } IN.analog = !!SAVE.set.tilt; UI.settingsRefresh(); });
  on('s-auto', () => { SAVE.set.auto = !SAVE.set.auto; UI.settingsRefresh(); });
  on('s-units', () => { SAVE.set.kmh = !SAVE.set.kmh; UI.settingsRefresh(); });
  on('s-fps', () => { SAVE.set.fps = !SAVE.set.fps; $('fps').style.display = SAVE.set.fps ? 'block' : 'none'; UI.settingsRefresh(); });
  $('fps').style.display = SAVE.set.fps ? 'block' : 'none';
  IN.analog = !!(SAVE.set.tilt && TOUCH);
  // install
  window.addEventListener('beforeinstallprompt', (e) => { e.preventDefault(); UI.installEv = e; $('b-install').classList.remove('hidden'); });
  $('b-install').addEventListener('click', async () => { if (!UI.installEv) return; UI.installEv.prompt(); try { await UI.installEv.userChoice; } catch (e) { /* ignore */ } UI.installEv = null; $('b-install').classList.add('hidden'); });
  window.addEventListener('appinstalled', () => $('b-install').classList.add('hidden'));
  // showroom drag
  let dragX = null; const cv = $('gl');
  cv.addEventListener('pointerdown', (e) => { if (G.mode === 'menu') dragX = e.clientX; });
  window.addEventListener('pointermove', (e) => { if (dragX !== null) { SHOW.drag += (e.clientX - dragX) * 0.006; dragX = e.clientX; } });
  window.addEventListener('pointerup', () => { dragX = null; });
  initInput();
}
UI.settingsRefresh = function () {
  $('s-q').textContent = SAVE.set.quality === 'auto' ? 'AUTO (' + curQ().toUpperCase() + ')' : SAVE.set.quality.toUpperCase(); $('s-snd').textContent = SAVE.set.sound ? 'ON' : 'OFF'; $('s-tilt').textContent = SAVE.set.tilt ? 'ON' : 'OFF';
  $('s-auto').textContent = SAVE.set.auto ? 'ON' : 'OFF'; $('s-units').textContent = SAVE.set.kmh ? 'KM/H' : 'MPH'; $('s-fps').textContent = SAVE.set.fps ? 'ON' : 'OFF';
};
UI.pause = function (p) {
  if (G.mode !== 'race' || !RC || RC.state === 'done') return; G.paused = p; $('pause').classList.toggle('show', p); $('p-camv').textContent = CAMN[SAVE.set.cam | 0];
  if (p) Snd.drive({ speed: 0, st: { vmax: 70 } }, false);
};

/* ---------- input ---------- */
function initInput() {
  const K = { ArrowLeft: 'kL', KeyA: 'kL', ArrowRight: 'kR', KeyD: 'kR' };
  window.addEventListener('keydown', (e) => {
    if (e.repeat && e.code !== 'KeyE') { if (K[e.code] || e.code === 'Space') e.preventDefault(); return; }
    if (K[e.code]) { IN[K[e.code]] = 1; e.preventDefault(); }
    else if (e.code === 'ArrowUp' || e.code === 'KeyW') { IN.thr = 1; e.preventDefault(); } else if (e.code === 'ArrowDown' || e.code === 'KeyS') { IN.brk = 1; e.preventDefault(); }
    else if (e.code === 'Space') { IN.drift = true; e.preventDefault(); } else if (e.code === 'ShiftLeft' || e.code === 'ShiftRight') IN.nitro = true;
    else if (e.code === 'KeyE' || e.code === 'ControlLeft' || e.code === 'Enter') IN.item = true; else if (e.code === 'KeyR') IN.reset = true;
    else if (e.code === 'KeyC') { SAVE.set.cam = ((SAVE.set.cam | 0) + 1) % 3; save(); } else if (e.code === 'KeyP' || e.code === 'Escape') UI.pause(!G.paused);
  });
  window.addEventListener('keyup', (e) => {
    if (K[e.code]) IN[K[e.code]] = 0; else if (e.code === 'ArrowUp' || e.code === 'KeyW') IN.thr = 0; else if (e.code === 'ArrowDown' || e.code === 'KeyS') IN.brk = 0;
    else if (e.code === 'Space') IN.drift = false; else if (e.code === 'ShiftLeft' || e.code === 'ShiftRight') IN.nitro = false;
  });
  window.addEventListener('blur', () => { IN.kL = IN.kR = IN.thr = IN.brk = 0; IN.drift = IN.nitro = false; IN.tL = IN.tR = 0; });
  const hold = (id, on, off) => {
    const b = $(id); const dn = (e) => { e.preventDefault(); b.classList.add('down'); try { b.setPointerCapture(e.pointerId); } catch (x) { /* ignore */ } on(); Snd.init(); }; const up = (e) => { b.classList.remove('down'); off(); };
    b.addEventListener('pointerdown', dn); b.addEventListener('pointerup', up); b.addEventListener('pointercancel', up); b.addEventListener('lostpointercapture', up);
  };
  hold('t-l', () => { IN.tL = 1; }, () => { IN.tL = 0; }); hold('t-r', () => { IN.tR = 1; }, () => { IN.tR = 0; });
  hold('t-nit', () => { IN.nitro = true; }, () => { IN.nitro = false; }); hold('t-dr', () => { IN.drift = true; }, () => { IN.drift = false; });
  hold('t-br', () => { IN.brk = 1; }, () => { IN.brk = 0; }); hold('t-item', () => { IN.item = true; }, () => {});
  $('h-item').style.pointerEvents = 'auto'; $('h-item').addEventListener('pointerdown', () => { IN.item = true; });
  window.addEventListener('deviceorientation', (e) => {
    if (!SAVE.set.tilt || !TOUCH) return; const a = (screen.orientation && screen.orientation.angle) || window.orientation || 0; let t = e.gamma || 0;
    if (a === 90) t = -(e.beta || 0); else if (a === 270 || a === -90) t = (e.beta || 0);
    const v = Math.abs(t) < 3 ? 0 : (t - Math.sign(t) * 3) / 22; IN.steer = clamp(v, -1, 1); IN.analog = true;
  });
}
let _gpPrev = 0;
function pollGamepad() {
  const pads = navigator.getGamepads ? navigator.getGamepads() : []; const gp = pads && pads[0]; if (!gp) return;
  const b = (i) => !!(gp.buttons[i] && gp.buttons[i].pressed), ax = gp.axes[0] || 0;
  IN.gSteer = Math.abs(ax) > 0.12 ? clamp((ax - Math.sign(ax) * 0.12) / 0.88, -1, 1) : 0;
  IN.gThr = b(0) || b(7); IN.gBrk = b(6); IN.gNit = b(2); IN.gDr = b(5) || b(1);
  const it = b(3); if (it && !_gpPrev) IN.item = true; _gpPrev = it;
}
/* ============ boot + main loop + PWA ============ */
let _last = 0, _acc = 0, _fpsN = 0, _fpsT = 0, _ema = 16;
function frame(now) {
  requestAnimationFrame(frame);
  const dtr = Math.min(0.1, (now - _last) / 1000 || 0.016); _last = now; G.time += dtr;
  pollGamepad();
  if (G.mode === 'race' && RC) {
    if (!G.paused) { let rem = Math.min(dtr, 0.05); const n = rem > 1 / 45 ? 2 : 1; for (let i = 0; i < n; i++) updateRace(rem / n); }
    renderRace(G.paused ? 0 : Math.min(dtr, 0.05));
    dynRes(now, dtr);
  } else if (G.mode === 'menu') { updateShowroom(dtr); fxLines(dtr, 0); }
  drawFrame();
  _fpsN++; _fpsT += dtr; if (_fpsT >= 0.5) { G.fps = Math.round(_fpsN / _fpsT); _fpsN = 0; _fpsT = 0; }
}
function dynRes(now, dt) {
  if (RC && (RC.state === 'intro')) return;
  _ema = _ema * 0.95 + dt * 1000 * 0.05; G.dynT = (G.dynT || 0) + dt;
  if (G.dynT < 1.2) return; G.dynT = 0;
  const lo = QUAL[G.q].pr < 1.5 ? 0.6 : 0.65;
  if (_ema > 21 && G.dyn > lo) { G.dyn = Math.max(lo, G.dyn - 0.1); resize(); } else if (_ema < 14.5 && G.dyn < 1) { G.dyn = Math.min(1, G.dyn + 0.05); resize(); }
}
async function boot() {
  try {
    initRender(); initUI(); UI.loading(true, 'LOADING…', 0.3);
    G.mode = 'menu'; setActive(R.sh, R.shCam);
    $('b-install'); UI.screen('splash'); UI.loading(true, 'LOADING CARS…', 0.6);
    await UI.showCar(SAVE.car); UI.loading(false);
    G.ready = true; requestAnimationFrame(frame);
  } catch (e) {
    console.error(e); $('ld-txt').textContent = 'Could not start: ' + (e && e.message ? e.message : e) + ' — check your connection and reload.';
  }
}
if ('serviceWorker' in navigator) {
  window.addEventListener('load', () => {
    navigator.serviceWorker.register('sw.js?v=' + CFG.VERSION).then((reg) => { reg.update().catch(() => {}); }).catch(() => {});
    let had = !!navigator.serviceWorker.controller; navigator.serviceWorker.addEventListener('controllerchange', () => { if (had) location.reload(); had = true; });
  });
}
boot();
