// Rubik's cube solver: Kociemba's two-phase search over six views of each cube (three rotations about the URF-DBL
// diagonal, each also inverted), shortening the best solution until a fixed node budget runs out. The budget counts
// search nodes, never the clock, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 2e8; // search nodes for the whole set: about 11 s on an Apple M1 Pro, about 25 s on the grader, against a 60 s wall
const CAP2 = 12; // longest phase-2 search

// Cubie cube [cp, co, ep, eo]; position i holds cubie cp[i] twisted co[i]. Corners URF UFL ULB UBR DFR DLF DBL DRB,
// edges UR UF UL UB DR DF DL DB FR FL BL BR.
type Cube = number[][];
const num = (s: string) => [...s].map((c) => parseInt(c, 36));
const cube = (cp: string, co: string, ep: string, eo: string): Cube => [num(cp), num(co), num(ep), num(eo)];
const ID = cube('01234567', '00000000', '0123456789ab', '000000000000');
const BASIC = [
  cube('30124567', '00000000', '3012456789ab', '000000000000'), // U
  cube('41207563', '20011002', '8123b56749a0', '000000000000'), // R
  cube('15230467', '12002100', '0923486715ab', '010001001100'), // F
  cube('01235674', '00000000', '0123567489ab', '000000000000'), // D
  cube('02634157', '01200210', '01a34597826b', '000000000000'), // L
  cube('01374526', '00120021', '012b456a8937', '000100010011'), // B
];

function mul(a: Cube, b: Cube): Cube {
  const c: Cube = [[], [], [], []];
  for (let i = 0; i < 8; i++) { c[0][i] = a[0][b[0][i]]; c[1][i] = (a[1][b[0][i]] + b[1][i]) % 3; }
  for (let i = 0; i < 12; i++) { c[2][i] = a[2][b[2][i]]; c[3][i] = (a[3][b[2][i]] + b[3][i]) % 2; }
  return c;
}
function inv(a: Cube): Cube {
  const c: Cube = [[], [], [], []];
  for (let i = 0; i < 8; i++) { c[0][a[0][i]] = i; c[1][a[0][i]] = (3 - a[1][i]) % 3; }
  for (let i = 0; i < 12; i++) { c[2][a[2][i]] = i; c[3][a[2][i]] = a[3][i]; }
  return c;
}
const MOVES: Cube[] = [];
for (const b of BASIC) { let c = b; for (let p = 0; p < 3; p++) { MOVES.push(c); c = mul(c, b); } }
const same = (a: Cube, b: Cube) => a.every((x, i) => x.every((y, j) => y === b[i][j]));

// Facelets (Kociemba's order U R F D L B, nine each) to cubies.
const F = 'URFDLB';
const fc = (s: string) => s.match(/../g)!.map((x) => 9 * F.indexOf(x[0]) + +x[1] - 1);
const CF = ['U9R1F3', 'U7F1L3', 'U1L1B3', 'U3B1R3', 'D3F9R7', 'D1L9F7', 'D7B9L7', 'D9R9B7'].map(fc);
const EF = ['U6R2', 'U8F2', 'U4L2', 'U2B2', 'D6R8', 'D2F8', 'D4L8', 'D8B8', 'F6R4', 'F4L6', 'B6L4', 'B4R6'].map(fc);
const CN = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EN = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function parse(s: string): Cube {
  const c: Cube = [[], [], [], []];
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    c[0][i] = CN.indexOf(s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]]);
    c[1][i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]] + s[EF[i][1]];
    const j = EN.indexOf(a);
    c[2][i] = j >= 0 ? j : EN.indexOf(a[1] + a[0]);
    c[3][i] = j >= 0 ? 0 : 1;
  }
  return c;
}

// Coordinates.
const BIN: number[][] = [];
for (let n = 0; n < 13; n++) { BIN[n] = []; for (let k = 0; k < 13; k++) BIN[n][k] = k === 0 ? 1 : n === 0 ? 0 : BIN[n - 1][k - 1] + BIN[n - 1][k]; }
function lehmer(v: number[]) {
  let x = 0;
  for (let i = 0; i < v.length; i++) { let c = 0; for (let j = i + 1; j < v.length; j++) if (v[j] < v[i]) c++; x = x * (v.length - i) + c; }
  return x;
}
function unlehmer(x: number, n: number) {
  const d: number[] = [];
  for (let i = n - 1; i >= 0; i--) { d[i] = x % (n - i); x = Math.floor(x / (n - i)); }
  const a = [...Array(n).keys()];
  return d.map((k) => a.splice(k, 1)[0]);
}
// Positions and order of the four edges b..b+3: comb * 24 + order, 0..11879.
function enc4(ep: number[], b: number) {
  let comb = 0, k = 0;
  const v: number[] = [];
  for (let p = 0; p < 12; p++) { const e = ep[p] - b; if (e >= 0 && e < 4) { comb += BIN[p][k + 1]; v[k++] = e; } }
  return comb * 24 + lehmer(v);
}
function dec4(x: number, b: number): Cube {
  const c = ID.map((a) => a.slice());
  c[2].fill(99);
  let comb = (x / 24) | 0, p = 11;
  const v = unlehmer(x % 24, 4);
  for (let k = 3; k >= 0; k--) { while (BIN[p][k + 1] > comb) p--; comb -= BIN[p][k + 1]; c[2][p] = b + v[k]; p--; }
  return c;
}
const twistOf = (c: Cube) => c[1].slice(0, 7).reduce((t, o) => t * 3 + o, 0);
const flipOf = (c: Cube) => c[3].slice(0, 11).reduce((t, o) => t * 2 + o, 0);
function decTwist(t: number): Cube {
  const c = ID.map((a) => a.slice());
  let s = 0;
  for (let i = 6; i >= 0; i--) { c[1][i] = t % 3; s += t % 3; t = (t / 3) | 0; }
  c[1][7] = (15 - s) % 3;
  return c;
}
function decFlip(t: number): Cube {
  const c = ID.map((a) => a.slice());
  let s = 0;
  for (let i = 10; i >= 0; i--) { c[3][i] = t & 1; s += t & 1; t >>= 1; }
  c[3][11] = s & 1;
  return c;
}
function table(n: number, dec: (x: number) => Cube, enc: (c: Cube) => number, moves: number[]) {
  const t = new Uint16Array(n * 18);
  for (let x = 0; x < n; x++) { const c = dec(x); for (const m of moves) t[x * 18 + m] = enc(mul(c, MOVES[m])); }
  return t;
}
const ALL = [...Array(18).keys()];
const P2M = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2
const TW = table(2187, decTwist, twistOf, ALL);
const FL = table(2048, decFlip, flipOf, ALL);
const SL = table(11880, (x) => dec4(x, 8), (c) => enc4(c[2], 8), ALL);
const UE = table(11880, (x) => dec4(x, 0), (c) => enc4(c[2], 0), ALL);
const DE = table(11880, (x) => dec4(x, 4), (c) => enc4(c[2], 4), ALL);
const CP = table(40320, (x) => { const c = ID.map((a) => a.slice()); c[0] = unlehmer(x, 8); return c; }, (c) => lehmer(c[0]), ALL);
const UD = table(40320, (x) => { const c = ID.map((a) => a.slice()); c[2] = [...unlehmer(x, 8), 8, 9, 10, 11]; return c; }, (c) => lehmer(c[2].slice(0, 8)), P2M);
const SLC = new Uint16Array(495 * 18); // slice edges' positions alone
for (let i = 0; i < SLC.length; i++) SLC[i] = (SL[((i / 18) | 0) * 24 * 18 + (i % 18)] / 24) | 0;
const SLP = new Uint16Array(24 * 18); // slice edges' order within the slice, phase 2
for (const m of P2M) for (let p = 0; p < 24; p++) SLP[p * 18 + m] = SL[(11856 + p) * 18 + m] - 11856;
// U-edge and D-edge coordinates of a phase-2 cube to the order of its eight U and D edges.
const MERGE = new Uint16Array(70 * 576);
for (let cu = 0; cu < 70; cu++) for (let pu = 0; pu < 24; pu++) for (let pd = 0; pd < 24; pd++) {
  const ep = dec4(cu * 24 + pu, 0)[2];
  const vd = unlehmer(pd, 4);
  for (let p = 0, k = 0; p < 8; p++) if (ep[p] === 99) ep[p] = 4 + vd[k++];
  MERGE[cu * 576 + pu * 24 + pd] = lehmer(ep.slice(0, 8));
}

function bfs(na: number, nb: number, ma: Uint16Array, mb: Uint16Array, goal: number, moves: number[]) {
  const t = new Int8Array(na * nb).fill(-1);
  const q = new Int32Array(na * nb);
  let head = 0, tail = 0;
  t[goal] = 0;
  q[tail++] = goal;
  while (head < tail) {
    const s = q[head++], a = (s / nb) | 0, b = s % nb, d = t[s] + 1;
    for (const m of moves) {
      const n = ma[a * 18 + m] * nb + mb[b * 18 + m];
      if (t[n] < 0) { t[n] = d; q[tail++] = n; }
    }
  }
  return t;
}
const P1A = bfs(495, 2187, SLC, TW, 494 * 2187, ALL);
const P1B = bfs(495, 2048, SLC, FL, 494 * 2048, ALL);
const P1C = bfs(2187, 2048, TW, FL, 0, ALL);
const P2A = bfs(40320, 24, CP, SLP, 0, P2M);
const P2B = bfs(40320, 24, UD, SLP, 0, P2M);

// Phase-1 distance: (slice positions, flip) reduced by the 8 rotations that keep the U-D axis (generated by U4, a
// quarter turn of the cube about it, and F2, a half turn about F-B), times twist. Exact to depth 8, else 9.
const U4 = cube('30127456', '00000000', '30127456b89a', '000000001111');
const F2 = cube('54761032', '00000000', '6547210398ba', '000000000000');
const SYM: Cube[] = [];
for (let a = 0, x = ID; a < 2; a++, x = mul(x, F2)) for (let b = 0, y = x; b < 4; b++, y = mul(y, U4)) SYM.push(y);
const SYMI = SYM.map(inv);
const conj = (c: Cube, k: number) => mul(mul(SYMI[k], c), SYM[k]);
const SYMINV = SYMI.map((x) => SYM.findIndex((y) => same(x, y)));
const TWC = new Uint16Array(2187 * 8);
for (let t = 0; t < 2187; t++) for (let k = 0; k < 8; k++) TWC[t * 8 + k] = twistOf(conj(decTwist(t), k));
// The conjugate of (comb, flip) is (COMBC, FLL(flip) ^ FLC(comb)): the flip part is affine.
const fsCube = (comb: number, flip: number) => { const c = dec4(comb * 24, 8); let k = 0; c[2] = c[2].map((e) => (e === 99 ? k++ : e)); c[3] = decFlip(flip)[3]; return c; };
const COMBC = new Uint16Array(495 * 8), FLC = new Uint16Array(495 * 8), FLL = new Uint16Array(8 * 2048);
for (let k = 0; k < 8; k++) {
  for (let c = 0; c < 495; c++) { const x = conj(fsCube(c, 0), k); COMBC[c * 8 + k] = (enc4(x[2], 8) / 24) | 0; FLC[c * 8 + k] = flipOf(x); }
  for (let f = 0; f < 2048; f++) FLL[k * 2048 + f] = flipOf(conj(fsCube(0, f), k)) ^ FLC[k];
}
const FSC = new Uint32Array(495 * 2048).fill(-1 >>> 0), FSS = new Uint8Array(495 * 2048), FSREP = new Uint32Array(130000), FSSTAB = new Uint8Array(130000);
let NFS = 0;
for (let x = 0; x < 495 * 2048; x++) {
  if (FSC[x] !== -1 >>> 0) continue;
  const comb = x >> 11, flip = x & 2047;
  FSREP[NFS] = x;
  for (let k = 0; k < 8; k++) {
    const y = (COMBC[comb * 8 + k] << 11) | (FLL[k * 2048 + flip] ^ FLC[comb * 8 + k]);
    if (y === x) FSSTAB[NFS] |= 1 << k;
    if (FSC[y] === -1 >>> 0) { FSC[y] = NFS; FSS[y] = SYMINV[k]; }
  }
  NFS++;
}
// Two entries a byte; 9 marks an entry the search to depth 8 never reached.
const P1X = new Uint8Array(Math.ceil((NFS * 2187) / 2)).fill(0x99);
{
  let frontier = new Int32Array(1), size = 1, next = new Int32Array(1 << 21);
  frontier[0] = FSC[494 << 11] * 2187;
  P1X[frontier[0] >> 1] &= frontier[0] & 1 ? 0x0f : 0xf0;
  for (let d = 1; d <= 8; d++) {
    let n = 0;
    for (let i = 0; i < size; i++) {
      const e = frontier[i], c = (e / 2187) | 0, t = e % 2187, rep = FSREP[c], comb = rep >> 11, flip = rep & 2047;
      for (let m = 0; m < 18; m++) {
        const y = (SLC[comb * 18 + m] << 11) | FL[flip * 18 + m], c2 = FSC[y], t2 = TWC[TW[t * 18 + m] * 8 + FSS[y]];
        const stab = FSSTAB[c2];
        for (let u = 0; u < 8; u++) {
          if (u > 0 && !(stab & (1 << u))) { if (stab === 1) break; continue; }
          const x = c2 * 2187 + (u ? TWC[t2 * 8 + u] : t2), sh = (x & 1) << 2;
          if (((P1X[x >> 1] >> sh) & 15) !== 9) { if (u === 0) break; continue; }
          P1X[x >> 1] = (P1X[x >> 1] & (0xf0 >> sh)) | (d << sh);
          if (u === 0 && d < 8) next[n++] = x;
        }
      }
    }
    frontier = next.slice(0, n); size = n;
  }
}
const phase1Dist = (comb: number, flip: number, t: number) => { const y = (comb << 11) | flip, x = FSC[y] * 2187 + TWC[t * 8 + FSS[y]]; return (P1X[x >> 1] >> ((x & 1) << 2)) & 15; };

// Moves allowed after a move on face lf (6: none): never the same face, and of two opposite faces U before D.
const ok = (f: number, lf: number) => lf === 6 || (f !== lf && f + 3 !== lf);
const NEXT1: number[][] = [], LAST1: number[][] = [], NEXT2: number[][] = [];
for (let lf = 0; lf < 7; lf++) {
  NEXT1[lf] = ALL.filter((m) => ok((m / 3) | 0, lf));
  LAST1[lf] = NEXT1[lf].filter((m) => ((m / 3) | 0) % 3 !== 0 && m % 3 !== 1); // phase 1 ends on a quarter turn of R F L B
  NEXT2[lf] = P2M.filter((m) => ok((m / 3) | 0, lf));
}

// Views: rotations of the cube about the URF-DBL diagonal (S), each also inverted. SIG maps a move to its conjugate
// S m S^-1, so a solution M of S C S^-1 is SIG^-1(M) for C.
const S = cube('04513762', '12122121', '18593b7a0462', '101010101111');
const SI = inv(S);
const SIG = MOVES.map((m) => MOVES.findIndex((x) => same(x, mul(mul(S, m), SI))));
const UNSIG = ALL.map((m) => SIG.indexOf(m));

const path = new Int8Array(40);
const uD = new Int32Array(40), dD = new Int32Array(40);
let valid = 0, depth1 = 0, best = 99, bestPath: number[] = [], bestView = 0, view = 0;
let nodes = 0, limit = 0, stopped = false;

function phase2(cp: number, ud: number, sl: number, d: number, togo: number, lf: number): boolean {
  if (togo === 0) return true;
  for (const m of NEXT2[lf]) {
    nodes++;
    const c = CP[cp * 18 + m], u = UD[ud * 18 + m], s = SLP[sl * 18 + m];
    if (P2A[c * 24 + s] >= togo || P2B[u * 24 + s] >= togo) continue;
    path[d] = m;
    if (phase2(c, u, s, d + 1, togo - 1, (m / 3) | 0)) return true;
  }
  return false;
}

function startPhase2(s: number, cp: number, lf: number) {
  const d1 = depth1;
  for (let i = valid; i < d1; i++) { const m = path[i]; uD[i + 1] = UE[uD[i] * 18 + m]; dD[i + 1] = DE[dD[i] * 18 + m]; }
  valid = d1;
  const u = uD[d1], ud = MERGE[((u / 24) | 0) * 576 + (u % 24) * 24 + (dD[d1] % 24)], sl = s - 11856;
  const max2 = Math.min(CAP2, best - 1 - d1);
  for (let l2 = Math.max(P2A[cp * 24 + sl], P2B[ud * 24 + sl]); l2 <= max2; l2++) {
    if (phase2(cp, ud, sl, d1, l2, lf)) { best = d1 + l2; bestPath = Array.from(path.subarray(0, best)); bestView = view; return; }
  }
}

// The same cube seen along the other two axes (S X S^-1 and S^2 X S^-2) gives two more lower bounds on the whole
// solution: their phase-1 distances, held against the moves the total length leaves.
function phase1(t: number, f: number, s: number, cp: number, t2: number, f2: number, c2: number, t3: number, f3: number, c3: number, d: number, togo: number, lf: number) {
  if (togo === 0) { startPhase2(s, cp, lf); return; }
  for (const m of togo === 1 ? LAST1[lf] : NEXT1[lf]) {
    if (++nodes > limit && best < 99) { stopped = true; return; }
    const nt = TW[t * 18 + m], nf = FL[f * 18 + m], ns = SL[s * 18 + m], c = (ns / 24) | 0;
    if (P1A[c * 2187 + nt] >= togo || P1B[c * 2048 + nf] >= togo || P1C[nt * 2048 + nf] >= togo || phase1Dist(c, nf, nt) >= togo) continue;
    const m2 = SIG[m], m3 = SIG[m2], rem = best - d - 2;
    const nt2 = TW[t2 * 18 + m2], nf2 = FL[f2 * 18 + m2], nc2 = SLC[c2 * 18 + m2];
    const nt3 = TW[t3 * 18 + m3], nf3 = FL[f3 * 18 + m3], nc3 = SLC[c3 * 18 + m3];
    if (rem < 9 && (P1C[nt2 * 2048 + nf2] > rem || P1C[nt3 * 2048 + nf3] > rem || phase1Dist(nc2, nf2, nt2) > rem || phase1Dist(nc3, nf3, nt3) > rem)) continue;
    const ncp = CP[cp * 18 + m];
    path[d] = m;
    if (valid > d) valid = d;
    phase1(nt, nf, ns, ncp, nt2, nf2, nc2, nt3, nf3, nc3, d + 1, togo - 1, (m / 3) | 0);
    if (stopped || depth1 >= best) return;
  }
}

function solve(c: Cube): number[] {
  const views: Cube[] = [];
  for (let r = 0, x = c; r < 3; r++, x = mul(mul(S, x), SI)) views.push(x, inv(x));
  const roots = views.map((v) => {
    const t = twistOf(v), f = flipOf(v), s = enc4(v[2], 8), v2 = mul(mul(S, v), SI), v3 = mul(mul(S, v2), SI);
    return {
      t, f, s, cp: lehmer(v[0]), u: enc4(v[2], 0), d: enc4(v[2], 4), h: phase1Dist((s / 24) | 0, f, t),
      x2: [twistOf(v2), flipOf(v2), (enc4(v2[2], 8) / 24) | 0], x3: [twistOf(v3), flipOf(v3), (enc4(v3[2], 8) / 24) | 0],
    };
  });
  best = 99; stopped = false;
  for (depth1 = 0; depth1 < best && !stopped; depth1++) {
    for (view = 0; view < 6 && !stopped && depth1 < best; view++) {
      const r = roots[view];
      if (r.h > depth1) continue;
      uD[0] = r.u; dD[0] = r.d; valid = 0;
      phase1(r.t, r.f, r.s, r.cp, r.x2[0], r.x2[1], r.x2[2], r.x3[0], r.x3[1], r.x3[2], 0, depth1, 6);
    }
  }
  let m = bestPath;
  if (bestView & 1) m = m.slice().reverse().map((x) => x - (x % 3) + 2 - (x % 3));
  for (let r = bestView >> 1; r > 0; r--) m = m.map((x) => UNSIG[x]);
  return m;
}

const ids = readdirSync(IN).sort();
let used = 0;
ids.forEach((id, i) => {
  const c = parse(readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim());
  nodes = 0;
  limit = (BUDGET - used) / (ids.length - i);
  const m = solve(c);
  used += nodes;
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), m.map((k) => F[(k / 3) | 0] + ['', '2', "'"][k % 3]).join(' ') + '\n');
});
