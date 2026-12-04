// Nonogram solver for random, densely-clued, near-unique puzzles: exact
// search with full line consistency. Every line's placements form a
// regular language over a small automaton (gap states and run states);
// a forward/backward pass over it yields the cells the line forces and
// its exact placement count. Propagation applies forced cells to a
// fixpoint. Search then branches inside the most constrained line: over
// its placements when there are few, otherwise over the cell whose two
// values split its placements most evenly, likelier value first.
// Puzzles are taken smallest first under a shared node budget counted in
// branch nodes -- never the clock -- so two runs are byte-identical, and
// any puzzle the budget cannot finish still gets a format-valid grid.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

function automaton(blocks) {
  const k = blocks.length;
  let sum = 0;
  for (const b of blocks) sum += b;
  const S = k + 1 + sum;
  const t0 = new Int32Array(S).fill(-1);
  const t1 = new Int32Array(S).fill(-1);
  const runAt = [];
  let idx = k + 1;
  for (let j = 0; j < k; j++) { runAt.push(idx); idx += blocks[j]; }
  for (let j = 0; j <= k; j++) { t0[j] = j; if (j < k) t1[j] = runAt[j]; }
  for (let j = 0; j < k; j++) {
    for (let l = 1; l <= blocks[j]; l++) {
      const s = runAt[j] + l - 1;
      if (l < blocks[j]) t1[s] = s + 1; else t0[s] = j + 1;
    }
  }
  const accept = new Uint8Array(S);
  accept[k] = 1;
  if (k > 0) accept[runAt[k - 1] + blocks[k - 1] - 1] = 1;
  return { S, t0, t1, accept };
}

const MAXS = 220;
const fwdB = new Uint8Array(73 * MAXS);
const bwdB = new Uint8Array(73 * MAXS);

// Analyse one line against its cells (0 unknown, 1 filled, 2 empty):
// false on contradiction, else force[] holds the forced values.
function analyse(cells, n, A, force) {
  const { S, t0, t1, accept } = A;
  const Wd = S;
  fwdB.fill(0, 0, (n + 1) * Wd);
  bwdB.fill(0, 0, (n + 1) * Wd);
  fwdB[0] = 1;
  for (let i = 0; i < n; i++) {
    const c = cells[i], base = i * Wd, next = (i + 1) * Wd;
    for (let s = 0; s < S; s++) {
      if (!fwdB[base + s]) continue;
      if (c !== 1 && t0[s] >= 0) fwdB[next + t0[s]] = 1;
      if (c !== 2 && t1[s] >= 0) fwdB[next + t1[s]] = 1;
    }
  }
  let alive = false;
  for (let s = 0; s < S; s++) if (accept[s] && fwdB[n * Wd + s]) { bwdB[n * Wd + s] = 1; alive = true; }
  if (!alive) return false;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i], base = i * Wd, next = (i + 1) * Wd;
    for (let s = 0; s < S; s++) {
      if (!fwdB[base + s]) continue;
      if (c !== 1 && t0[s] >= 0 && bwdB[next + t0[s]]) bwdB[base + s] = 1;
      if (c !== 2 && t1[s] >= 0 && bwdB[next + t1[s]]) bwdB[base + s] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    if (cells[i] !== 0) { force[i] = 0; continue; }
    const base = i * Wd, next = (i + 1) * Wd;
    let can0 = false, can1 = false;
    for (let s = 0; s < S; s++) {
      if (!fwdB[base + s]) continue;
      if (t0[s] >= 0 && bwdB[next + t0[s]]) can0 = true;
      if (t1[s] >= 0 && bwdB[next + t1[s]]) can1 = true;
    }
    if (!can0 && !can1) return false;
    force[i] = can0 && can1 ? 0 : can1 ? 1 : 2;
  }
  return true;
}

// Exact placement count of a line (capped), plus per-cell counts when
// `per` is given two arrays to fill.
const fwdC = new Float64Array(73 * MAXS);
const bwdC = new Float64Array(73 * MAXS);
function countLine(cells, n, A, cap, cnt0, cnt1) {
  const { S, t0, t1, accept } = A;
  const fwd = fwdC, bwd = bwdC;
  fwd.fill(0, 0, (n + 1) * S);
  bwd.fill(0, 0, (n + 1) * S);
  fwd[0] = 1;
  for (let i = 0; i < n; i++) {
    const c = cells[i], base = i * S, next = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      const w = fwd[base + s];
      if (!w) continue;
      if (c !== 1 && t0[s] >= 0) fwd[next + t0[s]] = Math.min(cap, fwd[next + t0[s]] + w);
      if (c !== 2 && t1[s] >= 0) fwd[next + t1[s]] = Math.min(cap, fwd[next + t1[s]] + w);
    }
  }
  let total = 0;
  for (let s = 0; s < S; s++) if (accept[s]) { bwd[n * S + s] = 1; total = Math.min(cap, total + fwd[n * S + s]); }
  if (cnt0) {
    for (let i = n - 1; i >= 0; i--) {
      const c = cells[i], base = i * S, next = (i + 1) * S;
      for (let s = 0; s < S; s++) {
        if (!fwd[base + s]) continue;
        let w = 0;
        if (c !== 1 && t0[s] >= 0) w += bwd[next + t0[s]];
        if (c !== 2 && t1[s] >= 0) w += bwd[next + t1[s]];
        if (w > 0) bwd[base + s] = Math.min(cap, w);
      }
    }
    for (let i = 0; i < n; i++) {
      const base = i * S, next = (i + 1) * S;
      let n0 = 0, n1 = 0;
      for (let s = 0; s < S; s++) {
        const w = fwd[base + s];
        if (!w) continue;
        if (t0[s] >= 0 && bwd[next + t0[s]]) n0 = Math.min(cap, n0 + w * bwd[next + t0[s]]);
        if (t1[s] >= 0 && bwd[next + t1[s]]) n1 = Math.min(cap, n1 + w * bwd[next + t1[s]]);
      }
      cnt0[i] = n0; cnt1[i] = n1;
    }
  }
  return total;
}

let nodeBudget = 0;

function solvePuzzle(W, H, rowClues, colClues, budget, seed) {
  nodeBudget = budget;
  const lines = [];
  for (let r = 0; r < H; r++) lines.push({ auto: automaton(rowClues[r]), off: r * W, step: 1, len: W, cross: 0 });
  for (let c = 0; c < W; c++) lines.push({ auto: automaton(colClues[c]), off: c, step: W, len: H, cross: 1 });
  const maxLen = Math.max(W, H);
  const scratch = new Int8Array(maxLen);
  const force = new Int8Array(maxLen);
  const cnt0 = new Float64Array(maxLen);
  const cnt1 = new Float64Array(maxLen);
  const lineCells = (g, L) => { for (let i = 0; i < L.len; i++) scratch[i] = g[L.off + i * L.step]; };

  const queue = [];
  const inq = new Uint8Array(lines.length);
  function propagate(g, seeds) {
    queue.length = 0;
    inq.fill(0);
    for (const s of seeds) { queue.push(s); inq[s] = 1; }
    let head = 0;
    while (head < queue.length) {
      const li = queue[head++];
      inq[li] = 0;
      const L = lines[li];
      lineCells(g, L);
      if (!analyse(scratch, L.len, L.auto, force)) return false;
      for (let i = 0; i < L.len; i++) {
        if (!force[i]) continue;
        const pos = L.off + i * L.step;
        if (g[pos] === 0) {
          g[pos] = force[i];
          const cross = L.cross === 0 ? H + (pos % W) : (pos / W) | 0;
          if (!inq[cross]) { queue.push(cross); inq[cross] = 1; }
        }
      }
    }
    return true;
  }

  // All placements of line L consistent with the grid, in a fixed order
  // (materialized first: the search's own line analyses reuse the shared
  // reachability tables, so enumerating lazily would corrupt them).
  function placementsOf(g, L, limit) {
    lineCells(g, L);
    const n = L.len, A = L.auto;
    if (!analyse(scratch, n, A, force)) return [];
    const cells = Int8Array.from(scratch.subarray(0, n));
    const out = new Int8Array(n);
    const all = [];
    const Wd = A.S;
    function gen(i, s) {
      if (all.length >= limit) return;
      if (i === n) {
        if (A.accept[s]) all.push(Int8Array.from(out));
        return;
      }
      if (!fwdB[i * Wd + s] || !bwdB[i * Wd + s]) return;
      const c = cells[i];
      if (c !== 1 && A.t0[s] >= 0) { out[i] = 2; gen(i + 1, A.t0[s]); }
      if (all.length >= limit) return;
      if (c !== 2 && A.t1[s] >= 0) { out[i] = 1; gen(i + 1, A.t1[s]); }
    }
    gen(0, 0);
    return all;
  }

  function search(g, seeds) {
    if (!propagate(g, seeds)) return null;
    // Branch inside the line with the fewest unknowns left; count only
    // that line's placements exactly.
    let bestLine = -1, bestUnknowns = Infinity, bestKey = Infinity;
    for (let li = 0; li < lines.length; li++) {
      const L = lines[li];
      let unknowns = 0;
      for (let i = 0; i < L.len; i++) if (g[L.off + i * L.step] === 0) unknowns++;
      if (!unknowns) continue;
      const key = (Math.imul(li + 1, 2654435761) ^ seed) >>> 0;
      if (unknowns < bestUnknowns || (unknowns === bestUnknowns && key < bestKey)) {
        bestUnknowns = unknowns; bestLine = li; bestKey = key;
      }
    }
    if (bestLine < 0) return g; // fully determined and consistent
    if (nodeBudget-- <= 0) return null;
    const L = lines[bestLine];
    lineCells(g, L);
    const bestCount = countLine(scratch, L.len, L.auto, 100000, null, null);
    if (bestCount <= 200) {
      // Branch over the line's placements.
      for (const cells of placementsOf(g, L, 200)) {
        if (nodeBudget-- <= 0) return null;
        const next = Int8Array.from(g);
        const seeds2 = [];
        for (let i = 0; i < L.len; i++) {
          const pos = L.off + i * L.step;
          if (next[pos] === 0 && cells[i] !== 0) {
            next[pos] = cells[i];
            seeds2.push(L.cross === 0 ? H + (pos % W) : (pos / W) | 0);
          }
        }
        const solved = search(next, seeds2.length ? seeds2 : [bestLine]);
        if (solved) return solved;
        if (nodeBudget <= 0) return null;
      }
      return null;
    }
    // Branch over the most balanced cell of that line.
    lineCells(g, L);
    countLine(scratch, L.len, L.auto, 1000000000, cnt0, cnt1);
    let bestI = -1, bestMax = Infinity, firstVal = 1;
    for (let i = 0; i < L.len; i++) {
      if (scratch[i] !== 0) continue;
      const mx = Math.max(cnt0[i], cnt1[i]) + (((Math.imul(i + 1, 40503) ^ seed) >>> 0) % 1024) / 1024;
      if (mx < bestMax) { bestMax = mx; bestI = i; firstVal = cnt1[i] >= cnt0[i] ? 1 : 2; }
    }
    if (bestI < 0) return null;
    const pos = L.off + bestI * L.step;
    const crossSeed = L.cross === 0 ? H + (pos % W) : (pos / W) | 0;
    for (const v of [firstVal, firstVal === 1 ? 2 : 1]) {
      const next = Int8Array.from(g);
      next[pos] = v;
      const solved = search(next, [bestLine, crossSeed]);
      if (solved) return solved;
      if (nodeBudget <= 0) return null;
    }
    return null;
  }

  const all = lines.map((_, i) => i);
  const solved = search(new Int8Array(W * H), all);
  if (solved) return solved;
  const g = new Int8Array(W * H);
  propagate(g, all);
  return g;
}

function verify(g, W, H, rowClues, colClues) {
  const prof = (cells, n) => {
    const out = [];
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (cells[i] === 1) run++;
      else if (run) { out.push(run); run = 0; }
    }
    if (run) out.push(run);
    return out;
  };
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const row = new Int8Array(W), col = new Int8Array(H);
  for (let r = 0; r < H; r++) {
    for (let c = 0; c < W; c++) row[c] = g[r * W + c];
    if (!eq(prof(row, W), rowClues[r])) return false;
  }
  for (let c = 0; c < W; c++) {
    for (let r = 0; r < H; r++) col[r] = g[r * W + c];
    if (!eq(prof(col, H), colClues[c])) return false;
  }
  return true;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const jobs = [];
for (const id of readdirSync(I).sort()) {
  const raw = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
  const [W, H] = raw[0].split(' ').map(Number);
  const clue = (s) => {
    const t = (s ?? '').trim();
    if (!t) return [];
    const nums = t.split(/\s+/).map(Number);
    return nums.length === 1 && nums[0] === 0 ? [] : nums;
  };
  const rowClues = [], colClues = [];
  for (let r = 0; r < H; r++) rowClues.push(clue(raw[1 + r]));
  for (let c = 0; c < W; c++) colClues.push(clue(raw[1 + H + c]));
  jobs.push({ id, W, H, rowClues, colClues });
}
// Smallest first: the shared work budget goes where solutions are cheapest.
jobs.sort((a, b) => a.W * a.H - b.W * b.H);
for (const job of jobs) {
  const { W, H } = job;
  const area = W * H;
  const budget = area <= 900 ? 20000 : area <= 1700 ? 2500 : area <= 2600 ? 3000 : 600;
  const g = solvePuzzle(W, H, job.rowClues, job.colClues, budget, (area * 31) >>> 0);
  const out = [];
  for (let r = 0; r < H; r++) {
    let line = '';
    for (let c = 0; c < W; c++) line += g[r * W + c] === 1 ? '#' : '.';
    out.push(line);
  }
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'solution.txt'), out.join('\n') + '\n');
}
