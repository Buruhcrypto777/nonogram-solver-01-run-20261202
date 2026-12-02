// Nonogram solver: exact DP line solving to a fixed point, then deterministic
// backtracking search (filled first) over the most constrained line.
import {mkdirSync, readdirSync, readFileSync, writeFileSync} from 'node:fs';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell values: 0 = unknown, 1 = filled, 2 = empty.
let pre, suf, prefF, prefE, lineKnown, lineOut, canF, canE, preC, sufC, repairDp;
let NODES = 0, ABORTED = false;
const NODE_BUDGET = 500;
const CAP = 1000000;
// Deterministic PRNG (mulberry32), one fixed stream for the whole run.
let _s = 0x12345678;
function rnd() {
  _s |= 0; _s = (_s + 0x6D2B79F5) | 0;
  let t = Math.imul(_s ^ (_s >>> 15), 1 | _s);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}

// A random valid placement for one line: distribute the slack at random
// among the k+1 gaps. Fills out (0/1, length n).
function randomPlacement(blocks, n, out) {
  const k = blocks.length;
  let slack = n;
  for (const b of blocks) slack -= b;
  slack -= (k - 1);
  const gaps = new Array(k + 1).fill(0);
  let rem = slack;
  for (let g = 0; g < k; g++) {
    const take = Math.floor(rnd() * (rem + 1));
    gaps[g] = take; rem -= take;
  }
  gaps[k] = rem;
  out.fill(0, 0, n);
  let pos = gaps[0];
  for (let i = 0; i < k; i++) {
    for (let t = 0; t < blocks[i]; t++) out[pos + t] = 1;
    pos += blocks[i];
    if (i < k - 1) pos += 1 + gaps[i + 1];
  }
}

// Min-flip repair for one line: the valid pattern closest to cur (0/1).
// Fills pattern (0/1, length n). Returns the min number of flips.
function colRepair(blocks, cur, n, pattern) {
  const k = blocks.length, N1 = n + 1;
  const INF = 1e9;
  prefF[0] = 0;
  for (let j = 0; j < n; j++) prefF[j + 1] = prefF[j] + cur[j];
  for (let j = 0; j <= n; j++) repairDp[j] = prefF[j];
  for (let i = 1; i <= k; i++) {
    const b = blocks[i - 1], row = i * N1, prow = (i - 1) * N1;
    repairDp[row] = INF;
    for (let j = 1; j <= n; j++) {
      let best = repairDp[row + j - 1] + cur[j - 1];
      if (j >= b) {
        const fill = b - (prefF[j] - prefF[j - b]);
        let cand;
        if (i === 1) cand = repairDp[j - b] + fill;
        else if (j - b - 1 >= 0) cand = repairDp[prow + j - b - 1] + cur[j - b - 1] + fill;
        else cand = INF;
        if (cand < best) best = cand;
      }
      repairDp[row + j] = best;
    }
  }
  const cost = repairDp[k * N1 + n];
  pattern.fill(0, 0, n);
  let i = k, j = n;
  while (i > 0 && j > 0) {
    const b = blocks[i - 1], row = i * N1;
    const skip = repairDp[row + j - 1] + cur[j - 1];
    if (repairDp[row + j] === skip) { j--; continue; }
    for (let t = j - b; t < j; t++) pattern[t] = 1;
    if (i === 1) { j = j - b; i = 0; }
    else { j = j - b - 1; i--; }
  }
  return cost;
}


const clue = (s) => {
  s = s.trim();
  return s === '' || s === '0' ? [] : s.split(/\s+/).map(Number);
};

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const rows = [], cols = [];
  for (let r = 0; r < H; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < W; c++) cols.push(clue(lines[1 + H + c]));
  return {W, H, rows, cols};
}

// Exact line solver. blocks: clue lengths; known: length n, values 0/1/2;
// out: deductions (0 unknown, 1 filled, 2 empty).
// Returns false on contradiction, 1 if a cell was deduced, 0 if nothing new.
// pre[i][j]: blocks 0..i-1 fit in the first j cells, consistent with known.
// suf[i][j]: blocks i..k-1 fit in cells j..n-1, consistent with known.
function lineSolve(blocks, known, n, out) {
  const k = blocks.length, N1 = n + 1;
  prefF[0] = 0; prefE[0] = 0;
  for (let j = 0; j < n; j++) {
    prefF[j + 1] = prefF[j] + (known[j] === 1 ? 1 : 0);
    prefE[j + 1] = prefE[j] + (known[j] === 2 ? 1 : 0);
  }
  for (let j = 0; j <= n; j++) pre[j] = prefF[j] === 0 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = blocks[i - 1], row = i * N1, prow = (i - 1) * N1;
    pre[row] = 0;
    for (let j = 1; j <= n; j++) {
      let v = 0;
      if (known[j - 1] !== 1 && pre[row + j - 1]) v = 1;
      else if (j >= b && prefE[j] - prefE[j - b] === 0) {
        if (i === 1) { if (pre[j - b]) v = 1; }
        else if (j - b - 1 >= 0 && known[j - b - 1] !== 1 && pre[prow + j - b - 1]) v = 1;
      }
      pre[row + j] = v;
    }
  }
  if (!pre[k * N1 + n]) return false;
  for (let j = 0; j <= n; j++) suf[k * N1 + j] = prefF[n] - prefF[j] === 0 ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const b = blocks[i], row = i * N1, nrow = (i + 1) * N1;
    suf[row + n] = 0;
    for (let j = n - 1; j >= 0; j--) {
      let v = 0;
      if (known[j] !== 1 && suf[row + j + 1]) v = 1;
      else if (j + b <= n && prefE[j + b] - prefE[j] === 0) {
        if (i === k - 1) { if (suf[k * N1 + j + b]) v = 1; }
        else if (j + b < n && known[j + b] !== 1 && suf[nrow + j + b + 1]) v = 1;
      }
      suf[row + j] = v;
    }
  }
  canF.fill(0, 0, n);
  for (let i = 0; i < k; i++) {
    const b = blocks[i];
    for (let s = 0; s + b <= n; s++) {
      let before;
      if (i === 0) before = prefF[s] === 0;
      else before = s - 1 >= 0 && known[s - 1] !== 1 && pre[i * N1 + s - 1] === 1;
      if (!before) continue;
      if (prefE[s + b] - prefE[s] !== 0) continue;
      const e = s + b;
      let after;
      if (i === k - 1) after = prefF[n] - prefF[e] === 0;
      else after = e < n && known[e] !== 1 && suf[(i + 1) * N1 + e + 1] === 1;
      if (!after) continue;
      for (let j = s; j < e; j++) canF[j] = 1;
    }
  }
  let changed = 0;
  for (let j = 0; j < n; j++) {
    out[j] = 0;
    if (known[j] !== 0) continue;
    let ce = 0;
    for (let i = 0; i <= k; i++) {
      if (pre[i * N1 + j] && suf[i * N1 + j + 1]) { ce = 1; break; }
    }
    const f = canF[j], e = ce;
    if (!f && !e) return false;
    if (f && !e) { out[j] = 1; changed = 1; }
    else if (e && !f) { out[j] = 2; changed = 1; }
  }
  return changed;
}

// Placement-count DP for one line. Returns the total number of consistent
// placements (capped at CAP); fillOut[j] gets the number of placements in
// which cell j is filled (capped). Used to pick a branch cell that splits
// the placement space most evenly.
function lineCounts(blocks, known, n, fillOut) {
  const k = blocks.length, N1 = n + 1;
  prefF[0] = 0; prefE[0] = 0;
  for (let j = 0; j < n; j++) {
    prefF[j + 1] = prefF[j] + (known[j] === 1 ? 1 : 0);
    prefE[j + 1] = prefE[j] + (known[j] === 2 ? 1 : 0);
  }
  for (let j = 0; j <= n; j++) preC[j] = prefF[j] === 0 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = blocks[i - 1], row = i * N1, prow = (i - 1) * N1;
    preC[row] = 0;
    for (let j = 1; j <= n; j++) {
      let v = known[j - 1] === 1 ? 0 : preC[row + j - 1];
      if (j >= b && prefE[j] - prefE[j - b] === 0) {
        if (i === 1) v += preC[j - b];
        else if (j - b - 1 >= 0 && known[j - b - 1] !== 1) v += preC[prow + j - b - 1];
      }
      preC[row + j] = v > CAP ? CAP : v;
    }
  }
  const total = preC[k * N1 + n];
  if (total === 0) return 0;
  for (let j = 0; j <= n; j++) sufC[k * N1 + j] = prefF[n] - prefF[j] === 0 ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const b = blocks[i], row = i * N1, nrow = (i + 1) * N1;
    sufC[row + n] = 0;
    for (let j = n - 1; j >= 0; j--) {
      let v = known[j] === 1 ? 0 : sufC[row + j + 1];
      if (j + b <= n && prefE[j + b] - prefE[j] === 0) {
        if (i === k - 1) v += sufC[k * N1 + j + b];
        else if (j + b < n && known[j + b] !== 1) v += sufC[nrow + j + b + 1];
      }
      sufC[row + j] = v > CAP ? CAP : v;
    }
  }
  fillOut.fill(0, 0, n);
  for (let i = 0; i < k; i++) {
    const b = blocks[i];
    for (let s = 0; s + b <= n; s++) {
      let before;
      if (i === 0) before = prefF[s] === 0 ? 1 : 0;
      else before = s - 1 >= 0 && known[s - 1] !== 1 ? preC[i * N1 + s - 1] : 0;
      if (!before) continue;
      if (prefE[s + b] - prefE[s] !== 0) continue;
      const e = s + b;
      let after;
      if (i === k - 1) after = prefF[n] - prefF[e] === 0 ? 1 : 0;
      else after = e < n && known[e] !== 1 ? sufC[(i + 1) * N1 + e + 1] : 0;
      if (!after) continue;
      const prod = Math.min(before * after, CAP);
      for (let j = s; j < e; j++) fillOut[j] = Math.min(fillOut[j] + prod, CAP);
    }
  }
  return total;
}

// Best placement for one line given desired values (0/1): the valid
// placement maximising agreement with des. Fills out (0/1, length n).
// Returns the agreement count.
function rowBest(blocks, des, n, out) {
  const k = blocks.length, N1 = n + 1;
  prefF[0] = 0;
  for (let j = 0; j < n; j++) prefF[j + 1] = prefF[j] + des[j];
  for (let j = 0; j <= n; j++) repairDp[j] = j - prefF[j];
  for (let i = 1; i <= k; i++) {
    const b = blocks[i - 1], row = i * N1, prow = (i - 1) * N1;
    repairDp[row] = -1e9;
    for (let j = 1; j <= n; j++) {
      let best = repairDp[row + j - 1] + (des[j - 1] === 0 ? 1 : 0);
      if (j >= b) {
        const fill = prefF[j] - prefF[j - b];
        let cand;
        if (i === 1) cand = repairDp[j - b] + fill;
        else if (j - b - 1 >= 0) cand = repairDp[prow + j - b - 1] + (des[j - b - 1] === 0 ? 1 : 0) + fill;
        else cand = -1e9;
        if (cand > best) best = cand;
      }
      repairDp[row + j] = best;
    }
  }
  const score = repairDp[k * N1 + n];
  out.fill(0, 0, n);
  let i = k, j = n;
  while (i > 0 && j > 0) {
    const b = blocks[i - 1], row = i * N1;
    const skip = repairDp[row + j - 1] + (des[j - 1] === 0 ? 1 : 0);
    if (repairDp[row + j] === skip) { j--; continue; }
    for (let t = j - b; t < j; t++) out[t] = 1;
    if (i === 1) { j = j - b; i = 0; }
    else { j = j - b - 1; i--; }
  }
  return score;
}

// Local search (coordinate descent) for puzzles the exact search cannot
// crack: rows always hold valid placements; each sweep repairs every column
// (min flips) and re-places every row to match the repairs. Deterministic:
// fixed PRNG stream, fixed iteration budgets, never the clock.
function localSearch(p, maxN, maxK) {
  const {W, H, rows, cols} = p;
  const SZ = (maxK + 1) * (maxN + 1);
  repairDp = new Int32Array(SZ);
  const g = new Int8Array(W * H);
  const des = new Int8Array(W * H);
  const colCur = new Uint8Array(maxN);
  const colPat = new Uint8Array(maxN);
  const rowDes = new Uint8Array(maxN);
  const rowPat = new Uint8Array(maxN);
  const best = new Int8Array(W * H);
  let bestCost = Infinity;
  const SWEEPS = 80, RESTARTS = 2, STALL = 40;
  for (let rs = 0; rs < RESTARTS; rs++) {
    for (let r = 0; r < H; r++) {
      randomPlacement(rows[r], W, rowPat);
      for (let c = 0; c < W; c++) g[r * W + c] = rowPat[c];
    }
    let stall = 0;
    for (let sw = 0; sw < SWEEPS; sw++) {
      let C = 0;
      for (let c = 0; c < W; c++) {
        for (let r = 0; r < H; r++) colCur[r] = g[r * W + c];
        C += colRepair(cols[c], colCur, H, colPat);
        for (let r = 0; r < H; r++) des[r * W + c] = colPat[r];
      }
      if (C === 0) return g;
      if (C < bestCost) { bestCost = C; best.set(g); stall = 0; }
      else stall++;
      if (stall > STALL) {
        for (let t = 0; t < 3; t++) {
          const r = Math.floor(rnd() * H);
          randomPlacement(rows[r], W, rowPat);
          for (let c = 0; c < W; c++) g[r * W + c] = rowPat[c];
        }
        stall = 0;
        continue;
      }
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) rowDes[c] = des[r * W + c];
        rowBest(rows[r], rowDes, W, rowPat);
        for (let c = 0; c < W; c++) g[r * W + c] = rowPat[c];
      }
    }
    if (bestCost === 0) break;
  }
  return bestCost === Infinity ? g : best;
}

// Block-mismatch cost for one line (0 = valid). Cheap proxy for the
// min-flip distance: compares the line's actual block lengths to the clue.
function colBad(blocks, cur, n) {
  const k = blocks.length;
  let ai = 0, run = 0, cost = 0;
  for (let j = 0; j <= n; j++) {
    const v = j < n ? cur[j] : 0;
    if (v === 1) run++;
    else if (run > 0) {
      if (ai >= k) cost += 100 + run;
      else cost += Math.abs(run - blocks[ai]);
      ai++; run = 0;
    }
  }
  for (; ai < k; ai++) cost += 100 + blocks[ai];
  return cost;
}

// Simulated annealing over row placements (rows always stay valid).
// Cost = sum of column block-mismatch. Deterministic: fixed PRNG stream,
// fixed move budget, geometric cooling, never the clock.
function anneal(p, maxN) {
  const {W, H, rows, cols} = p;
  const g = new Int8Array(W * H);
  const rowPat = new Uint8Array(maxN);
  const cand = new Uint8Array(maxN);
  const oldRow = new Uint8Array(maxN);
  const colCur = new Uint8Array(maxN);
  const changed = new Int32Array(maxN);
  const afterCost = new Int32Array(maxN);
  const colCost = new Int32Array(W);
  const colBadAt = (c) => {
    for (let r = 0; r < H; r++) colCur[r] = g[r * W + c];
    return colBad(cols[c], colCur, H);
  };
  for (let r = 0; r < H; r++) {
    randomPlacement(rows[r], W, rowPat);
    for (let c = 0; c < W; c++) g[r * W + c] = rowPat[c];
  }
  let C = 0;
  for (let c = 0; c < W; c++) { colCost[c] = colBadAt(c); C += colCost[c]; }
  if (C === 0) return g;
  const MOVES = 200000;
  const T0 = 30, T1 = 0.5;
  for (let m = 0; m < MOVES; m++) {
    if (C === 0) return g;
    const T = T0 * Math.pow(T1 / T0, m / MOVES);
    const r = Math.floor(rnd() * H);
    randomPlacement(rows[r], W, cand);
    let nc = 0;
    for (let c = 0; c < W; c++) {
      oldRow[c] = g[r * W + c];
      if (cand[c] !== oldRow[c]) changed[nc++] = c;
    }
    if (nc === 0) continue;
    let before = 0;
    for (let i = 0; i < nc; i++) before += colCost[changed[i]];
    for (let i = 0; i < nc; i++) g[r * W + changed[i]] = cand[changed[i]];
    let after = 0;
    for (let i = 0; i < nc; i++) { afterCost[i] = colBadAt(changed[i]); after += afterCost[i]; }
    const dC = after - before;
    if (dC <= 0 || rnd() < Math.exp(-dC / T)) {
      for (let i = 0; i < nc; i++) colCost[changed[i]] = afterCost[i];
      C += dC;
    } else {
      for (let i = 0; i < nc; i++) g[r * W + changed[i]] = oldRow[changed[i]];
    }
  }
  return C === 0 ? g : null;
}

// Simulated annealing over single-cell flips (WalkSAT / min-conflicts style).
// Cost = sum of row + column block-mismatch. Starts from a given grid
// (e.g. the coordinate-descent best). Deterministic: fixed PRNG, fixed
// move budget, geometric cooling, never the clock.
function annealCells(p, maxN, startGrid) {
  const {W, H, rows, cols} = p;
  const g = startGrid ? startGrid.slice() : new Int8Array(W * H);
  const rowCost = new Int32Array(H);
  const colCost = new Int32Array(W);
  const lineBuf = new Uint8Array(maxN);
  const rowBadAt = (r) => {
    for (let c = 0; c < W; c++) lineBuf[c] = g[r * W + c];
    return colBad(rows[r], lineBuf, W);
  };
  const colBadAt = (c) => {
    for (let r = 0; r < H; r++) lineBuf[r] = g[r * W + c];
    return colBad(cols[c], lineBuf, H);
  };
  if (!startGrid) {
    const rowPat = new Uint8Array(maxN);
    for (let r = 0; r < H; r++) {
      randomPlacement(rows[r], W, rowPat);
      for (let c = 0; c < W; c++) g[r * W + c] = rowPat[c];
    }
  }
  let C = 0;
  for (let r = 0; r < H; r++) { rowCost[r] = rowBadAt(r); C += rowCost[r]; }
  for (let c = 0; c < W; c++) { colCost[c] = colBadAt(c); C += colCost[c]; }
  if (C === 0) return g;
  const MOVES = 800000;
  const T0 = 20, T1 = 0.2;
  for (let m = 0; m < MOVES; m++) {
    if (C === 0) return g;
    const T = T0 * Math.pow(T1 / T0, m / MOVES);
    const r = Math.floor(rnd() * H);
    const c = Math.floor(rnd() * W);
    const idx = r * W + c;
    const oldVal = g[idx];
    const oldR = rowCost[r], oldC = colCost[c];
    g[idx] = oldVal ^ 1;
    const newR = rowBadAt(r), newC = colBadAt(c);
    const dC = (newR - oldR) + (newC - oldC);
    if (dC <= 0 || rnd() < Math.exp(-dC / T)) {
      rowCost[r] = newR; colCost[c] = newC; C += dC;
    } else {
      g[idx] = oldVal;
    }
  }
  return C === 0 ? g : null;
}

// Check a complete grid (0/1) against every row and column clue.
function verifyGrid(grid, p) {
  const {W, H, rows, cols} = p;
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const blocksOf = (get, n) => {
    const b = []; let run = 0;
    for (let j = 0; j < n; j++) {
      if (get(j) === 1) run++;
      else if (run) { b.push(run); run = 0; }
    }
    if (run) b.push(run);
    return b;
  };
  for (let r = 0; r < H; r++) if (!eq(blocksOf((j) => grid[r * W + j], W), rows[r])) return false;
  for (let c = 0; c < W; c++) if (!eq(blocksOf((j) => grid[j * W + c], H), cols[c])) return false;
  return true;
}

// Returns 1 solved, 0 stuck with unknowns, -1 contradiction.
function propagate(grid, W, H, rows, cols) {
  const total = H + W;
  const inQ = new Uint8Array(total);
  const queue = [];
  for (let i = 0; i < total; i++) { queue.push(i); inQ[i] = 1; }
  let head = 0;
  while (head < queue.length) {
    const id = queue[head++];
    inQ[id] = 0;
    const isRow = id < H;
    const n = isRow ? W : H;
    const blocks = isRow ? rows[id] : cols[id - H];
    if (isRow) { for (let j = 0; j < W; j++) lineKnown[j] = grid[id * W + j]; }
    else { const c = id - H; for (let j = 0; j < H; j++) lineKnown[j] = grid[j * W + c]; }
    const r = lineSolve(blocks, lineKnown, n, lineOut);
    if (r === false) return -1;
    if (r === 1) {
      for (let j = 0; j < n; j++) {
        if (lineOut[j] !== 0) {
          const idx = isRow ? id * W + j : j * W + (id - H);
          if (grid[idx] === 0) {
            grid[idx] = lineOut[j];
            const cross = isRow ? H + j : j;
            if (!inQ[cross]) { queue.push(cross); inQ[cross] = 1; }
          }
        }
      }
    }
  }
  for (let i = 0; i < W * H; i++) if (grid[i] === 0) return 0;
  return 1;
}

// Deterministic DFS: branch on the first unknown cell of the line with the
// fewest unknowns, filled first. State is copied per branch; the node budget
// bounds total work (never the clock, so two runs stay byte-identical).
function dfs(grid, W, H, rows, cols) {
  NODES++;
  if (NODES > NODE_BUDGET) { ABORTED = true; return null; }
  const r = propagate(grid, W, H, rows, cols);
  if (r === -1) return null;
  if (r === 1) return grid;
  if (ABORTED) return null;
  let best = -1, bestUnk = Infinity;
  for (let id = 0; id < H + W; id++) {
    const isRow = id < H;
    let unk = 0;
    if (isRow) { for (let j = 0; j < W; j++) if (grid[id * W + j] === 0) unk++; }
    else { const c = id - H; for (let j = 0; j < H; j++) if (grid[j * W + c] === 0) unk++; }
    if (unk > 0 && unk < bestUnk) { bestUnk = unk; best = id; }
  }
  // In the most constrained line, branch on the unknown cell whose
  // filled/empty split of the placement space is most even, trying the
  // majority value first.
  const isRow = best < H;
  const n = isRow ? W : H;
  const blocks = isRow ? rows[best] : cols[best - H];
  if (isRow) { for (let j = 0; j < W; j++) lineKnown[j] = grid[best * W + j]; }
  else { const c = best - H; for (let j = 0; j < H; j++) lineKnown[j] = grid[j * W + c]; }
  const fillCnt = new Float64Array(n);
  const total = lineCounts(blocks, lineKnown, n, fillCnt);
  let cell = -1, bestScore = -1, firstVal = 1;
  for (let j = 0; j < n; j++) {
    if (lineKnown[j] !== 0) continue;
    const f = fillCnt[j], e = total - f;
    const score = Math.min(f, e);
    if (score > bestScore) {
      bestScore = score;
      cell = isRow ? best * W + j : j * W + (best - H);
      firstVal = f >= e ? 1 : 2;
    }
  }
  if (cell < 0) { cell = 0; firstVal = 1; }
  let g2 = grid.slice(); g2[cell] = firstVal;
  let s = dfs(g2, W, H, rows, cols);
  if (s) return s;
  if (ABORTED) return null;
  g2 = grid.slice(); g2[cell] = firstVal === 1 ? 2 : 1;
  return dfs(g2, W, H, rows, cols);
}

function solvePuzzle(p) {
  const {W, H, rows, cols} = p;
  const maxN = Math.max(W, H);
  let maxK = 0;
  for (const cl of [...rows, ...cols]) if (cl.length > maxK) maxK = cl.length;
  const SZ = (maxK + 1) * (maxN + 1);
  pre = new Uint8Array(SZ); suf = new Uint8Array(SZ);
  preC = new Float64Array(SZ); sufC = new Float64Array(SZ);
  prefF = new Int32Array(maxN + 1); prefE = new Int32Array(maxN + 1);
  lineKnown = new Uint8Array(maxN); lineOut = new Uint8Array(maxN);
  canF = new Uint8Array(maxN); canE = new Uint8Array(maxN);
  NODES = 0; ABORTED = false;
  const grid = new Int8Array(W * H);
  const sol = dfs(grid, W, H, rows, cols);
  if (sol) return sol;
  // Exact search could not crack it within budget: fall back to local search,
  // then cell-flip simulated annealing seeded from the local-search best.
  const ls = localSearch(p, maxN, maxK);
  if (verifyGrid(ls, p)) return ls;
  const an = annealCells(p, maxN, ls);
  if (an) return an;
  // Best effort: propagation fixpoint, unknowns as empty (valid format).
  const g = new Int8Array(W * H);
  propagate(g, W, H, rows, cols);
  return g;
}

const ids = readdirSync(IN).filter((d) => /^i\d+$/.test(d)).sort();
for (const id of ids) {
  const p = parsePuzzle(readFileSync(`${IN}/${id}/puzzle.txt`, 'utf8'));
  const sol = solvePuzzle(p);
  mkdirSync(`${OUT}/${id}`, {recursive: true});
  let out = '';
  for (let r = 0; r < p.H; r++) {
    for (let c = 0; c < p.W; c++) out += sol[r * p.W + c] === 1 ? '#' : '.';
    out += '\n';
  }
  writeFileSync(`${OUT}/${id}/solution.txt`, out);
}
