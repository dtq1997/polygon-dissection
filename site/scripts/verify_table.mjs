// Run with Node.js 22.7+ (ES module syntax detection for coverage.js).
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { AtlasEngine } from '../js/coverage.js';

const read = path => readFileSync(new URL(path, import.meta.url), 'utf8');
const data = name => JSON.parse(read(`../data/${name}.json`));
const engine = new AtlasEngine({
  meta: data('meta'), contributors: data('contributors'), constructions: data('constructions'),
  families: data('families'), existence: data('existence'), impossibility: data('impossibility'),
  openProblems: data('open_problems'), tableAnnotations: data('table_annotations'),
});
const chart = read('../../table/table.zh-CN.svg');
const marks = {
  elementary: 'standard', explicit: 'special', lv2: 'proof', lv3: 'proof', lv1: 'plus',
  impossible: 'no', impossible_provisional: 'minus', unknown: 'unknown',
};
const seen = new Set();
const counts = {};
for (const [, mark, row, col] of chart.matchAll(/<use xlink:href="#case-([^"]+)" data-n="(\d+)" data-k="(\d+)"/g)) {
  const n = Number(row), k = Number(col), key = `${n},${k}`;
  assert(n >= 1 && n <= 30 && k >= 1 && k <= 30 && !seen.has(key), `Invalid or repeated cell ${key}`);
  seen.add(key);
  if (n < 3) {
    assert.equal(mark, 'convention', key);
    continue;
  }
  const { status } = engine.classifyCell(n, k);
  assert.equal(mark, marks[status], `${key}: SVG ${mark}, site ${status}`);
  counts[status] = (counts[status] || 0) + 1;
}
assert.equal(seen.size, 900, 'Missing chart cells');
console.log('PASS: 840 mathematical cells and 60 conventions.', counts);

// The proposed obstruction to connected interiors cannot displace Patrakeev's example.
const triangleFive = engine.classifyCell(3, 5);
const interiors = triangleFive.info.impossibility.find(r => r.id === 'imp-pullagurla-triangle-interior');
assert.equal(interiors?.scope, 'restricted');
assert.equal(interiors.covers_full_statement, false);
assert.equal(triangleFive.status, 'explicit');
assert.equal(engine.classifyCell(3, 5, { verifiedOnly: true }).status, 'explicit');

// A restriction on convex or grid-aligned parts does not rule out arbitrary
// parts. The large-square-multiple result supplies no threshold for the table.
for (const [n, k, ids] of [
  [3, 5, ['convex']], [3, 7, ['convex', 'grid']], [3, 10, ['convex']],
  [3, 11, ['convex', 'grid']], [3, 14, ['convex', 'grid']], [3, 15, []],
  [3, 21, ['grid']], [3, 22, ['convex']], [3, 28, []], [3, 42, ['grid']],
  [4, 7, ['rectangle']], [4, 10, []], [5, 7, []],
]) {
  const { info } = engine.classifyCell(n, k);
  const restricted = info.impossibility.filter(r => r.id.startsWith('imp-n230-'));
  assert(restricted.every(r => r.scope === 'restricted'), [n, k]);
  assert.deepEqual(restricted.map(r => r.id).sort(), ids.map(id => 'imp-n230-' + id), [n, k]);
  assert(!info.existence.some(r => r.id === 'ex-n230-triangle-squares'), [n, k]);
}
for (const rec of engine.tableAnnotations.lv0_table_records) {
  for (const [n, k] of rec.pairs) {
    assert(engine.classifyCell(n, k).info.lv0Notes.includes(rec), rec.id);
    assert.equal(engine.classifyCell(n, k, {verifiedOnly: true}).info.lv0Notes.length, 0, rec.id);
  }
}

// For both drafts compare against the same data with only that draft removed.
// Expanding the matrix must add the draft to every applicable cell without
// replacing existing attributions or changing the verified-only view.
function checkDraft(draft, appliesTo) {
  assert.equal(engine.theoremMap.get(draft)?.tier, 'Lv.1');
  const withoutDraft = new AtlasEngine({
    meta: engine.meta, contributors: engine.contributors, constructions: engine.constructions,
    families: engine.families, existence: engine.existence.filter(e => e.id !== draft),
    impossibility: engine.impossibility, openProblems: engine.openProblems, tableAnnotations: engine.tableAnnotations,
  });
  for (let n = 3; n <= 200; n++) {
    const appliesAt = appliesTo(n);
    for (let k = 1; k <= 200; k++) {
      const applies = appliesAt(k);
      const key = n + ',' + k;
      const before = withoutDraft.classifyCell(n, k);
      const after = engine.classifyCell(n, k);
      assert.equal(engine.evalTheoremOverlay(n, k, [draft]).hit, applies, key);
      assert.equal(after.info.existence.filter(e => e.id === draft).length, Number(applies), key);
      assert.deepEqual(after.info.existence.filter(e => e.id !== draft), before.info.existence, key);
      for (const field of ['constructions', 'families', 'impossibility', 'lv0Notes']) {
        assert.deepEqual(after.info[field], before.info[field], key);
      }
      if (after.status !== before.status) {
        assert(applies && ['unknown', 'lv0'].includes(before.status) && after.status === 'lv1', key);
      }
      assert.deepEqual(engine.classifyCell(n, k, {verifiedOnly: true}),
        withoutDraft.classifyCell(n, k, {verifiedOnly: true}), key);
    }
  }
}

checkDraft('ex-uniform-gcd', n => {
  const divisors = Array.from({length: n - 1}, (_, i) => i + 2).filter(d => n % d === 0);
  return k => divisors.some(d => k % d === 0);
});
const even = 'ex-even-parts';
checkDraft(even, () => k => k % 2 === 0);
const hasEvenDraft = (n, k) => engine.evalTheoremOverlay(n, k, [even]).hit;
for (const [n, k] of [[1, 2], [2, 6], [3, 0], [3, 7], [3, 2.5], [3.5, 6], [7n, 2n ** 70n + 1n]]) {
  assert(!hasEvenDraft(n, k));
}
assert(hasEvenDraft(7n, 2n ** 70n));
for (const [n, k] of [[3, 14], [7, 6]]) {
  assert.equal(engine.classifyCell(n, k).status, 'lv1');
  assert.equal(engine.classifyCell(n, k, { verifiedOnly: true }).status, 'unknown');
}
for (const [n, k, id] of [[5, 6, 'ex-pentagon-six'], [10, 8, 'ex-uniform-gcd']]) {
  assert(engine.evalTheoremOverlay(n, k, [even, id], 'intersection').hit);
}
console.log('PASS: draft scope, existing records and verified-only results through 200 × 200.');

// Test the corrected result separately: unrelated theorems may also apply.
const inInterval = (n, k) => engine.evalTheoremOverlay(n, k, ['ex-libra-piecewise-interval']).hit;
assert(!inInterval(32767, 33 * 32767));
for (const [n, lower] of [
  [32768, 33 * 32768], [42499, 33 * 42499], [42500, 85000],
  [98303, 98303 + 42500], [98304, 98304 + 42500], [1359999, 1359999 + 42500],
  [1360000, 1360000 + 32768], [2 ** 28 - 1, 2 ** 28 - 1 + 32768], [2 ** 28, 2 ** 28 + 32768],
]) {
  assert(!inInterval(n, lower - 1) && inInterval(n, lower), n);
  const N = BigInt(n);
  const upper = n < 98304 ? N + N * N / 700n :
    2n * N + N ** 3n / (n < 2 ** 28 ? 32n : 3n);
  assert(inInterval(N, upper) && !inInterval(N, upper + 1n), n);
}
const checked = (n, k) => engine.classifyCell(n, k, { verifiedOnly: true });
assert.equal(checked(9, 24).status, 'lv2');
for (const n of [10, 12]) assert.equal(checked(n, 14).status, 'explicit');
for (const n of [19, 23, 29]) {
  assert.equal(engine.classifyCell(n, 5).status, 'impossible_provisional');
  assert.equal(checked(n, 5).status, 'unknown');
}
for (const id of ['imp-odd-six', 'imp-odd-six-pairing']) {
  assert(engine.classifyCell(5, 6).info.impossibility.some(i => i.id === id));
  assert.equal(checked(5, 6).info.impossibility.some(i => i.id === id), id === 'imp-odd-six');
}
for (let n = 3; n <= 30; n++) for (let k = 1; k <= 30; k++) {
  const direct = n % k === 0 || (n % 2 === 0 && 2 * k % n === 0);
  assert.equal(engine.evalTheoremOverlay(n, k, ['ex-libra-direct']).hit, direct);
  if (direct) assert(engine.classifyCell(n, k, { topology: 'orientation_preserving', verifiedOnly: true }).matchesFilter);
}
console.log('PASS: interval endpoints, formalized placements and draft exclusions.');

// The homepage uses the unfiltered table. Proof drafts do not belong
// in the group without a general argument, and a verified result supersedes an old open note.
const frontier = engine.frontierGroups();
const listed = Object.values(frontier).flat().map(({ n, k }) => n + ',' + k);
assert.equal(listed.length, new Set(listed).size, 'Duplicate frontier pair');
for (const [status, pairs] of Object.entries(frontier)) {
  for (const { n, k } of pairs) {
    assert.equal(engine.classifyCell(n, k).status, status);
    assert.equal(checked(n, k).status, 'unknown', 'Settled pair in the open list');
  }
}
for (const oc of engine.openProblems.landmark_open_cases) {
  const id = oc.n + ',' + oc.k;
  assert(listed.includes(id), 'Retire or revise stale open note: ' + id);
  assert.equal(engine.inspectCell(oc.n, oc.k).openCase, oc);
  for (const lang of ['en','zh']) {
    for (const field of ['status','progress','missing']) assert(oc[field+'_'+lang]?.trim(), id);
    assert(oc.sources.some(s => s.url && s['label_'+lang]), 'Missing source: ' + id);
  }
}

// Simulate retained notes for a solved, a draft and an undecided pair.
// This also checks that the inspector cannot resurrect a retired note.
const examples = [[5,4], [7,5], [5,6], [11,5], [3,7]];
const fixtureRecord = (id, pair, level) => ({
  id, level, scope: 'unconditional', contributors: [],
  predicate: { type: 'explicit_pairs', pairs: [pair] },
});
const sample = new AtlasEngine({
  meta: engine.meta, contributors: [], constructions: [], families: [],
  existence: [fixtureRecord('proved', [5,4], 'Lv.2'), fixtureRecord('positive', [5,6], 'Lv.1')],
  impossibility: [fixtureRecord('excluded', [7,5], 'Lv.2'), fixtureRecord('negative', [11,5], 'Lv.1')],
  tableAnnotations: {lv0_table_records: []}, openProblems: {
    general_problems: [{related_cells: examples}],
    landmark_open_cases: examples.map(([n,k]) => ({n,k})),
  },
});
assert.deepEqual(sample.frontierGroups(), {
  unknown: [{n:3,k:7}], lv1: [{n:5,k:6}], impossible_provisional: [{n:11,k:5}], lv0: [],
});
for (const [n,k] of [[5,4], [7,5]]) {
  assert.equal(sample.inspectCell(n,k).openCase, null);
  assert.equal(sample.classifyCell(n,k,{topology:'open_noted'}).matchesFilter, false);
}
console.log('PASS: open cases, pending drafts, bilingual sources and retired notes.');
