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
