/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import assert from 'node:assert/strict';
import { createRequire } from 'node:module';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

// Reuse the map tests' pinned tools, but exercise the website's engine, not Autoform's client.
const require = createRequire(new URL('../../autoform/package.json', import.meta.url));
const { JSDOM } = require('jsdom');
const { buildSync } = require('esbuild');
const bundle = buildSync({
  entryPoints: [fileURLToPath(new URL('../src/components/GraphMap/engine.js', import.meta.url))],
  bundle: true, write: false, globalName: 'GraphMap',
}).outputFiles[0].text;

// A → B → C, with a direct A → C that Syllabus leaves out. Pairs are stored user first.
function fixture() {
  const summary = (id, parts = 0) => ({ id, title: id, parts, results: parts || 1, status: {}, file: 'test.json' });
  const region = summary('R', 3);
  const children = ['A', 'B', 'C'].map((id) => summary(id));
  const edges = [['B', 'A', 1, 0], ['C', 'B', 1, 0], ['C', 'A', 1, 0]];
  const parts = { R: { part: region, children, edges, links: { uses: [], used_by: [] } } };
  for (const part of children) {
    const rows = (side) => edges.filter((e) => e[side] === part.id).map((e) => [e[1 - side], e[1 - side], 'R', 1]);
    const uses = rows(0), usedBy = rows(1);
    parts[part.id] = {
      part, children: [], results: [{ id: `${part.id}/result`, title: part.title }],
      links: { uses, used_by: usedBy, uses_total: uses.length, used_by_total: usedBy.length },
    };
  }
  return { 'index.json': { regions: [region], results: 3, status: {} }, 'overview.json': { parts } };
}

for (const [width, height] of [[1440, 900], [390, 844]]) {
  test(`an opened part's arrows replace only matching Syllabus routes after zooming out (${width}×${height})`, async (t) => {
    const { window } = new JSDOM('', { url: 'https://example.invalid/explorer', runScripts: 'outside-only' });
    t.after(() => window.close());
    window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, width, height);
    window.ResizeObserver = class { observe() {} disconnect() {} };
    window.matchMedia = () => ({ matches: true });
    const frames = [];
    window.requestAnimationFrame = (run) => frames.push(run);
    async function draw() {
      await new Promise(setImmediate);
      for (const run of frames.splice(0)) run();
    }
    const files = fixture();
    window.eval(bundle);
    const map = window.GraphMap.default(window.document.body, {
      history: window.history, location: window.location, display: { syllabus: true, edges: true },
      loadJSON: async (name) => files[name],
    });
    const path = (key) => window.document.querySelector(`path[data-key="${key}"]`);
    await draw();
    await map.children('R');
    await draw();
    assert.ok(path('proute:A>B'));
    assert.ok(path('proute:B>C'));
    assert.equal(path('proute:A>C'), null);

    // Picking C reveals the shortcut but leaves the unrelated A → B route in the overview.
    const pick = (id) => window.document.querySelector(`[data-part="${id}"]`).dispatchEvent(
      new window.KeyboardEvent('keydown', { key: 'Enter', bubbles: true }),
    );
    pick('C');
    await draw();
    assert.ok(path('link:uses:A'));
    assert.ok(path('link:uses:B'));
    assert.ok(path('proute:A>B'));
    assert.equal(path('proute:B>C'), null);

    // Enter once to pick B, then again to open it. Zoom back until its neighbours are visible.
    pick('B');
    await draw();
    pick('B');
    await draw();
    map.zoomOut();
    map.zoomOut();
    await draw();
    assert.ok(path('link:uses:A'));
    assert.ok(path('link:used-by:C'));
    assert.equal(path('proute:A>B'), null);
    assert.equal(path('proute:B>C'), null);

    map.setDisplay({ edges: false });
    await draw();
    assert.ok(path('proute:A>B'));
    assert.ok(path('proute:B>C'));
    map.destroy();
  });
}
