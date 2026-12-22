/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { test } = require('node:test');
const wikiPlugin = require('./index');

const baseUrl = '/atlas-lean/';
const styles = '<link rel="stylesheet" href="/atlas-lean/assets/css/styles.123.css">';
const runtime = '<script src="/atlas-lean/assets/js/runtime.456.js"></script>';
const main = '<script src="/atlas-lean/assets/js/main.789.js"></script>';

function fixture(t, folders) {
  const siteDir = fs.mkdtempSync(path.join(os.tmpdir(), 'atlas-wiki-test-'));
  t.after(() => fs.rmSync(siteDir, { recursive: true }));
  const dataDir = path.join(siteDir, 'static', 'wiki');
  const outDir = path.join(siteDir, 'build');
  fs.mkdirSync(dataDir, { recursive: true });
  fs.mkdirSync(outDir);
  fs.writeFileSync(path.join(dataDir, 'index.json'), JSON.stringify({ folders }));
  const html = `${styles}<title>Page not found</title>${runtime}${main}`;
  fs.writeFileSync(path.join(outDir, '404.html'), html);
  return { siteDir, outDir };
}

test('public builds emit HTML for indexed topics and pages, not for unknown nodes', async (t) => {
  const { siteDir, outDir } = fixture(t, { '': [], Algebra: [], 'Algebra/a-topic': ['a-result'] });
  const preBodyTags = '<script>document.documentElement.dataset.theme = "dark";</script>';
  await wikiPlugin({ siteDir }, { emitDeepLinks: true }).postBuild({
    outDir,
    baseUrl,
    siteConfig: { favicon: 'img/icon.svg' },
    preBodyTags,
  });
  for (const id of ['Algebra', 'Algebra/a-topic', 'Algebra/a-topic/a-result']) {
    const html = fs.readFileSync(path.join(outDir, 'wiki', `${id}.html`), 'utf8');
    assert.ok(html.includes('<div id="__docusaurus"></div>'));
    assert.ok(html.includes(styles));
    assert.ok(html.includes('<link rel="icon" href="/atlas-lean/img/icon.svg">'));
    assert.ok(html.indexOf(preBodyTags) >= 0 && html.indexOf(preBodyTags) < html.indexOf(runtime));
    assert.ok(html.indexOf(runtime) >= 0 && html.indexOf(main) > html.indexOf(runtime));
    assert.ok(!html.includes('Page not found'));
  }
  assert.ok(!fs.existsSync(path.join(outDir, 'wiki', 'Algebra', 'missing.html')));
});

test('other builds do not emit public wiki HTML', async (t) => {
  const { siteDir, outDir } = fixture(t, { Algebra: [] });
  await wikiPlugin({ siteDir }, {}).postBuild({ outDir, baseUrl });
  assert.ok(!fs.existsSync(path.join(outDir, 'wiki')));
});

test('an invalid wiki node id cannot escape the wiki output directory', async (t) => {
  const { siteDir, outDir } = fixture(t, { '../outside': [] });
  await assert.rejects(
    wikiPlugin({ siteDir }, { emitDeepLinks: true }).postBuild({ outDir, baseUrl }),
    /Invalid wiki node id/,
  );
  assert.ok(!fs.existsSync(path.join(outDir, 'outside.html')));
});
