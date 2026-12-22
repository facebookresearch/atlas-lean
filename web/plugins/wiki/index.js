/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// The wiki: one client-rendered route, /wiki/<node id>, over the snapshot in static/wiki/
// (written by scripts/refresh-wiki.py). Folder and page shards load on demand.
const fs = require('fs');
const path = require('path');

function writeDeepLinks(outDir, baseUrl, folders, { favicon, headTags, preBodyTags, postBodyTags }) {
  const notFound = fs.readFileSync(path.join(outDir, '404.html'), 'utf8');
  const styles = [...notFound.matchAll(/<link rel="stylesheet" href="([^"]+)"\s*\/?>/g)]
    .filter((match) => match[1].startsWith(`${baseUrl}assets/`));
  const scripts = [...notFound.matchAll(/<script src="([^"]+)"><\/script>/g)]
    .filter((match) => match[1].startsWith(`${baseUrl}assets/`));
  if (!styles.length || !scripts.length) throw new Error('Cannot find the wiki app assets in 404.html');

  const shell = [
    '<!doctype html><html lang="en"><head><meta charset="utf-8">',
    '<meta name="viewport" content="width=device-width,initial-scale=1">',
    '<title>ATLAS Wiki</title>',
    favicon ? `<link rel="icon" href="${baseUrl}${favicon}">` : '',
    headTags,
    ...styles.map(([tag]) => tag),
    '</head><body>',
    preBodyTags,
    '<div id="__docusaurus"></div>',
    `<noscript>JavaScript is required to open this page. <a href="${baseUrl}wiki">ATLAS Wiki</a></noscript>`,
    ...scripts.map(([tag]) => tag),
    postBodyTags,
    '</body></html>',
  ].join('');

  for (const [folder, pages] of Object.entries(folders)) {
    const ids = folder ? [folder] : [];
    for (const page of pages) ids.push(folder ? `${folder}/${page}` : page);
    for (const id of ids) {
      if (!id.split('/').every((segment) => /^[\w-]+$/.test(segment))) {
        throw new Error(`Invalid wiki node id: ${id}`);
      }
      const file = path.join(outDir, 'wiki', `${id}.html`);
      fs.mkdirSync(path.dirname(file), { recursive: true });
      fs.writeFileSync(file, shell, { flag: 'wx' });
    }
  }
}

module.exports = function wikiPlugin(context, options) {
  const dir = path.resolve(context.siteDir, options.path || 'static/wiki');
  const manifest = path.join(dir, 'manifest.json');
  const index = path.join(dir, 'index.json');

  return {
    name: 'atlas-wiki',

    getPathsToWatch() {
      return [manifest];
    },

    async loadContent() {
      if (!fs.existsSync(manifest)) return null;
      const { source, scope, areas } = JSON.parse(fs.readFileSync(manifest, 'utf8'));
      return { source, scope, areas };
    },

    async contentLoaded({ content, actions }) {
      actions.setGlobalData(content || {});
      actions.addRoute({
        path: `${context.baseUrl}wiki`,
        component: '@site/src/components/wiki/WikiApp.js',
        exact: false,
      });
    },

    async postBuild({ outDir, baseUrl, siteConfig = {}, headTags, preBodyTags, postBodyTags }) {
      if (!options.emitDeepLinks) return;
      // GitHub Pages serves <id>.html for an extensionless URL. Use the snapshot index
      // rather than adding a Docusaurus route for each node.
      const { folders } = JSON.parse(fs.readFileSync(index, 'utf8'));
      writeDeepLinks(outDir, baseUrl, folders, { favicon: siteConfig.favicon, headTags, preBodyTags, postBodyTags });
    },
  };
};
