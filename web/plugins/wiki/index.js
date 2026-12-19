/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// The wiki: one client-rendered route, /wiki/<node id>, over the snapshot in static/wiki/
// (written by scripts/refresh-wiki.py). The manifest goes into global data so the landing
// page needs no fetch; folder and page shards load on demand.
const fs = require('fs');
const path = require('path');

module.exports = function wikiPlugin(context, options) {
  const dir = path.resolve(context.siteDir, options.path || 'static/wiki');
  const manifest = path.join(dir, 'manifest.json');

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
      // Not exact: /wiki/<any node id> renders the same component. The static host serves the
      // site's 404.html for paths without a file, and the client router then shows the node.
      actions.addRoute({
        path: `${context.baseUrl}wiki`,
        component: '@site/src/components/wiki/WikiApp.js',
        exact: false,
      });
    },
  };
};
