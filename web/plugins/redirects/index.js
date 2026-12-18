/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Writes a plain redirect page for each of the old public site's entry points, once the build output is written:
// `entries` lists [old folder, page here or URL, its name, keep the #hash] (docusaurus.config.js, OLD_ENTRIES).
// src/redirects.js maps every other old address from the 404 page.
const fs = require('fs');
const path = require('path');

const escape = (s) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;');

module.exports = function redirectsPlugin(context, options) {
  return {
    name: 'atlas-redirects',
    async postBuild({ outDir }) {
      for (const [folder, target, name, keepHash] of options.entries || []) {
        const url = /^https?:/.test(target) ? target : `${'../'.repeat(folder.split('/').length)}${target}`;
        const go = JSON.stringify(url) + (keepHash ? ' + location.hash' : '');
        const page = [
          '<!doctype html>',
          '<html lang="en">',
          '<head>',
          '<meta charset="utf-8">',
          '<title>ATLAS</title>',
          '<meta name="robots" content="noindex">',
          `<link rel="canonical" href="${escape(url)}">`,
          `<meta http-equiv="refresh" content="0; url=${escape(url)}">`,
          `<script>location.replace(${go});</script>`,
          '</head>',
          `<body><p>This page has moved to <a href="${escape(url)}">${escape(name)}</a>.</p></body>`,
          '</html>',
          '',
        ].join('\n');
        fs.mkdirSync(path.join(outDir, folder), { recursive: true });
        fs.writeFileSync(path.join(outDir, folder, 'index.html'), page);
      }
    },
  };
};
