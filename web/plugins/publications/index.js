/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Reads publications/<slug>/paper.yaml and builds the publication list,
// one page per paper, and global data the home page reads.
const fs = require('fs');
const path = require('path');
const yaml = require('js-yaml');

module.exports = function publicationsPlugin(context, options) {
  const dir = path.resolve(context.siteDir, options.path || '../publications');

  return {
    name: 'atlas-publications',

    getPathsToWatch() {
      return [path.join(dir, '*', 'paper.yaml')];
    },

    // `enabled: false` (a build without the Research section): no papers, no pages.
    async loadContent() {
      if (options.enabled === false || !fs.existsSync(dir)) return [];
      const papers = [];
      for (const slug of fs.readdirSync(dir).sort()) {
        const file = path.join(dir, slug, 'paper.yaml');
        if (!fs.existsSync(file)) continue;
        const data = yaml.load(fs.readFileSync(file, 'utf8')) || {};
        if (!data.title) throw new Error(`${file}: a paper needs a title`);
        papers.push({ slug, tags: [], results: [], ...data, date: data.date ? String(data.date) : '' });
      }
      // Newest first; formalized papers before those still in progress on the same date.
      papers.sort((a, b) => b.date.localeCompare(a.date) || (a.status === 'formalized' ? -1 : 1));
      return papers;
    },

    async contentLoaded({ content, actions }) {
      const { createData, addRoute, setGlobalData } = actions;
      const base = context.baseUrl;
      setGlobalData({ papers: content });
      if (options.enabled === false) return;

      const all = await createData('publications.json', JSON.stringify(content));
      addRoute({
        path: `${base}publications`,
        component: '@site/src/components/PublicationList.js',
        modules: { papers: all },
        exact: true,
      });

      for (const paper of content) {
        const data = await createData(`paper-${paper.slug}.json`, JSON.stringify(paper));
        addRoute({
          path: `${base}publications/${paper.slug}`,
          component: '@site/src/components/PaperPage.js',
          modules: { paper: data },
          exact: true,
        });
      }
    },
  };
};
