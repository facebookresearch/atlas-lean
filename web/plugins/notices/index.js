/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// The Notices page, /notices: THIRD_PARTY_NOTICES.md, rendered by src/components/Notices.js.
const fs = require('fs');
const path = require('path');

module.exports = function noticesPlugin(context) {
  const file = path.join(context.siteDir, 'THIRD_PARTY_NOTICES.md');
  return {
    name: 'atlas-notices',
    getPathsToWatch() {
      return [file];
    },
    async loadContent() {
      return fs.readFileSync(file, 'utf8');
    },
    async contentLoaded({ content, actions }) {
      const notices = await actions.createData('notices.json', JSON.stringify({ text: content }));
      actions.addRoute({ path: `${context.baseUrl}notices`, component: '@site/src/components/Notices.js', modules: { notices }, exact: true });
    },
  };
};
