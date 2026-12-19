/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Removes files and folders from the build output once it is written: `paths`, relative to the output folder.
// docusaurus.config.js lists the data only an absent section reads (static/ is copied whole).
const fs = require('fs');
const path = require('path');

module.exports = function omitPlugin(context, options) {
  return {
    name: 'atlas-omit',
    async postBuild({ outDir }) {
      for (const rel of options.paths || []) fs.rmSync(path.join(outDir, rel), { recursive: true, force: true });
    },
  };
};
