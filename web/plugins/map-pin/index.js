/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// `import pin from '@atlas/map-pin'`: the map data's pin, the file docusaurus.config.js names for the build (`pin`):
// the commit the data was built at and its date, where the roadmap's pages live at that commit (pages_root), and the
// data folder under the site's base URL (data).
const fs = require('fs');

module.exports = function mapPinPlugin(context, options) {
  if (!fs.existsSync(options.pin)) throw new Error(`${options.pin} is missing: the map data's pin (README.md, Data)`);
  return {
    name: 'atlas-map-pin',
    configureWebpack() {
      return { resolve: { alias: { '@atlas/map-pin': options.pin } } };
    },
  };
};
