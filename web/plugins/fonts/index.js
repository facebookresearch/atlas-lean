/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Fonts are always files. Webpack's url-loader inlines files under 10 KB, as base64, into the CSS that loads them,
// and every page loads the site's one stylesheet: KaTeX's 14 small fonts (119 KB of base64) made every page wait for
// them before its first paint. As files, the browser fetches only the fonts a page's formulas use, when it uses them.
module.exports = function fontsPlugin() {
  return {
    name: 'atlas-fonts-as-files',
    configureWebpack(config) {
      config.module.rules
        .filter((rule) => rule.test instanceof RegExp && rule.test.test('font.woff2'))
        .forEach((rule) =>
          (rule.use || []).forEach((use) => {
            if (use && use.options && 'limit' in use.options) use.options.limit = false;
          }),
        );
      return {};
    },
  };
};
