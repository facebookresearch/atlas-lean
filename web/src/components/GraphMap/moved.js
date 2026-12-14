/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Where a folder or page of the graph went when the roadmap moved it: the map data's moved.json, derived from
// search.json's `moved` lists ({folders: {old: new}, pages: {old: new}}) by scripts/refresh-graph-map.py. The map's
// #part= and #result= addresses and the wiki's pages look an unknown id up here before calling it unknown.
import { text } from './data';

// The id an old id now has: a page by its own entry, anything else by the deepest moved folder it is in. Null when it
// did not move.
export function movedTo(moved, id) {
  if (!moved || !id) return null;
  if (moved.pages?.[id]) return moved.pages[id];
  const folders = moved.folders || {};
  if (folders[id]) return folders[id];
  for (let cut = id.lastIndexOf('/'); cut > 0; cut = id.lastIndexOf('/', cut - 1)) {
    if (folders[id.slice(0, cut)]) return folders[id.slice(0, cut)] + id.slice(cut);
  }
  return null;
}

const loaded = new Map();

// The moved lists under the map data folder at `base` (a URL), read once; empty when the data has none.
export function loadMoved(base) {
  if (!loaded.has(base)) {
    loaded.set(base, fetch(new URL('moved.json.gz', base))
      .then((response) => (response.ok ? text(response).then(JSON.parse) : null))
      .catch(() => null)
      .then((data) => data || { folders: {}, pages: {} }));
  }
  return loaded.get(base);
}
