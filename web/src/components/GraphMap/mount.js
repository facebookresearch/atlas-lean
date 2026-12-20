/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Mounts the map (engine.js) in the Graph page, with what it needs from this site:
// - its data, through data.js;
// - KaTeX, which typesets the formulas in titles and in the reading pane, loaded with the first formula;
// - the page's address: the map keeps its place there (#result=<id>, #part=<id>). Under a hash router
//   the place goes into the route's query, as #/explorer?result=<id>. Nothing is written once the page has gone.
import 'katex/dist/katex.min.css';
import './map.css';
import createGraphMap from './engine';
import graphData from './data';

const TYPESET = 'data-pm-katex';
let loadingKatex = null;

// The formulas the map marks for typesetting: spans of class arithmatex holding \( ... \).
function typeset(root) {
  const scope = root && root.nodeType === 1 ? root : document;
  const marked = Array.from(scope.querySelectorAll(`.arithmatex:not([${TYPESET}])`));
  if (scope.matches && scope.matches(`.arithmatex:not([${TYPESET}])`)) marked.push(scope);
  if (!marked.length) return Promise.resolve(true);
  loadingKatex = loadingKatex || import('katex').then((module) => module.default);
  return loadingKatex.then((katex) =>
    marked.forEach((node) => {
      if (node.hasAttribute(TYPESET)) return;
      const tex = node.textContent.replace(/^\s*\\\(/, '').replace(/\\\)\s*$/, '');
      katex.render(tex, node, { throwOnError: false, strict: 'ignore' });
      node.setAttribute(TYPESET, '');
    }),
  );
}

// The address as the map reads and writes it. What it writes keeps the page's own settings (`extra`, such as
// edges=off) after the place.
function addresses({ hashRoute, alive, extra, onPush }) {
  const own = (url) => {
    if (url === undefined || url === null) return url;
    const text = String(url), hashed = text.startsWith('#');
    const place = [hashed ? text.slice(1) : '', extra()].filter(Boolean).join('&');
    if (hashRoute !== null) return `#${hashRoute}${place ? `?${place}` : ''}`;
    return place ? `${hashed ? '' : text}#${place}` : text;
  };
  const history = {
    get state() {
      return window.history.state;
    },
    pushState(state, title, url) {
      if (!alive()) return;
      window.history.pushState(state, title, own(url));
      onPush();
    },
    replaceState(state, title, url) {
      if (alive()) window.history.replaceState(state, title, own(url));
    },
  };
  const location = {
    get href() {
      return window.location.href;
    },
    get pathname() {
      return window.location.pathname;
    },
    get search() {
      return window.location.search;
    },
    get hash() {
      if (hashRoute === null) return window.location.hash;
      const query = window.location.hash.indexOf('?');
      return query < 0 ? '' : `#${window.location.hash.slice(query + 1)}`;
    },
  };
  return { history, location };
}

// Draws the map in `host`, an empty element; returns its controls (engine.js), whose destroy() takes it down.
// options: base (the data folder's URL), wikiHref(id) and githubHref(id), hashRoute (the page's route under the hash
// router, or null under the browser router), extra() (the page's settings to keep in the address), onPush() (told when
// the map adds a history entry), and what engine.js takes as it is: rootTitle, display, inset, ownsPop, onHover and
// onHoverMove.
export default function mountGraphMap(host, { base, wikiHref, githubHref, split, hashRoute, extra = () => '', onPush = () => {}, ...rest }) {
  let live = true;
  const { history, location } = addresses({ hashRoute, alive: () => live, extra, onPush });
  const map = createGraphMap(host, { ...rest, loadJSON: graphData({ base, wikiHref, githubHref, split }), typeset, history, location });
  return {
    ...map,
    destroy() {
      live = false;
      map.destroy();
    },
  };
}
