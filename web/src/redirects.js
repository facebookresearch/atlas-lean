/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Where an address of the old public site (atlas-lean's earlier GitHub Pages site, which this one replaces) leads
// now: { to } for a page of this site, { href } for one elsewhere, { page } for a roadmap page or folder (a wiki id,
// which the 404 page first looks up in the map's moved lists), or null. `path` is relative to the site's base URL (no
// leading slash); `hash` is kept; `sections` are the build's (docusaurus.config.js). The 404 page applies it;
// plugins/redirects writes plain redirect pages for the old entry points, and the home page sends the map's old
// #part= and #result= addresses on to the Graph page.
const MATHLIB_DOCS = 'https://leanprover-community.github.io/mathlib4_docs/';
// The old site's sources/ followed the repository's layout of the time, with the Lean libraries at its root. Each now
// lives under library/, and each test library under library/tests/.
const LIBRARIES = ['CSLibExt', 'Domains', 'MathlibExt', 'PhyslibExt', 'WantedExt'];
const TEST_LIBRARIES = ['CSLibExtTest', 'DomainsTest', 'MathlibExtTest', 'PhyslibExtTest'];

function repositoryPath(file) {
  const root = file.split('/')[0];
  if (LIBRARIES.includes(root)) return `library/${file}`;
  if (TEST_LIBRARIES.includes(root)) return `library/tests/${file}`;
  return file;
}

export function oldSiteTarget(path, hash, repo, sections) {
  const page = path.replace(/(^|\/)index\.html$/, '').replace(/\.html$/, '').replace(/\/$/, '');
  const [first, ...rest] = page.split('/');
  const tail = rest.join('/');
  if (first === 'roadmap') return tail ? { page: tail, hash } : { to: '/wiki' };
  if (page === 'dependencies/map' || first === 'coverage') return { to: `/explorer${hash}` };
  if (first === 'mathlib') return tail ? { href: `${MATHLIB_DOCS}${tail}.html${hash}` } : sections.build ? { to: '/build' } : { href: MATHLIB_DOCS };
  if (first === 'sources') return { href: tail ? `${repo}/blob/main/${repositoryPath(/\.\w+$/.test(tail) ? tail : `${tail}.lean`)}` : repo };
  return null;
}

// The map's old addresses on the home page (#part=…, #result=…) belong to the Graph page.
export const isOldMapHash = (hash) => /^#(part|result)=/.test(hash);
