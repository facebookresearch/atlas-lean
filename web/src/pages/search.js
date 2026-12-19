/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Page from '@site/src/components/Page';
import SiteSearch from '@site/src/components/search/SiteSearch';
import 'katex/dist/katex.min.css';

// The global search: every kind of result, grouped by what the reader wants, each group leading
// on to its section. `?q=` carries the query, so a navbar icon or ⌘K can open this page later.
export default function Search() {
  return (
    <Page
      title="Search"
      description="Search ATLAS: the wiki, the open problems, the Lean declarations of Atlas-Lean and Mathlib, and the map"
      eyebrow="Search"
      heading="Search ATLAS"
      lead="Find an explanation, a big goal, a declaration in Atlas-Lean or Mathlib, or a place on the map.">
      <SiteSearch preset="all" autoFocus />
    </Page>
  );
}
