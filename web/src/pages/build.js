/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Link from '@docusaurus/Link';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import Page from '@site/src/components/Page';
import Band from '@site/src/components/Band';
import SiteSearch from '@site/src/components/search/SiteSearch';
import 'katex/dist/katex.min.css';

export default function Build() {
  const { repo } = useDocusaurusContext().siteConfig.customFields;
  return (
    <Page
      bands
      title="Build"
      description="See what is already in Lean, and build on Atlas-Lean in your own project"
      eyebrow="Build"
      heading="Build with Atlas-Lean"
      lead={<>
        Mathematics is built on what came before. Atlas-Lean gathers those foundations in Lean, so you can build on proved
        results instead of proving them again from scratch.{' '}
        <a href={`${repo}/blob/main/docs/using-atlas-lean.md#depend-on-atlas-lean-from-your-lean-project`}>Get started on GitHub</a>. If something you need
        is missing, the <a href={`${repo}/blob/main/CONTRIBUTING.md`}>contributing guide</a> shows how to add it; for a larger
        gap, such as a whole area of your field, <Link to="/contribute#set-the-direction">propose it as a goal</Link>.
      </>}>
      <Band
        id="check"
        anchors={['libraries', 'libraries-title', 'use-from-lean', 'use-from-lean-title']}
        title="Is it already in Lean?"
        lead="Search Atlas-Lean, Mathlib, Lean core and Batteries.">
        <SiteSearch preset="lean" />
      </Band>
    </Page>
  );
}
