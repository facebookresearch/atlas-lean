/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Head from '@docusaurus/Head';
import { PageMetadata as ThemePageMetadata } from '@docusaurus/theme-common';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';

// Tab titles read "ATLAS | Page": the site name first, where Docusaurus puts it last.
function useTabTitle(page) {
  const site = useDocusaurusContext().siteConfig.title;
  const name = page?.trim();
  return name && name !== site ? `${site} | ${name}` : site;
}

export function PageTitle({ page }) {
  const title = useTabTitle(page);
  return (
    <Head>
      <title>{title}</title>
      <meta property="og:title" content={title} />
    </Head>
  );
}

// Docusaurus's PageMetadata, with the tab title in that order.
export function PageMetadata({ title, ...rest }) {
  return (
    <>
      <ThemePageMetadata title={title} {...rest} />
      <PageTitle page={title} />
    </>
  );
}
