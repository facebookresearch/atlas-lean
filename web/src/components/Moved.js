/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useEffect } from 'react';
import Link from '@docusaurus/Link';
import { useHistory, useLocation } from '@docusaurus/router';
import useBaseUrl from '@docusaurus/useBaseUrl';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import Page from './Page';

// An old address: it sends the reader on to `to`, keeping the query and the anchor. Under a hash
// router, routes carry no base URL.
export default function Moved({ name, to, target }) {
  const history = useHistory();
  const { search, hash } = useLocation();
  const url = useBaseUrl(to);
  const hashRouter = useDocusaurusContext().siteConfig.future?.experimental_router === 'hash';
  useEffect(() => {
    history.replace(`${hashRouter ? to : url}${search}${hash}`);
  }, [history, hashRouter, to, url, search, hash]);
  return (
    <Page title={`${name} has moved`} heading={`The ${name} page has moved`}>
      <Link to={to}>Continue to {target} →</Link>
    </Page>
  );
}
