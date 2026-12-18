/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Layout from '@theme/Layout';
import BrowserOnly from '@docusaurus/BrowserOnly';
import useIsBrowser from '@docusaurus/useIsBrowser';
import WikiLanding from './WikiLanding';
import WikiNode, { PAGE } from './WikiNode';

// The node id is what follows the route's own path: /wiki/Physics/fluid-mechanics -> Physics/fluid-mechanics.
function nodeId(route, location) {
  const base = (route?.path || '/wiki').replace(/\/+$/, '');
  const path = location.pathname.startsWith(base) ? location.pathname.slice(base.length) : '';
  const id = path.replace(/^\/+|\/+$/g, '');
  try {
    return id.split('/').map(decodeURIComponent).join('/');
  } catch {
    return id;
  }
}

export default function WikiApp({ route, location }) {
  const id = nodeId(route, location);
  const isBrowser = useIsBrowser();
  if (!id) return <WikiLanding />;
  // Node pages render in the browser because their data loads on demand. Remount the layout
  // so it does not keep attributes from the static HTML shell.
  return (
    <Layout key={isBrowser ? 'browser' : 'prerendered'}>
      <BrowserOnly fallback={<div className={PAGE} />}>{() => <WikiNode id={id} />}</BrowserOnly>
    </Layout>
  );
}
