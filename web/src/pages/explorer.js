/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Layout from '@theme/Layout';
import GraphMap, { TITLE } from '../components/GraphMap';

export default function Explorer() {
  return (
    <Layout title={TITLE} description="Every area, part and result of the ATLAS graph, their stage in Lean and what each one uses" noFooter>
      <main>
        <h1 className="sr-only">{TITLE}</h1>
        <GraphMap />
      </main>
    </Layout>
  );
}
