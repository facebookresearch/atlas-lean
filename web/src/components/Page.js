/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Layout from '@theme/Layout';

// A page: its header (an eyebrow, the title, a lead, then `header`), then any `children` in the body
// column or, with `bands`, as full-width bands.
export default function Page({ title, description, eyebrow, heading = title, lead, header, bands = false, children }) {
  return (
    <Layout title={title} description={description}>
      <main>
        <header className="atlas-header">
          <div className="atlas-container">
            {eyebrow && <p className="atlas-eyebrow">{eyebrow}</p>}
            <h1>{heading}</h1>
            {lead && <p className="atlas-header__lead">{lead}</p>}
            {header && <div className="atlas-header__more">{header}</div>}
          </div>
        </header>
        {children && (bands ? children : <div className="atlas-container atlas-body">{children}</div>)}
      </main>
    </Layout>
  );
}
