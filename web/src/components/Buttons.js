/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Link from '@docusaurus/Link';

// A row of buttons, the first one primary: `links` is a list of [label, page or URL, optional id].
export default function Buttons({ links }) {
  return (
    <div className="atlas-buttons">
      {links.map(([label, target, id], i) => (
        <Link key={label} id={id} className={`button ${i ? 'button--secondary' : 'button--primary'}`} to={target}>{label}</Link>
      ))}
    </div>
  );
}
