/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useContext } from 'react';
import { Level } from './Section';

// Paragraphs side by side, each with an optional title: `items` is a list of { title, text }.
export default function Columns({ items }) {
  const Heading = `h${useContext(Level)}`;
  return (
    <div className="atlas-columns">
      {items.map(({ title, text }) => (
        <div key={title || text}>
          {title && <Heading className="atlas-columns__title">{title}</Heading>}
          <p>{text}</p>
        </div>
      ))}
    </div>
  );
}
