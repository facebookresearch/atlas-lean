/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { createContext, useContext } from 'react';

// The level of a section's heading: 2 in a page body or a band, one more in each titled section.
export const Level = createContext(2);

// A titled part of a page, with an optional lead; with an `id`, its heading's id is `<id>-title`.
// `anchors` are old ids that now land here. A band spans the page, with the content column inside.
export default function Section({ id, anchors = [], title, lead, band = false, children }) {
  const level = useContext(Level);
  const Heading = `h${level}`;
  const headingId = id && title ? `${id}-title` : undefined;
  const content = (
    <Level.Provider value={title ? level + 1 : level}>
      {title && <Heading id={headingId}>{title}</Heading>}
      {lead && <p className={band ? 'atlas-band__lead' : 'atlas-lead'}>{lead}</p>}
      {children}
    </Level.Provider>
  );
  return (
    <section id={id} className={band ? 'atlas-band' : 'atlas-section'} aria-labelledby={headingId}>
      {anchors.map((anchor) => <span key={anchor} id={anchor} />)}
      {band ? <div className="atlas-container">{content}</div> : content}
    </section>
  );
}
