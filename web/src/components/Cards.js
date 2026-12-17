/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useContext } from 'react';
import Link from '@docusaurus/Link';
import clsx from 'clsx';
import { Level } from './Section';

// Framed cards in a grid.
export default function Cards({ children }) {
  return <div className="atlas-cards">{children}</div>;
}

// A small uppercase label; `accent` colours it.
export function Label({ as: Tag = 'span', accent = false, children }) {
  return <Tag className={clsx('atlas-label', accent && 'atlas-label--accent')}>{children}</Tag>;
}

// A card: a label, a title, a line of text, then `children`. With `to` or `href`, the whole card is a link.
export function Card({ label, accent, title, text, to, href, children }) {
  const Heading = `h${useContext(Level)}`;
  const content = (
    <>
      {label && <Label accent={accent}>{label}</Label>}
      <Heading className="atlas-card__title">{title}</Heading>
      {text && <p className="atlas-card__text">{text}</p>}
      {children}
    </>
  );
  return to || href
    ? <Link className="atlas-card" to={to} href={href}>{content}</Link>
    : <article className="atlas-card">{content}</article>;
}
