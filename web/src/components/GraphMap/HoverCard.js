/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { forwardRef, useImperativeHandle, useRef, useState } from 'react';
import clsx from 'clsx';
import { number, stageLabel } from './stages';
import styles from './styles.module.css';

// What the pointer is over on the map: its name, where it is, its stage, its size and share proved; for a result, its
// links. A read-out with no buttons; on a touch screen, the preview a first tap shows. The map moves it with the
// pointer through `move`, without re-rendering.
const HoverCard = forwardRef(function HoverCard({ stage }, ref) {
  const [info, setInfo] = useState(null);
  const card = useRef(null);
  const place = (x, y) => {
    const node = card.current, frame = stage.current;
    // On a phone the card sits above the bar (styles.module.css).
    if (!node || !frame || window.matchMedia('(max-width: 600px)').matches) return;
    const box = frame.getBoundingClientRect(), w = node.offsetWidth, h = node.offsetHeight;
    let left = x - box.left + 16, top = y - box.top + 16;
    if (left + w > box.width - 8) left = x - box.left - w - 16;
    if (top + h > box.height - 8) top = y - box.top - h - 16;
    node.style.left = `${Math.max(8, left)}px`;
    node.style.top = `${Math.max(8, top)}px`;
  };
  useImperativeHandle(ref, () => ({
    show(next) {
      setInfo(next);
      if (next) requestAnimationFrame(() => place(next.x, next.y));
    },
    move: place,
    hide() { setInfo(null); },
    shown() { return Boolean(info); },
  }));
  if (!info) return null;
  const path = info.chain.map((step) => step.title).join(' › ');
  const result = info.kind === 'result';
  const size = result ? null : info.summary?.results;
  return (
    <div ref={card} className={clsx(styles.card, info.tapped && styles.cardTapped)} role="status" aria-live="polite">
      <div className={styles.cardTitle}>{info.title}</div>
      {path && <div className={styles.cardPath}>{path}</div>}
      <div className={styles.cardRow}>
        <span className={clsx(styles.dot, styles[`stage-${info.stage}`])} aria-hidden="true" />
        {result ? info.status || stageLabel(info.stage) : stageLabel(info.stage)}
        {size !== null && <span className={styles.cardRight}><b>{number(size)}</b> {size === 1 ? 'result' : 'results'}</span>}
      </div>
      {!result && (
        <>
          <div className={styles.cardBar} aria-hidden="true"><i style={{ width: `${info.percent}%` }} /></div>
          <div className={styles.cardRow}><span><b>{info.percent}%</b> proved in Lean</span></div>
        </>
      )}
      {result && (
        <div className={styles.cardLinks}>
          <span>Depends on {number(info.uses)}</span>
          <span>Used by {number(info.usedBy)}</span>
        </div>
      )}
      {info.tapped && <div className={styles.cardHint}>Double-tap to select and zoom</div>}
    </div>
  );
});

export default HoverCard;
