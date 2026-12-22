/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useRef } from 'react';
import clsx from 'clsx';
import styles from './styles.module.css';

export const Chevron = ({ left }) => (
  <svg viewBox="0 0 24 24" aria-hidden="true">
    <path d={left ? 'M14 6l-6 6 6 6' : 'M10 6l6 6-6 6'} />
  </svg>
);

// A panel over the map, on the left or the right, with its labelled edge tab, its one fold control, which rides on its
// inner edge while it is open. It never pushes the map. `head` is the row above its body; `foot` stays pinned at its
// bottom. On phones both are bottom sheets (styles.module.css): the handle follows the finger, and let go under 35% of
// the stage's height it closes the sheet, over 78% it makes it tall; a tap toggles tall (as in the prototype).
export default function Panel({ side, label, shortcut, open, onToggle, onTall, head, foot, children }) {
  const left = side === 'left';
  const sheet = useRef(null);
  const drag = useRef(null);
  const handle = {
    onPointerDown: (event) => {
      const panel = sheet.current;
      drag.current = { y: event.clientY, h: panel.offsetHeight, H: panel.parentNode.clientHeight, moved: false };
      event.currentTarget.setPointerCapture(event.pointerId);
      panel.classList.add(styles.dragging);
    },
    onPointerMove: (event) => {
      const d = drag.current;
      if (!d) return;
      const dy = event.clientY - d.y;
      if (Math.abs(dy) > 4) d.moved = true;
      const px = Math.max(60, Math.min(d.H * 0.95, d.h - dy));
      sheet.current.style.height = `${px}px`;
      sheet.current.parentNode.style.setProperty('--sheet', `${px}px`);
    },
    onPointerUp: () => {
      const d = drag.current, panel = sheet.current;
      drag.current = null;
      if (!d) return;
      const ratio = panel.offsetHeight / d.H;
      panel.classList.remove(styles.dragging);
      panel.style.height = '';
      panel.parentNode.style.removeProperty('--sheet');
      if (!d.moved) onTall((tall) => !tall);
      else if (ratio < 0.35) onToggle();
      else onTall(ratio > 0.78);
    },
  };
  handle.onPointerCancel = handle.onPointerUp;
  return (
    <>
      <aside ref={sheet} className={clsx(styles.panel, left ? styles.panelLeft : styles.panelRight, open && styles.panelOpen)} aria-label={label}
        aria-hidden={!open} inert={open ? undefined : ''}>
        <button type="button" className={styles.handle} aria-label={`Resize ${label}`} {...handle} />
        {head && <div className={styles.panelHead}>{head}</div>}
        <div className={styles.panelBody}>{children}</div>
        {foot && <div className={styles.panelFoot}>{foot}</div>}
      </aside>
      <button
        type="button"
        className={clsx(styles.edgeTab, styles.tip, left ? styles.edgeLeft : styles.edgeRight, open && styles.edgeOpen)}
        aria-label={`${open ? 'Hide' : 'Show'} the ${label} panel`}
        aria-expanded={open}
        aria-keyshortcuts={shortcut}
        data-tip={`${open ? 'Hide' : 'Show'} the ${label} panel`}
        data-key={shortcut}
        onClick={onToggle}>
        <Chevron left={left === open} />
        <span>{label}</span>
      </button>
    </>
  );
}
