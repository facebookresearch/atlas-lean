/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import clsx from 'clsx';
import { stageOf } from './wikiData';
import styles from './Wiki.module.css';

export function StageChip({ code }) {
  const stage = stageOf(code);
  if (!stage) return null;
  return <span className={clsx(styles.chip, styles[stage.tone])}>{stage.label}</span>;
}

export function StageDot({ code }) {
  const stage = stageOf(code);
  if (!stage) return null;
  return (
    <span className={clsx(styles.dot, styles[stage.tone])} title={stage.label}>
      <span className="sr-only">{` (${stage.label})`}</span>
    </span>
  );
}

export const number = (n) => n.toLocaleString('en-GB');

// A folder's results proved in Lean, as the public site counted them: in full (`long`), or as a
// percentage after a link.
export function Progress({ proved, long }) {
  if (!proved || !proved[1]) return null;
  const [done, total] = proved;
  const text = `${number(done)} of ${number(total)} results proved`;
  if (long) return <span className={styles.progress}>{text}</span>;
  const percent = Math.floor((100 * done) / total);
  return (
    <span className={styles.progress} title={text}>
      <span aria-hidden="true">{percent}%</span>
      <span className="sr-only">{` (${percent}% proved)`}</span>
    </span>
  );
}
