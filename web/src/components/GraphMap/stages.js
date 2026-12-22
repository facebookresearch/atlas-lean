/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// The four stages the Graph page shows, as the map groups a result's status (engine.js, group) and the wiki names them.
export const STAGES = [
  { id: 'done', label: 'Proved', desc: 'Every result is proved in Lean.' },
  { id: 'progress', label: 'Ready to work on', desc: 'Can be stated or proved now.' },
  { id: 'waiting', label: 'Waiting', desc: 'Needs results that are not done yet.' },
  { id: 'planned', label: 'Planned', desc: 'On the map, not started.' },
];

export const stageLabel = (id) => (STAGES.find((stage) => stage.id === id) || STAGES[3]).label;

export const number = (n) => Number(n || 0).toLocaleString('en-GB');

// A part's results that are not only planned, as a share of all of them.
export const coverage = (summary, counts) =>
  summary?.results ? Math.round(100 * (1 - (counts?.planned || 0) / summary.results)) : 0;
