/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
const roadmapPath = 'roadmap/ComputerScience/computational-geometry/open-problems-project/optimization-and-complexity/';

export const researchProblems = [
  {
    slug: 'separating-two-sums-of-square-roots',
    title: 'Separating two sums of square roots',
    question: 'How close can two unequal sums of square roots of integers be?',
  },
  {
    slug: 'sorting-a-sumset',
    title: 'Sorting a sumset',
    question: 'Can you sort the pairwise sums of two sets of n real numbers in O(n²) time on a real RAM?',
  },
];

export function researchProblemUrl(explorer, slug) {
  return new URL(`${roadmapPath}${slug}.html`, explorer).href;
}
