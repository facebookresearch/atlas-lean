/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.WordSeries.Basic

open WordSeries Block

-- Switching the cycle on the diagonal frees a previously forbidden pair.
example : Valid [(left 0, 0), (right 0, 0)] := by
  simp only [Valid, List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact (show allows true 0 0 by decide)

example (a b : Series) : (a * b).coeff [(left 0, 0), (right 1, 0)] = 0 := by
  apply Series.support
  simp only [Valid, List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact (show ¬ allows false 0 0 by decide)

example (a b : Series) : (a * b).coeff [] = a.coeff [] * b.coeff [] := by
  rw [Series.mul_coeff _ _ .nil]
  simp [Series.conv]
