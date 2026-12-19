/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NondegenerateSupports

open MathlibExt.GameTheory LemkeHowsonWanted Convexity

-- A pure row equilibrium in a nondegenerate game leaves the column player with one used column.
example {M N : Type*} [Fintype M] [Fintype N] {A B : M → N → ℝ} (i : M)
    (y : StdSimplex ℝ N) (hn : IsNondegenerate A B) (he : IsBimatrixNash A B (.single i) y) :
    y.weights.support.card = 1 := by
  rw [← NondegenerateSupports.support_card_eq hn he]; simp [StdSimplex.single]
