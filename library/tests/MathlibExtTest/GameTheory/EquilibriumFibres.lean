/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EquilibriumFibres

open MathlibExt.GameTheory LemkeHowsonWanted Convexity

-- Taking a midpoint does not require either equilibrium to have full support.
example {M N : Type*} [Fintype M] [Fintype N] {A B : M → N → ℝ} {x z : StdSimplex ℝ M}
    {y : StdSimplex ℝ N} (hx : IsBimatrixNash A B x y) (hz : IsBimatrixNash A B z y) :
    ∃ w : StdSimplex ℝ M, (∀ i, w.weights i = (1 / 2 : ℝ) * x.weights i + 1 / 2 * z.weights i) ∧
      IsBimatrixNash A B w y := by
  obtain ⟨w, hw, he⟩ := EquilibriumFibres.row_fibre_segment A B hx hz (1 / 2) (by constructor <;> norm_num)
  refine ⟨w, fun i => ?_, he⟩
  rw [hw]; norm_num
