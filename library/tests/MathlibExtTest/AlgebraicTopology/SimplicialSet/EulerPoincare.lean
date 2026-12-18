/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.EulerPoincare
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Field.ZMod

/-! # Euler characteristic of finite simplicial sets -/

open CategoryTheory Limits Module HomologicalComplex
open scoped Simplicial

-- The ordinary chain complex of the standard edge has degenerate simplices in every degree.
-- Counting only its two vertices and its single nondegenerate edge gives Euler characteristic one.
example : ((Δ[1] : SSet.{0}).chainComplex (ModuleCat.of ℤ ℤ)).homologyEulerChar = 1 := by
  classical
  let X := (Δ[1] : SSet.{0})
  rw [← SSet.alternating_nonDegenerate_eq_homologyEulerChar X ℤ]
  have hcard (n : ℕ) : Nat.card (X.nonDegenerate n) = (2 : ℕ).choose (n + 1) := by
    rw [Nat.card_congr (SSet.stdSimplex.nonDegenerateEquiv' (n := 1) (d := n)),
      Nat.card_eq_fintype_card]
    exact (Fintype.card_finset_len (α := Fin 2) (n + 1)).trans (by rw [Fintype.card_fin])
  simp_rw [hcard]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, Nat.choose]
  · rw [Function.support_subset_iff']
    intro n hn
    have h : 2 < n + 1 := by simp at hn; omega
    simp [Nat.choose_eq_zero_of_lt h]

-- Changing the coefficient field may change Betti numbers, but not their alternating sum.
example (X : SSet.{0}) [X.Finite] :
    (X.chainComplex (ModuleCat.of ℚ ℚ)).homologyEulerChar =
      (X.chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).homologyEulerChar :=
  (X.alternating_nonDegenerate_eq_homologyEulerChar ℚ).symm.trans
    (X.alternating_nonDegenerate_eq_homologyEulerChar (ZMod 2))
