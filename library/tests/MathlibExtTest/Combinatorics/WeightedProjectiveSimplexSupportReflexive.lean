/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.WeightedProjectiveSimplexSupportReflexive

/-! # Regression tests for the support form of the reflexivity criterion -/

open MetaMathlibExt

private def support : Fin 3 → ℕ := ![2, 3, 4]
private def goodMultiplicity : Fin 3 → ℕ := ![2, 1, 1]
private def badMultiplicity : Fin 3 → ℕ := ![1, 1, 1]
private def goodWeights : Fin 4 → ℕ := ![2, 2, 3, 4]

private theorem valid (x : Fin 3 → ℕ) (hx : ∀ i, 1 ≤ x i) : ValidSupport support x :=
  ValidSupport.of_injective (by decide) (by
    intro i j
    revert i j
    decide) (by decide) hx

-- Independently check the simplices for the two explicitly expanded weight vectors.
-- The entries of `(2, 2, 3, 4)` all divide 12; the 3 in `(2, 3, 4)` does not divide 10.
example : IsReflexive (weightedSimplex goodWeights) :=
  (reflexive_iff_weight_dvd goodWeights (by decide)).mpr (by decide)

example : ¬ IsReflexive (weightedSimplex support) := by
  intro h
  have hd := (reflexive_iff_weight_dvd support (by decide)).mp h 1
  exact (by decide : ¬ (3 : ℕ) ∣ 10) hd

-- The LCM is 12, not the product 24. Check the support arithmetic without the new criterion.
private theorem support_lcm : weightLcm (List.ofFn support) = 12 := by
  rw [weightLcm_eq_multiset_lcm]
  decide

private theorem support_dvd_good :
    weightLcm (List.ofFn support) ∣ 1 + ∑ i, goodMultiplicity i * support i := by
  rw [support_lcm]
  decide

private theorem support_not_dvd_bad :
    ¬ weightLcm (List.ofFn support) ∣ 1 + ∑ i, badMultiplicity i * support i := by
  rw [support_lcm]
  decide

-- Clients use both directions of the public support criterion for the expanded lists.
example : IsReflexive (weightedSimplexList (expandSupport support goodMultiplicity)) :=
  (reflexive_support_iff_lcm_dvd support _ (valid _ (by decide))).mpr support_dvd_good

example : ¬ IsReflexive (weightedSimplexList (expandSupport support badMultiplicity)) :=
  fun h ↦ support_not_dvd_bad ((reflexive_support_iff_lcm_dvd support _ (valid _ (by decide))).mp h)
