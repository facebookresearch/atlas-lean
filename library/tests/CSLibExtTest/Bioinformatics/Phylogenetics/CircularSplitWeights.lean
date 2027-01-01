/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.CircularSplitWeights

/-! # Tests for circular split weights -/

open Cslib.Bioinformatics.Phylogenetics.CircularSplits Matrix
open WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted (splitMetric)

namespace CSLibExtTest.Bioinformatics.Phylogenetics.CircularSplitWeights

private def ab : TaxonPair 3 := ⟨(0, 1), by decide⟩
private def ac : TaxonPair 3 := ⟨(0, 2), by decide⟩
private def bc : TaxonPair 3 := ⟨(1, 2), by decide⟩

-- The column (0,2] isolates the first taxon.
example : design 3 ab ac = 1 ∧ design 3 bc ac = 0 := by
  simp only [design, of_apply, splitMetric]
  constructor
  · exact ite_eq_left (by decide)
  · exact ite_eq_right (by decide)

private noncomputable def obs (p : TaxonPair 3) : ℝ :=
  if p = ab then 3 else if p = ac then 4 else 5

-- The two columns ending at the final taxon use the cyclic successor zero.
example : crofton obs ab = 2 ∧ crofton obs ac = 1 ∧ crofton obs bc = 3 := by
  norm_num [crofton, distance, obs, ab, ac, bc, Fin.lt_def, Fin.add_def]

example (w : TaxonPair 3 → ℝ) (hw : 0 ≤ w) : projectedGradient (design 3 *ᵥ w) w = 0 :=
  (isFit_iff_projectedGradient_eq_zero _ _ hw).mp (isFit_of_exact hw rfl)

-- A negative observation for two taxa has its optimum on the boundary.
example : IsFit (n := 2) (fun _ => -1) 0 := by
  apply (isFit_iff_projectedGradient_eq_zero _ _ le_rfl).mpr
  funext i
  simp only [projectedGradient, Pi.zero_apply, lt_self_iff_false, ite_false, mulVec_zero,
    zero_sub, Pi.neg_def, neg_neg]
  apply min_eq_right
  apply mul_nonneg (by norm_num)
  unfold mulVec dotProduct
  apply Finset.sum_nonneg
  intro j _
  simp only [transpose_apply, design, of_apply, splitMetric]
  split <;> norm_num

example (d : TaxonPair 1 → ℝ) : IsFit d 0 := by
  apply isFit_of_exact le_rfl
  funext s
  exact False.elim (s.property.ne (Subsingleton.elim _ _))

end CSLibExtTest.Bioinformatics.Phylogenetics.CircularSplitWeights
