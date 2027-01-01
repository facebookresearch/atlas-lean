/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.CountableVariationPartitions

open Set Function MeasureTheory
open scoped ENNReal

private abbrev atoms (n : ℕ) : Set ℕ := {n}
private noncomputable def mass : VectorMeasure ℕ ℝ := VectorMeasure.dirac 7 (-2)

private lemma disjoint_atoms : Pairwise (Disjoint on atoms) := by
  intro i j hij
  simpa [atoms, onFun] using hij

-- The singleton partition tests the norm inequality on an actual signed charge.
example : ∑' n, ‖mass (atoms n)‖ₑ ≤ mass.variation univ := by
  have hU : ⋃ n, atoms n = univ := by ext x; simp [atoms]
  rw [← hU]
  exact mass.tsum_eNorm_le_variation_iUnion atoms (fun n ↦ MeasurableSet.singleton n) disjoint_atoms

-- Absolute summability concerns the real series, not just existence of an extended sum.
example : Summable (fun n ↦ ‖mass (atoms n)‖) :=
  mass.summable_norm_of_disjoint_of_variation_ne_top atoms (fun n ↦ .singleton n)
    disjoint_atoms (by unfold mass; finiteness)

-- No finite-variation hypothesis is needed for a complex measure.
example (ν : ComplexMeasure ℕ) : Summable (fun n ↦ ‖ν {n}‖) :=
  ν.summable_norm_of_disjoint atoms (fun n ↦ .singleton n) disjoint_atoms

-- On the empty set even the supremum over all countable partitions is zero.
example : (⨆ (A : ℕ → Set ℕ) (_ : ∀ n, MeasurableSet (A n))
    (_ : Pairwise (Disjoint on A)) (_ : ⋃ n, A n = ∅), ∑' n, ‖mass (A n)‖ₑ) = 0 := by
  rw [← mass.variation_eq_iSup_tsum_partition MeasurableSet.empty, measure_empty]
