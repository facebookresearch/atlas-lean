/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.PopulationStructure.DiploidCopyingPrior

/-! # Tests for the diploid Li–Stephens copying prior -/

namespace CSLibExtTest.Bioinformatics.PopulationStructure.DiploidCopyingPrior

open Cslib.Bioinformatics.PopulationStructure Cslib.Bioinformatics.PopulationStructure.LiStephens

-- With one template, every weight is `1`.
example {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (z w : Fin 1 × Fin 1) :
    (diploidPrior le_rfl hρ).1.1 z = 1 ∧ (diploidPrior le_rfl hρ).1.2 z w = 1 := by
  obtain ⟨hπ, hP, -⟩ := (diploidPrior (K := 1) le_rfl hρ).2
  refine ⟨(hπ z.1 z.2).trans (by norm_num), (hP z.1 z.2 w.1 w.2).trans ?_⟩
  simp [LiStephens.trans, Subsingleton.elim z.1 w.1, Subsingleton.elim z.2 w.2]

-- Without switches, the ordered pair of templates never changes.
example {K : ℕ} (hK : 1 ≤ K) (z w : Fin K × Fin K) :
    (diploidPrior hK (ρ := 0) (by simp)).1.2 z w = if z = w then 1 else 0 := by
  refine ((diploidPrior hK (ρ := 0) (by simp)).2.2.1 z.1 z.2 w.1 w.2).trans ?_
  simp only [LiStephens.trans, Prod.ext_iff]
  split_ifs <;> simp_all

-- With certain switches, every ordered pair has weight `1 / K ^ 2`, equal templates included.
example {K : ℕ} (hK : 1 ≤ K) (z w : Fin K × Fin K) :
    (diploidPrior hK (ρ := 1) (by simp)).1.2 z w = 1 / (K : ℝ) ^ 2 := by
  refine ((diploidPrior hK (ρ := 1) (by simp)).2.2.1 z.1 z.2 w.1 w.2).trans ?_
  simp only [LiStephens.trans, sub_self, zero_mul, zero_add]
  rw [one_div_mul_one_div, sq]

-- The pair is ordered: with `K = 2` and `ρ = 1 / 2`, moving from `(0, 1)` to `(1, 0)` changes both
-- templates, and moving to `(0, 0)` changes one.
example : (diploidPrior (K := 2) (by norm_num) (ρ := 1 / 2) (by norm_num)).1.2 (0, 1) (0, 0) =
      3 / 16 ∧
    (diploidPrior (K := 2) (by norm_num) (ρ := 1 / 2) (by norm_num)).1.2 (0, 1) (1, 0) =
      1 / 16 := by
  have h := (diploidPrior (K := 2) (by norm_num) (ρ := 1 / 2) (by norm_num)).2.2.1
  constructor
  · refine (h 0 1 0 0).trans ?_
    norm_num [LiStephens.trans]
  · refine (h 0 1 1 0).trans ?_
    norm_num [LiStephens.trans]

end CSLibExtTest.Bioinformatics.PopulationStructure.DiploidCopyingPrior
