/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.ModifyLast
import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliWeightTwo

/-! # Tests for the generalized poly-Bernoulli sum formulas -/

namespace MathlibExtTest.NumberTheory.KamanoLandenPolyBernoulliCSumFormula

open MetaMathlibExt

private noncomputable abbrev testData : LandenData :=
  ⟨1, 0, 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1⟩

private theorem compositions_two : (Finset.univ : Finset (Composition 2)) =
    {Composition.single 2 (by decide), Composition.ones 2} := by
  ext c
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
    Composition.eq_single_iff_length (by decide : 0 < 2), Composition.eq_ones_iff_length]
  have hlo := c.length_pos_of_pos (by decide)
  have hhi := c.length_le
  omega

private theorem single_ne_ones_two : Composition.single 2 (by decide) ≠ Composition.ones 2 := by
  simp [Composition.eq_ones_iff_length]

-- The terms for (2) and (1, 1) contribute 4 and 5 · 6, respectively.
-- Independently of the sum formula, the two expressions on the right are both 2 · 17.
example :
    (∑ c : Composition 2, (5 : ℝ) ^ (c.length - 1) *
        generalizedPolyBernoulliC testData (fun _ => 2) (fun _ => 3) c.blocks 0) = 34 ∧
      generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 2) [2] 0 = 34 ∧
      generalizedPolyBernoulliC testData (fun _ => 2) (fun _ => 17) [1, 1] 0 = 34 := by
  classical
  obtain ⟨h2, h11, _⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 2) (fun _ => 3)
  obtain ⟨_, _, hB⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 17) (fun _ => 2)
  obtain ⟨_, hC, _⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 2) (fun _ => 17)
  rw [compositions_two, Finset.sum_insert (by simpa using single_ne_ones_two), Finset.sum_singleton]
  norm_num [h2, h11, hB, hC, Composition.ones_blocks]

-- Client of the public statement at nonzero μ and distinct weights.
example :
    (∑ c : Composition 2, (5 : ℝ) ^ (c.length - 1) *
        generalizedPolyBernoulliC testData (fun _ => 2) (fun _ => 3) c.blocks 0) =
      generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 2) [2] 0 ∧
    generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 2) [2] 0 =
      generalizedPolyBernoulliC testData (fun _ => 2) (fun _ => 17) [1, 1] 0 := by
  have h : (fun _ : Fin 1 => (2 : ℝ)) + (5 : ℝ) • (fun _ : Fin 1 => (3 : ℝ)) = fun _ => 17 := by
    funext i
    norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [h, List.replicate_succ, List.replicate_zero] using
    generalizedPolyBernoulliC_sum_formula testData (fun _ => 2) (fun _ => 3) 5 2 0 (by decide)

-- Appending 1 to [1,1] uses the same gamma form twice; raising the last 1 after
-- exchanging the first weight for gamma does the same. This uses only the coefficient API.
private theorem B_ones_two_zero :
    generalizedPolyBernoulliB testData (fun _ => 2) (fun _ => 3) [1, 1] 0 = 9 := by
  have hEq : generalizedPolyBernoulliB testData (fun _ => 2) (fun _ => 3) [1, 1] 0 =
      generalizedPolyBernoulliC testData (fun _ => 3) (fun _ => 3) [1, 1] 0 := by
    rw [generalizedPolyBernoulliB_eq_coeff _ _ _ _ (by simp), generalizedPolyBernoulliC_eq_coeff,
      show ([1, 1] : List ℕ).modifyLast (· + 1) = [1] ++ [0 + 2] from
        List.modifyLast_concat (· + 1) 1 [1],
      generalizedMultiplePolylog_up]
    have hpoly : generalizedMultiplePolylog testData (fun _ => 2) (fun _ => 3) [1, 1] =
        generalizedMultiplePolylog testData (fun _ => 3) (fun _ => 3) ([1] ++ [0 + 1]) := by
      change generalizedMultiplePolylog testData (fun _ => 2) (fun _ => 3) ([1] ++ [1]) =
        generalizedMultiplePolylog testData (fun _ => 3) (fun _ => 3) ([1] ++ [1])
      rw [generalizedMultiplePolylog_right _ _ _ [1] (by simp),
        generalizedMultiplePolylog_right _ _ _ [1] (by simp),
        generalizedMultiplePolylog_one, generalizedMultiplePolylog_one]
    rw [hpoly]
  rw [hEq]
  have hc := (generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => 3) (fun _ => 3)).2.1
  norm_num at hc
  exact hc

-- The composition terms are 6 and 5 · 9; the singleton and all-ones expressions are 17 · 3.
example :
    (∑ c : Composition 2, (5 : ℝ) ^ (c.length - 1) *
        generalizedPolyBernoulliB testData (fun _ => 2) (fun _ => 3) c.blocks 0) = 51 ∧
      generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 3) [2] 0 = 51 ∧
      generalizedPolyBernoulliC testData (fun _ => 3) (fun _ => 17) [1, 1] 0 = 51 := by
  classical
  obtain ⟨_, _, h2⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 2) (fun _ => 3)
  obtain ⟨_, _, hB⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 17) (fun _ => 3)
  obtain ⟨_, hC, _⟩ := generalizedPolyBernoulli_weight_two_zero_of_identity testData
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => 3) (fun _ => 17)
  rw [compositions_two, Finset.sum_insert (by simpa using single_ne_ones_two), Finset.sum_singleton]
  norm_num [h2, B_ones_two_zero, hB, hC, Composition.ones_blocks]

example :
    (∑ c : Composition 2, (5 : ℝ) ^ (c.length - 1) *
        generalizedPolyBernoulliB testData (fun _ => 2) (fun _ => 3) c.blocks 0) =
      generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 3) [2] 0 ∧
    generalizedPolyBernoulliB testData (fun _ => 17) (fun _ => 3) [2] 0 =
      generalizedPolyBernoulliC testData (fun _ => 3) (fun _ => 17) [1, 1] 0 := by
  have h : (fun _ : Fin 1 => (2 : ℝ)) + (5 : ℝ) • (fun _ : Fin 1 => (3 : ℝ)) = fun _ => 17 := by
    funext i
    norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [h, List.replicate_succ, List.replicate_zero] using
    generalizedPolyBernoulliB_sum_formula testData (fun _ => 2) (fun _ => 3) 5 2 0 (by decide)

end MathlibExtTest.NumberTheory.KamanoLandenPolyBernoulliCSumFormula
