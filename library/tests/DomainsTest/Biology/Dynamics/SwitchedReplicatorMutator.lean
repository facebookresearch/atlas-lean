/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SwitchedReplicatorMutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Domains.Biology.Dynamics.SwitchedReplicatorMutator`

* The payoffs `b₁ = 0`, `b₂ = 1/2` with the mutation rates `μ₁ = 0` and `μ₂ = 1/2` are in the
  fixed-point configuration with `a₁ = 0`, `a₂ = 2/3`, `a₃ = 1` and `â = 1/2`, since
  `Y_0(x) = x (1 - x) (3x/2 - 1)` and `Y_{1/2}(x) = -(2x - 1)(3x² - 3x + 2)/4`. For the switching
  rates `q₁₂ = q₂₁ = 1`, the path from `x₀ = 9/10`, above the unstable point `a₂`, is almost surely
  in `(0, 1/2)` for all large `t`, and the family of paths is regular and not recurrent with
  respect to `(2/3, 1)`.
* The payoffs `b₁ = b₂ = 0` with `μ₁ = 0` and `μ₂ = 1` are in the configuration with `a₁ = 0`,
  `a₂ = 1/2`, `a₃ = 1` and `â = 1/2`, since `Y_0(x) = x (1 - x) (2x - 1)` and
  `Y_1(x) = (1 - 2x)(1 - x + x²)`; from `x₀ = 1/4` the path almost surely stays below `1/2`.
* An interior instance: `b₁ = b₂ = 0` with `μ₁ = 3/16` and `μ₂ = 1/2` are in the configuration
  with `a₁ = 1/4`, `a₂ = 1/2`, `a₃ = 3/4` and `â = 1/2`, since
  `Y_{3/16}(x) = -2 (x - 1/4)(x - 1/2)(x - 3/4)` and `Y_{1/2}(x) = -(2x - 1)(2x² - 2x + 1)/2`. From
  `x₀ = 1/8 < a₁`, the hitting time of `a₁` has finite expectation, and the path almost surely
  stays below `1/2`.
-/

namespace DomainsTest.Biology.Dynamics.SwitchedReplicatorMutator

open Set Filter MeasureTheory Domains.Biology.Dynamics.SwitchedReplicatorMutator
open scoped NNReal ENNReal

private theorem config_asym : IsFixedPointConfig 0 (1 / 2) 0 (1 / 2) 0 (2 / 3) 1 (1 / 2) where
  b₁_nonneg := le_rfl
  b₁_lt_one := by norm_num
  b₂_nonneg := by norm_num
  b₂_lt_one := by norm_num
  μ₁_nonneg := le_rfl
  μ₁_lt_μ₂ := by norm_num
  μ₂_le_one := by norm_num
  a₁_nonneg := le_rfl
  a₁_lt_a₂ := by norm_num
  a₂_lt_a₃ := by norm_num
  a₃_le_one := le_rfl
  field_μ₁_eq_zero_iff := by
    intro x _
    have e : field 0 (1 / 2) 0 x = x * (1 - x) * (3 * x / 2 - 1) := by unfold field; ring
    rw [e]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
    · rintro (rfl | rfl | rfl) <;> norm_num
  hat_mem := ⟨by norm_num, by norm_num⟩
  field_μ₂_eq_zero_iff := by
    intro x _
    have e : field 0 (1 / 2) (1 / 2) x =
        -(1 / 4) * ((2 * x - 1) * (3 * x ^ 2 - 3 * x + 2)) := by
      unfold field; ring
    have hq : 0 < 3 * x ^ 2 - 3 * x + 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [e]
    constructor
    · intro h
      have h' : (2 * x - 1) * (3 * x ^ 2 - 3 * x + 2) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · linarith
    · rintro rfl; norm_num

-- From above the unstable point, the path ends up below `â = 1/2`.
example : ∀ᵐ ω ∂switchingMeasure 1 1, ∃ T₀, ∀ t, T₀ ≤ t →
    switchedPath 0 (1 / 2) 0 (1 / 2) 1 1 (9 / 10) 0 ω t ∈ Ioo 0 (1 / 2) :=
  ((positive_recurrent_of_lt config_asym one_pos one_pos (by norm_num)).1 (9 / 10)
    ⟨by norm_num, by norm_num⟩ 0).mono fun _ hω => hω.1

example : ¬IsRecurrentWRT (switchedPath 0 (1 / 2) 0 (1 / 2) 1 1) (regime 1 1)
    (switchingMeasure 1 1) (Ioo (2 / 3) 1) univ :=
  (transient_of_lt config_asym one_pos one_pos (by norm_num)).2 _ subset_rfl univ

example : IsRegular (switchedPath 0 (1 / 2) 0 (1 / 2) 1 1) (switchingMeasure 1 1) :=
  (boundary_repulsion config_asym one_pos one_pos).2.2.2.2.2.2.1

private theorem config_sym : IsFixedPointConfig 0 0 0 1 0 (1 / 2) 1 (1 / 2) where
  b₁_nonneg := le_rfl
  b₁_lt_one := by norm_num
  b₂_nonneg := le_rfl
  b₂_lt_one := by norm_num
  μ₁_nonneg := le_rfl
  μ₁_lt_μ₂ := by norm_num
  μ₂_le_one := le_rfl
  a₁_nonneg := le_rfl
  a₁_lt_a₂ := by norm_num
  a₂_lt_a₃ := by norm_num
  a₃_le_one := le_rfl
  field_μ₁_eq_zero_iff := by
    intro x _
    have e : field 0 0 0 x = x * (1 - x) * (2 * x - 1) := by unfold field; ring
    rw [e]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
    · rintro (rfl | rfl | rfl) <;> norm_num
  hat_mem := ⟨by norm_num, by norm_num⟩
  field_μ₂_eq_zero_iff := by
    intro x _
    have e : field 0 0 1 x = (1 - 2 * x) * (1 - x + x ^ 2) := by unfold field; ring
    have hq : 0 < 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [e]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h' | h'
      · linarith
      · linarith
    · rintro rfl; norm_num

-- With symmetric payoffs, the path from below `1/2` stays below `1/2`.
example : ∀ᵐ ω ∂switchingMeasure 1 1, ∀ t, 0 ≤ t →
    switchedPath 0 0 0 1 1 1 (1 / 4) 0 ω t < 1 / 2 :=
  ((symmetric_payoffs config_sym one_pos one_pos rfl).2.2.1 (1 / 4)
    ⟨by norm_num, by norm_num⟩ 0).mono fun _ hω => hω.1

private theorem config_interior :
    IsFixedPointConfig 0 0 (3 / 16) (1 / 2) (1 / 4) (1 / 2) (3 / 4) (1 / 2) where
  b₁_nonneg := le_rfl
  b₁_lt_one := by norm_num
  b₂_nonneg := le_rfl
  b₂_lt_one := by norm_num
  μ₁_nonneg := by norm_num
  μ₁_lt_μ₂ := by norm_num
  μ₂_le_one := by norm_num
  a₁_nonneg := by norm_num
  a₁_lt_a₂ := by norm_num
  a₂_lt_a₃ := by norm_num
  a₃_le_one := by norm_num
  field_μ₁_eq_zero_iff := by
    intro x _
    have e : field 0 0 (3 / 16) x = -2 * ((x - 1 / 4) * (x - 1 / 2) * (x - 3 / 4)) := by
      unfold field; ring
    rw [e]
    constructor
    · intro h
      have h' : (x - 1 / 4) * (x - 1 / 2) * (x - 3 / 4) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · rcases mul_eq_zero.1 h'' with h3 | h3
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> norm_num
  hat_mem := ⟨by norm_num, by norm_num⟩
  field_μ₂_eq_zero_iff := by
    intro x _
    have e : field 0 0 (1 / 2) x = -(1 / 2) * ((2 * x - 1) * (2 * x ^ 2 - 2 * x + 1)) := by
      unfold field; ring
    have hq : 0 < 2 * x ^ 2 - 2 * x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [e]
    constructor
    · intro h
      have h' : (2 * x - 1) * (2 * x ^ 2 - 2 * x + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · linarith
    · rintro rfl; norm_num

-- In the interior instance, the hitting time of `a₁ = 1/4` from `1/8` has finite expectation.
example : ∫⁻ ω, hittingAfter (fun (u : ℝ≥0) ω => switchedPath 0 0 (3 / 16) (1 / 2) 1 1 (1 / 8) 0 ω u)
    {1 / 4} 0 ω ∂switchingMeasure 1 1 < ∞ :=
  (boundary_repulsion config_interior one_pos one_pos).1 (1 / 8) ⟨by norm_num, by norm_num⟩ 0

-- In the interior instance, the path from `1/8` stays below `1/2`.
example : ∀ᵐ ω ∂switchingMeasure 1 1, ∀ t, 0 ≤ t →
    switchedPath 0 0 (3 / 16) (1 / 2) 1 1 (1 / 8) 0 ω t < 1 / 2 :=
  ((symmetric_payoffs config_interior one_pos one_pos rfl).2.2.1 (1 / 8)
    ⟨by norm_num, by norm_num⟩ 0).mono fun _ hω => hω.1

end DomainsTest.Biology.Dynamics.SwitchedReplicatorMutator
