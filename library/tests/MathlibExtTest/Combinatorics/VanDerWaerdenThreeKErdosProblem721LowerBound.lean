/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721LowerBound

/-!
# Tests for the lower bound on `W(3, k)`

The interval `{1, …, 6}` forces `W(3, 2)` and `{1, …, 5}` does not, and the lower bound excludes
every polynomial bound on `W(3, k)`.
-/

namespace MathlibExtTest.Combinatorics.VanDerWaerdenThreeKErdosProblem721LowerBound

open Filter
open MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Wanted

example : ForcesThreeK 6 2 := by
  intro c
  by_contra! h
  have hred : ∀ a, 1 ≤ a → a ≤ 4 → c a = true → c (a + 1) = true → c (a + 2) = true → False :=
    fun a h₁ h₂ h₃ h₄ h₅ => h.1 ⟨a, 1, one_pos, fun i hi => match i, hi with
      | 0, _ => ⟨by omega, by omega, by simpa using h₃⟩
      | 1, _ => ⟨by omega, by omega, by simpa using h₄⟩
      | 2, _ => ⟨by omega, by omega, by simpa using h₅⟩⟩
  have hblue : ∀ a b, 1 ≤ a → a < b → b ≤ 6 → c a = false → c b = false → False :=
    fun a b h₁ h₂ h₃ h₄ h₅ => h.2 ⟨a, b - a, by omega, fun i hi => match i, hi with
      | 0, _ => ⟨by omega, by omega, by simpa using h₄⟩
      | 1, _ => ⟨by omega, by omega, by rwa [one_mul, Nat.add_sub_cancel' h₂.le]⟩⟩
  cases h₁ : c 1 <;> cases h₂ : c 2 <;> cases h₃ : c 3 <;> cases h₄ : c 4 <;> cases h₅ : c 5 <;>
    cases h₆ : c 6 <;> first
      | exact hred 1 (by omega) (by omega) h₁ h₂ h₃
      | exact hred 4 (by omega) (by omega) h₄ h₅ h₆
      | exact hblue 1 4 (by omega) (by omega) (by omega) h₁ h₄
      | exact hblue 1 5 (by omega) (by omega) (by omega) h₁ h₅
      | exact hblue 1 6 (by omega) (by omega) (by omega) h₁ h₆
      | exact hblue 2 4 (by omega) (by omega) (by omega) h₂ h₄
      | exact hblue 2 5 (by omega) (by omega) (by omega) h₂ h₅
      | exact hblue 2 6 (by omega) (by omega) (by omega) h₂ h₆
      | exact hblue 3 4 (by omega) (by omega) (by omega) h₃ h₄
      | exact hblue 3 5 (by omega) (by omega) (by omega) h₃ h₅
      | exact hblue 3 6 (by omega) (by omega) (by omega) h₃ h₆

example : ¬ ForcesThreeK 5 2 := by
  intro h
  rcases h (fun n => decide (n ≠ 3)) with ⟨a, d, hd, h⟩ | ⟨a, d, hd, h⟩
  · have h₀ := h 0 (by omega)
    have h₁ := h 1 (by omega)
    have h₂ := h 2 (by omega)
    simp only [decide_eq_true_eq] at h₀ h₁ h₂
    omega
  · have h₀ := h 0 (by omega)
    have h₁ := h 1 (by omega)
    simp only [decide_eq_false_iff_not, not_not] at h₀ h₁
    omega

example (A : ℕ) : ∀ᶠ k : ℕ in atTop, ¬ ForcesThreeK (k ^ A) k := by
  obtain ⟨c, hc, h⟩ := exists_eventually_not_forcesThreeK_of_lt_exp_log_sq
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hlog.eventually_gt_atTop (A / c), eventually_gt_atTop 1] with k hk hkA hk₁
  have hlogk : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk₁)
  refine hk _ ?_
  rw [Nat.cast_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ) ^ A), Real.log_pow,
    Real.exp_lt_exp, sq, ← mul_assoc]
  gcongr
  rwa [div_lt_iff₀' hc] at hkA

example : vanDerWaerdenThreeSuperpolynomial := vanDerWaerdenThreeSuperpolynomial_holds

end MathlibExtTest.Combinatorics.VanDerWaerdenThreeKErdosProblem721LowerBound
