/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SeriesProduct
import Mathlib.Tactic.Positivity

/-!
# Cutting off factors of a Dirichlet convolution

If `f` and `g` vanish above `Y` and `Z` respectively, with `Z > 0` and `YZ ≤ X`, the
Dirichlet sum of their convolution through `X` factors into their sums through `Y`
and `Z`. Separately, for `s ≥ 0` and prefix sums of `g` bounded in absolute value by
`Q`, cutting `g` at `Y` changes the sum through `X` by at most `2Q (Y+1)^(-s)` times
the mass of `f` at `s` through `X`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset Real ArithmeticFunction

variable (f g : ArithmeticFunction ℝ) (s : ℝ) (X Y : ℕ)

/-- The sequence obtained by setting `f` to zero above `Y`. -/
noncomputable def cut (f : ArithmeticFunction ℝ) (Y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≤ Y then f m else 0, by simp⟩

/-- The cut sequence vanishes strictly above its cutoff. -/
theorem cut_zero {m Y : ℕ} (hm : Y < m) : cut f Y m = 0 := by simp [cut, hm.not_ge]

/-- Cutting a sequence at `Y` replaces the upper limit `X` of a Dirichlet sum
by the smaller of `X` and `Y`. -/
theorem series_cut : series (cut f Y) s X = series f s (min X Y) := by
  have h : {i ∈ Icc 1 X | i ≤ Y} = Icc 1 (min X Y) := by
    ext
    simp [and_assoc]
  unfold series
  rw [← h, sum_filter]
  simp [cut, ite_mul]

/-- The cut does not increase the mass at any exponent or cutoff. -/
theorem mass_cut : mass (cut f Y) s X ≤ mass f s X := by
  unfold mass series
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases hd : d ≤ Y <;> simp [cut, hd, abs_nonneg]

variable {f g X Y} {Z : ℕ}

/-- If `f` and `g` vanish above `Y` and `Z` respectively, their convolution
vanishes above `Y Z`. -/
theorem mul_zero_above (hf : ∀ ⦃m⦄, Y < m → f m = 0) (hg : ∀ ⦃m⦄, Z < m → g m = 0)
    {m : ℕ} (hm : Y * Z < m) : (f * g) m = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun z hz => ?_
  by_cases h : Y < z.1
  · rw [hf h, zero_mul]
  have h' : Z < z.2 := by
    by_contra! he
    exact hm.not_ge ((Nat.mem_divisorsAntidiagonal.mp hz).1 ▸ Nat.mul_le_mul (le_of_not_gt h) he)
  rw [hg h', mul_zero]

/-- A Dirichlet sum is constant above the support bound. -/
theorem series_stable (hf : ∀ ⦃m⦄, Y < m → f m = 0) (h : Y ≤ X) :
    series f s X = series f s Y := by
  symm
  refine sum_subset (Icc_subset_Icc_right h) fun i hi hi' => ?_
  have h' : Y < i := by simp at hi hi'; omega
  rw [hf h', zero_mul]

/-- The convolution sum factors exactly if `f` and `g` vanish above `Y` and `Z`
respectively and `X ≥ Y Z`, with `Z` positive. -/
theorem series_mul_exact (hf : ∀ ⦃m⦄, Y < m → f m = 0) (hg : ∀ ⦃m⦄, Z < m → g m = 0)
    (hz : 0 < Z) (h : Y * Z ≤ X) :
    series (f * g : ArithmeticFunction ℝ) s X = series f s Y * series g s Z := by
  have h' : Y ≤ X := (Nat.le_mul_of_pos_right _ hz).trans h
  rw [series_mul, ← series_stable s hf h', series, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  by_cases hy : Y < d
  · rw [hf hy, zero_mul, zero_mul, zero_mul]
  have he : Z ≤ X / d := (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mpr
    (by rw [mul_comm]; exact (Nat.mul_le_mul_right _ (le_of_not_gt hy)).trans h)
  rw [series_stable s hg he]

/-- If `g` has prefix sums bounded by `Q`, truncating it above `Y` in the
convolution with `f` costs at most `2Q (Y+1)^(-s)` times the mass of `f`
through `X`, for `s ≥ 0`. -/
theorem cut_error (f : ArithmeticFunction ℝ) {Q s : ℝ} (hg : BoundedSums g Q)
    (hs : 0 ≤ s) (X Y : ℕ) :
    |series (f * g : ArithmeticFunction ℝ) s X - series (f * cut g Y : ArithmeticFunction ℝ) s X| ≤
      mass f s X * (2 * Q * ((Y+1 : ℕ) : ℝ) ^ (-s)) := by
  rw [← series_sub, ← mul_sub]
  refine series_mul_bound _ _ _ _ fun d _ => ?_
  rw [series_sub, series_cut]
  rcases le_total Y (X / d) with h | h
  · rw [min_eq_right h]
    exact hg.tail hs h
  · have hq := (abs_nonneg _).trans (hg 0)
    rw [min_eq_left h, sub_self, abs_zero]
    positivity

end MathlibExt.NumberTheory.BoundedTernary
