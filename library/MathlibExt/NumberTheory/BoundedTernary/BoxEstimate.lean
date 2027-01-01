/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.MainTerm
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Truncating three convolution factors

For `0 ≤ s < 1`, take `Y ≥ 1` and `Y⁴ ≤ X`. Convolve the constant sequence with
three factors whose prefix sums have absolute value at most `Q ≥ 1`. Suppose all four
masses at `s` through `X` are at most `B` and the convolution sum there is at least
one. Cutting the three factors successively at `Y` costs at most `6 Q B³ Y^(-s)`
in total and leaves a product to which the two-term estimate applies.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset Real ArithmeticFunction

variable {s Q B : ℝ} {X Y : ℕ} {f g h : ArithmeticFunction ℝ}

private lemma mass_three (hf : mass f s X ≤ B) (hg : mass g s X ≤ B)
    (hh : mass h s X ≤ B) : mass (f * g * h) s X ≤ B ^ 3 := by
  have hb := (mass_nonneg f s X).trans hf
  rw [pow_succ, sq]
  exact (mass_mul _ _ _ _).trans (mul_le_mul
    ((mass_mul _ _ _ _).trans (mul_le_mul hf hg (mass_nonneg _ _ _) hb))
    hh (mass_nonneg _ _ _) (by positivity))

private lemma replace_one (f : ArithmeticFunction ℝ) (hs : 0 ≤ s) (hg : BoundedSums g Q)
    (hf : mass f s X ≤ B ^ 3) (Y : ℕ) (hy : 0 < Y) :
    |series (f * g : ArithmeticFunction ℝ) s X - series (f * cut g Y : ArithmeticFunction ℝ) s X| ≤
      B ^ 3 * (2 * Q * (Y : ℝ) ^ (-s)) := by
  have hq := (abs_nonneg _).trans (hg 0)
  have hb := (mass_nonneg f s X).trans hf
  refine (cut_error f hg hs X Y).trans (mul_le_mul hf ?_ (by positivity) hb)
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity)
    (by gcongr; omega) (neg_nonpos.mpr hs)) (by positivity)

private lemma replace_three (hs : 0 ≤ s) (hy : 0 < Y)
    (hf : BoundedSums f Q) (hg : BoundedSums g Q) (hh : BoundedSums h Q)
    (mf : mass f s X ≤ B) (mg : mass g s X ≤ B) (mh : mass h s X ≤ B)
    (mz : mass (↑zeta : ArithmeticFunction ℝ) s X ≤ B) :
    |series (↑zeta * f * g * h : ArithmeticFunction ℝ) s X -
      series (cut f Y * cut g Y * cut h Y * ↑zeta : ArithmeticFunction ℝ) s X| ≤
        6 * Q * B ^ 3 * (Y : ℝ) ^ (-s) := by
  let z : ArithmeticFunction ℝ := ↑zeta
  have mf' := (mass_cut f s X Y).trans mf
  have mg' := (mass_cut g s X Y).trans mg
  have a := replace_one (z * g * h) hs hf (mass_three mz mg mh) Y hy
  have b := replace_one (z * cut f Y * h) hs hg (mass_three mz mf' mh) Y hy
  have c := replace_one (z * cut f Y * cut g Y) hs hh (mass_three mz mf' mg') Y hy
  rw [show z * g * h * f = z * f * g * h by ac_rfl,
    show z * g * h * cut f Y = z * cut f Y * h * g by ac_rfl] at a
  rw [show z * cut f Y * h * cut g Y = z * cut f Y * cut g Y * h by ac_rfl] at b
  rw [show z * cut f Y * cut g Y * cut h Y = cut f Y * cut g Y * cut h Y * z by ac_rfl] at c
  exact ((abs_sub_le _ _ _).trans (add_le_add a ((abs_sub_le _ _ _).trans
    (add_le_add b c)))).trans_eq (by ring)

private lemma product_cut (f g h : ArithmeticFunction ℝ) (s : ℝ) (hy : 0 < Y)
    (hx : Y * Y * Y ≤ X) :
    series (cut f Y * cut g Y * cut h Y : ArithmeticFunction ℝ) s X =
      series f s Y * series g s Y * series h s Y := by
  rw [series_mul_exact s (fun _ h₀ => mul_zero_above (fun _ h => cut_zero f h)
      (fun _ h => cut_zero g h) h₀)
      (fun _ h' => cut_zero h h') hy hx,
    series_mul_exact s (fun _ h => cut_zero f h) (fun _ h => cut_zero g h) hy le_rfl,
    series_cut, series_cut, series_cut, min_self]

/-- Suppose three real sequences `f,g,h` have prefix sums bounded in absolute
value by `Q ≥ 1`. Let `B` bound their masses and the mass of the constant sequence
at exponent `0 ≤ s < 1` through `X`, with `1 ≤ Y` and `Y⁴ ≤ X`. If their convolution
with the constant sequence has Dirichlet sum at least one at `s` through `X`,
then `1-s` is at most the two main terms formed from the three sums through
`Y`, plus `7 Q B³ Y^(-s)`. -/
public theorem box_estimate (hs : 0 ≤ s) (hu : s < 1) (hy : 0 < Y) (hx : Y ^ 4 ≤ X)
    (hq : 1 ≤ Q) (hf : BoundedSums f Q) (hg : BoundedSums g Q) (hh : BoundedSums h Q)
    (mf : mass f s X ≤ B) (mg : mass g s X ≤ B) (mh : mass h s X ≤ B)
    (mz : mass (↑zeta : ArithmeticFunction ℝ) s X ≤ B)
    (hl : 1 ≤ series (↑zeta * f * g * h : ArithmeticFunction ℝ) s X) :
    1-s ≤ (X : ℝ) ^ (1-s) * (series f 1 Y * series g 1 Y * series h 1 Y) +
      discrepancy s X * (series f s Y * series g s Y * series h s Y) +
      7 * Q * B ^ 3 * (Y : ℝ) ^ (-s) := by
  have he := (le_abs_self _).trans (replace_three hs hy hf hg hh mf mg mh mz)
  let F := cut f Y * cut g Y * cut h Y
  have hz : ∀ ⦃m⦄, Y * Y * Y < m → F m = 0 :=
    fun _ h₁ => mul_zero_above (fun _ h₀ => mul_zero_above (fun _ h => cut_zero f h)
      (fun _ h => cut_zero g h) h₀)
      (fun _ h' => cut_zero h h') h₁
  have hm := (le_abs_self _).trans (main_term F hs hu hz hy (X := X)
    (by convert hx using 1; ring))
  have hm' : Y * Y * Y ≤ X := by
    simpa [pow_succ] using (pow_le_pow_right₀ hy (show 3 ≤ 4 by decide)).trans hx
  unfold F at hm
  rw [product_cut _ _ _ _ hy hm', product_cut _ _ _ _ hy hm'] at hm
  have hm₁ := mass_three ((mass_cut f s X Y).trans mf) ((mass_cut g s X Y).trans mg)
    ((mass_cut h s X Y).trans mh)
  have hb := (mass_nonneg f s X).trans mf
  have h₁ := mul_le_mul_of_nonneg_right hm₁ (by positivity : 0 ≤ (Y : ℝ) ^ (-s))
  have h₂ := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ B ^ 3 * (Y : ℝ) ^ (-s))
  have h₃ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp he) (sub_nonneg.mpr hu.le)
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu.le),
    show 0 ≤ s * Q * B ^ 3 * (Y : ℝ) ^ (-s) by positivity]

end MathlibExt.NumberTheory.BoundedTernary
