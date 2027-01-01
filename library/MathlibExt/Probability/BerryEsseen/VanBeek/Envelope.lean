/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.Frequency
public import MathlibExt.Probability.BerryEsseen.VanBeek.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An envelope for the normalized sum

For standardized input of third absolute moment `β` and a positive
sample size `n`, write `δ = β/√n`. At frequency `t = 5s/(2δ)` with
`0 < s < 1` the input frequency `u = t/√n` has `βu = 5s/2`.
For `0 < δ ≤ 7/10` at least three samples are present. At least a
fraction `max (2/3) (1 - δ²)` of the exponent in the modulus bound
survives in the difference of powers. We retain the smaller of this
bound with the Taylor factor and the direct sum of the two moduli.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory BerryEsseenModel
open scoped Real

/-- Half the square of the frequency `5s/(2δ)`. -/
def exponent (δ s : ℝ) : ℝ := 25 * s ^ 2 / (8 * δ ^ 2)

/-- The lower bound on the fraction of the exponent remaining after
removing one factor, used for `0 < δ ≤ 7/10`. -/
def fraction (δ : ℝ) : ℝ := max (2 / 3) (1 - δ ^ 2)

/-- The Taylor estimate for the error divided by `δs`, used for
`0 < s < 1` and `0 < δ ≤ 7/10`. -/
def taylorBound (δ s : ℝ) : ℝ :=
  (125 / 8) * s ^ 2 * (1 / 6 + 5 * s / 16) *
    Real.exp (-(fraction δ * (exponent δ s * (1 - s)))) / δ ^ 3

/-- The sum of modulus estimates divided by `δs`, used for
`0 < s < 1` and `0 < δ ≤ 7/10`. -/
def modulusBound (δ s : ℝ) : ℝ :=
  (Real.exp (-(exponent δ s * (1 - s))) + Real.exp (-(exponent δ s))) / (s * δ)

/-- The kernel times the smaller of the two estimates for the scaled
characteristic function error. -/
def envelope (δ s : ℝ) : ℝ := kernel s * min (taylorBound δ s) (modulusBound δ s)

private theorem exponent_eq (δ s : ℝ) : exponent δ s = (5 / (2 * δ) * s) ^ 2 / 2 := by
  unfold exponent
  ring

private theorem exp_power {n : ℕ+} {u t : ℝ} (hu : u = t / √(n.val : ℝ)) (s : ℝ) :
    Real.exp (-(u ^ 2) * (1 - s) / 2) ^ n.val = Real.exp (-(t ^ 2 / 2 * (1 - s))) := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.property
  rw [← Real.exp_nat_mul, hu, div_pow, Real.sq_sqrt hn.le]
  congr 1
  field_simp

private theorem fraction_le {n : ℕ+} {δ β : ℝ} (hb : 1 ≤ β)
    (hd : δ = β / √(n.val : ℝ)) (hd' : δ ≤ 7 / 10) :
    fraction δ ≤ ((n.val : ℝ) - 1) / n.val := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.property
  have hp : 0 < β := by linarith
  have h₀ : 0 < δ := hd ▸ by positivity
  have he : δ ^ 2 * n.val = β ^ 2 := by
    rw [hd, div_pow, Real.sq_sqrt hn.le, div_mul_cancel₀ _ hn.ne']
  have hn₃ : 3 ≤ n.val := by
    by_contra! h
    have h₂ : (n.val : ℝ) ≤ 2 := by exact_mod_cast (show n.val ≤ 2 by omega)
    nlinarith [mul_le_mul (pow_le_pow_left₀ h₀.le hd' 2) h₂ hn.le (by norm_num)]
  have h₃ : (3 : ℝ) ≤ n.val := by exact_mod_cast hn₃
  rw [fraction, le_div_iff₀ hn, max_mul_of_nonneg _ _ hn.le]
  exact max_le (by linarith) (by nlinarith)

private theorem exp_power_le {n : ℕ+} {δ t u s : ℝ} (hu : u = t / √(n.val : ℝ))
    (hr : fraction δ ≤ ((n.val : ℝ) - 1) / n.val) (hs : s ≤ 1) :
    Real.exp (-(u ^ 2) * (1 - s) / 2) ^ (n.val - 1) ≤
      Real.exp (-(fraction δ * (t ^ 2 / 2 * (1 - s)))) := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.property
  rw [← Real.exp_nat_mul, Real.exp_le_exp,
    Nat.cast_sub (show 1 ≤ n.val from n.property), Nat.cast_one,
    hu, div_pow, Real.sq_sqrt hn.le]
  have hp : 0 ≤ t ^ 2 / 2 * (1 - s) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hs)
  convert neg_le_neg (mul_le_mul_of_nonneg_right hr hp) using 1
  ring

private theorem power_factor {n : ℕ+} {β δ t u s : ℝ} (hb : 1 ≤ β)
    (hd : δ = β / √(n.val : ℝ)) (hu : u = t / √(n.val : ℝ))
    (ht : 0 ≤ t) (he : β * u = 5 * s / 2) :
    n.val * (|u| ^ 3 / 6 * β + u ^ 4 / 8) ≤ δ * t ^ 3 * (1 / 6 + 5 * s / 16) := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.property
  have hu₀ : 0 ≤ u := by rw [hu]; positivity
  have hb' : 1 ≤ β ^ 2 := by nlinarith
  have hi : u ≤ β * (5 * s / 2) := by
    rw [← he]
    nlinarith [mul_le_mul_of_nonneg_right hb' hu₀]
  have ha : n.val * u ^ 3 * β = δ * t ^ 3 := by
    rw [hu, hd]
    have hsq := Real.sq_sqrt hn.le
    have hpos : 0 < √(n.val : ℝ) := by positivity
    field_simp
    rw [hsq, mul_comm]
  rw [← ha, abs_of_nonneg hu₀]
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ n.val * u ^ 3 by positivity)]

/-- For standardized input, positive sample size `n` and
`δ = β/√n ≤ 7/10`, the kernel times the characteristic function error
of the normalized sum at `5s/(2δ)`, divided by `sδ`, is at most the
envelope at every `0 < s < 1`. -/
theorem scaled_error_le {μ : Measure ℝ} (h : IsStandardizedLaw μ)
    {n : ℕ+} {δ s : ℝ} (hd : δ = thirdMoment μ / √(n.val : ℝ))
    (hd' : δ ≤ 7 / 10) (hs : 0 < s) (hs' : s < 1) :
    kernel s * (charError (normalizedLaw μ n) (5 / (2 * δ) * s) / (s * δ)) ≤
      envelope δ s := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.property
  have hb := third_moment_ge_one h
  have hp := thirdMoment_positive h
  have hd₀ : 0 < δ := by rw [hd]; positivity
  let t := 5 / (2 * δ) * s
  let u := t / √(n.val : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have he : thirdMoment μ * u = 5 * s / 2 := by
    unfold u t
    rw [hd]
    field_simp
  let c := Real.exp (-(u ^ 2) * (1 - s) / 2)
  have ha : ‖charFun μ u‖ ≤ c := char_decay h hu he
  have hg : ‖charFun (gaussianReal 0 1) u‖ ≤ c := by
    rw [norm_char_gaussian]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sq_nonneg u) hs.le])
  have hu' : u = t / √(n.val : ℝ) := rfl
  rw [envelope]
  apply mul_le_mul_of_nonneg_left _ (kernel_nonneg _)
  apply le_min
  · have hfac := power_factor hb hd hu' ht.le he
    have hc : 0 < c := Real.exp_pos _
    have hpow := exp_power_le hu' (fraction_le hb hd hd') hs'.le
    calc
      _ ≤ n.val * c ^ (n.val - 1) * (|u| ^ 3 / 6 * thirdMoment μ + u ^ 4 / 8) / (s * δ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (char_error_pow h hu' ha hg).trans
          (mul_le_mul_of_nonneg_left (char_error_le h u) (by positivity))
      _ = n.val * (|u| ^ 3 / 6 * thirdMoment μ + u ^ 4 / 8) * c ^ (n.val - 1) / (s * δ) := by
        ring
      _ ≤ δ * t ^ 3 * (1 / 6 + 5 * s / 16) *
          Real.exp (-(fraction δ * (t ^ 2 / 2 * (1 - s)))) / (s * δ) := by
        gcongr
      _ = taylorBound δ s := by
        rw [taylorBound, exponent_eq]
        unfold t
        field_simp
        ring
  rw [modulusBound, exponent_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold charError
  apply norm_sub_le_of_le
  · rw [char_sum h, norm_pow, ← exp_power hu']
    exact pow_le_pow_left₀ (norm_nonneg _) ha _
  rw [norm_char_gaussian, neg_div]

end BerryEsseen.VanBeek
