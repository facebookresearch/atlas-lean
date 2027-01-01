/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian derivatives, positive Gram forms, and pressure curvature

For distinct real traits `x i` and `A > 0`, the matrix with entries `exp (A * x i * x j)` has
positive quadratic form on nonzero vectors. For any real `A` and `T > 0`, the single-resident
pressure profile with positive weight is strictly concave near zero in the mutant trait,
uniformly over nearby resident traits. If `F(t) + L * t²` is concave on a set containing
`x < z` and `y` outside `[x, z]`, and `F x = F z = 1`, then the secant estimate gives
`1 - F y ≥ L * (y - x) * (y - z)`.
-/

@[expose] public section

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.Fitness

/-- For real `k` and `c`, the derivative of `exp (k * (t - c)²)` at `y` is the function
value there times `2 * k * (y - c)`. -/
theorem gaussianDeriv (k c y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (k * (t - c) ^ 2))
      (Real.exp (k * (y - c) ^ 2) * (2 * k * (y - c))) y := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (k * (t - c) ^ 2))
      (Real.exp (k * (y - c) ^ 2) * (k * (2 * (y - c) ^ 1 * 1))) y :=
    ((((hasDerivAt_id' y).sub_const c).pow 2).const_mul k).exp
  convert h using 1
  ring

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.Fitness

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.GaussianGram

private theorem expGram_series {n : ℕ} (x w : Fin n → ℝ) (A : ℝ) :
    HasSum (fun k : ℕ => (A ^ k / k.factorial) * (∑ i, w i * x i ^ k) ^ 2)
      (∑ i, ∑ j, (w i * w j) * Real.exp (A * x i * x j)) := by
  have h (i j : Fin n) : HasSum
      (fun k : ℕ => w i * w j * ((A * x i * x j) ^ k / k.factorial))
      (w i * w j * Real.exp (A * x i * x j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact HasSum.mul_left (w i * w j) (NormedSpace.expSeries_div_hasSum_exp (A * x i * x j))
  have hs := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => h i j
  convert hs using 1
  funext k
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_pow]
  ring

/-- For `A > 0`, pairwise distinct real `x i` on `Fin n`, and a nonzero real weight vector `w`,
the quadratic form `∑ i, ∑ j, w i * w j * exp (A * x i * x j)` is strictly positive. -/
theorem expGram_pos {n : ℕ} {x w : Fin n → ℝ} {A : ℝ} (hA : 0 < A)
    (hx : Function.Injective x) (hw : w ≠ 0) :
    0 < ∑ i, ∑ j, (w i * w j) * Real.exp (A * x i * x j) := by
  have hmoment : ∃ k : Fin n, (∑ i, w i * x i ^ (k : ℕ)) ≠ 0 := by
    by_contra! hall
    apply hw
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := (Matrix.vandermonde x).transpose)
    · rw [Matrix.det_transpose]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
    · funext k
      simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using hall k
  obtain ⟨k, hk⟩ := hmoment
  have hs := expGram_series x w A
  rw [← hs.tsum_eq]
  apply hs.summable.tsum_pos (fun j => mul_nonneg (div_nonneg (pow_nonneg hA.le j)
    (Nat.cast_nonneg' _)) (sq_nonneg _)) (k : ℕ)
  exact mul_pos (div_pos (pow_pos hA _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (sq_pos_of_ne_zero hk)

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.GaussianGram

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.LocalPressure

/-- Single-resident pressure at `y`: weight `n` times the exponential quadratic with linear
coefficient `A * x`, quadratic coefficient `-T/2`, and constant term `-A * x²/2`. -/
noncomputable def profile (A T n x y : ℝ) : ℝ :=
  n * Real.exp (-A * x ^ 2 / 2 + A * x * y - T * y ^ 2 / 2)

/-- Differentiating in the mutant trait `y` multiplies the pressure by `A * x - T * y`. -/
theorem profile_deriv (A T n x y : ℝ) : HasDerivAt (profile A T n x)
    (profile A T n x y * (A * x - T * y)) y := by
  let P (t : ℝ) := -A * x ^ 2 / 2 + A * x * t - T * t ^ 2 / 2
  have hp : HasDerivAt P (A * x - T * y) y := by
    have h := (((hasDerivAt_id' y).const_mul (A * x)).const_add (-A * x ^ 2 / 2)).sub
      ((((hasDerivAt_id' y).pow 2).const_mul T).div_const 2)
    convert h using 1
    ring
  convert hp.exp.const_mul n using 1
  · rfl
  · change n * Real.exp (P y) * (A * x - T * y) = n * (Real.exp (P y) * (A * x - T * y))
    ring

/-- Differentiating twice in `y` multiplies the pressure by `(A * x - T * y)² - T`. -/
theorem profile_deriv2 (A T n x y : ℝ) :
    deriv (deriv (profile A T n x)) y = profile A T n x y * ((A * x - T * y) ^ 2 - T) := by
  have hfun : deriv (profile A T n x) = fun t => profile A T n x t * (A * x - T * t) :=
    funext fun t => (profile_deriv A T n x t).deriv
  have hlin : HasDerivAt (fun t => A * x - T * t) (-T) y := by
    convert (hasDerivAt_const y (A * x)).sub ((hasDerivAt_id' y).const_mul T) using 1
    ring
  have hd : HasDerivAt (fun t => profile A T n x t * (A * x - T * t)) _ y :=
    (profile_deriv A T n x y).mul hlin
  rw [hfun, hd.deriv]
  ring

/-- For real `A` and `T > 0`, one `δ > 0` works for every resident `|x| ≤ δ` and weight `n > 0`:
`profile A T n x` is strictly concave in the mutant trait on `[-δ, δ]`. -/
theorem local_profile_concave (A T : ℝ) (hT : 0 < T) : ∃ δ > 0,
    ∀ x ∈ Set.Icc (-δ) δ, ∀ n > 0, StrictConcaveOn ℝ (Set.Icc (-δ) δ) (profile A T n x) := by
  have hcont : Continuous (fun z : ℝ × ℝ => (A * z.1 - T * z.2) ^ 2) := by fun_prop
  have hat : (fun z : ℝ × ℝ => (A * z.1 - T * z.2) ^ 2) (0, 0) < T := by simpa using hT
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually_lt_const
      hat)
  refine ⟨r / 2, half_pos hr, fun x hx n hn => ?_⟩
  apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _)
  · unfold profile
    fun_prop
  · intro y hy
    change deriv (deriv (profile A T n x)) y < 0
    rw [profile_deriv2]
    apply mul_neg_of_pos_of_neg (mul_pos hn (Real.exp_pos _))
    apply sub_neg.mpr
    apply hnear (y := (x, y))
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
    exact ⟨(abs_le.mpr hx).trans_lt (half_lt_self hr), (abs_le.mpr hy).trans_lt (half_lt_self hr)⟩

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.LocalPressure

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.OutwardInvasion
open Set

/-- If `F(t) + L * t²` is concave on `S` and `F x = F z = 1` at `x < z` in `S`, then
`1 - F y ≥ L * (y - x) * (y - z)` for every `y ∈ S` strictly outside `[x, z]`. -/
theorem outside_secant {F : ℝ → ℝ} {S : Set ℝ} {x z y L : ℝ}
    (hx : x ∈ S) (hz : z ∈ S) (hy : y ∈ S) (h : x < z) (fx : F x = 1) (fz : F z = 1)
    (hc : ConcaveOn ℝ S (fun t => F t + L * t ^ 2)) (hout : y < x ∨ z < y) :
    L * (y - x) * (y - z) ≤ 1 - F y := by
  have hs : ((F z + L * z ^ 2) - (F x + L * x ^ 2)) / (z - x) = L * (z + x) := by
    rw [fx, fz, div_eq_iff (sub_ne_zero.mpr h.ne')]
    ring
  rcases hout with hl | hr
  · have hsl := hc.slope_anti_adjacent hy hz hl h
    rw [hs, le_div_iff₀ (sub_pos.mpr hl), fx] at hsl
    linarith only [hsl]
  · have hsl := hc.slope_anti_adjacent hx hy h hr
    rw [hs, div_le_iff₀ (sub_pos.mpr hr), fz] at hsl
    linarith only [hsl]

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.OutwardInvasion
