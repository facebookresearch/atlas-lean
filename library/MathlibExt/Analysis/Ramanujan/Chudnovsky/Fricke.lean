/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Series
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.KleinJ
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fricke's identity: the hypergeometric series of `1/j` is `E₄^{1/2}`

For `Im z ≥ 2` (so `|j(z)| > 1728`), `F(1/j(z))² = E₄(z)` with `F = chudnovskyF`
(`₃F₂(1/6, 1/2, 5/6; 1, 1; 1728 w)`).

## Proof

* `F` satisfies the hypergeometric equation `θ³F = 1728 w (θ + 1/6)(θ + 1/2)(θ + 5/6) F`,
  `θ = w d/dw`, read off from the ratio of consecutive coefficients.
* `w = 1/j` has `w' = 2πi w E₆/E₄`, so `G(z) = F(1/j(z))` satisfies a third-order linear
  equation in `z`, whose solutions are `E₄^{1/2}·(a + b z + c z²)`. Without square roots: with
  `ℓ = E₄'/(2E₄)`, `φ₁ = G' - ℓ G` and `φ₂ = φ₁' - ℓ φ₁`, Ramanujan's formulas for `E₂, E₄, E₆`
  give `φ₂' = ℓ φ₂`.
* All these functions are invariant under `z ↦ z + 1`. If `φ₂ ≠ 0`, then `φ₂²/E₄` is a nonzero
  constant and `φ₁/φ₂ - z` is constant, which is not periodic; so `φ₂ = 0`, and likewise
  `φ₁ = 0`. Hence `G²/E₄` is constant, and it tends to `1` at the cusp.
* The bound `|j| > 1728` on `Im z > 3/2` comes from the `q`-expansions of `E₄` and `E₆`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex Filter
open scoped Real Topology

noncomputable section

/-! ### Weighted Chudnovsky series and the hypergeometric equation -/

-- `S k w = ∑ nᵏ cₙ wⁿ`, so `S 0 = F` and `S (k + 1) = θ (S k)` with `θ = w d/dw`.
private def S (k : ℕ) (w : ℂ) : ℂ := ∑' n : ℕ, (n : ℂ) ^ k * chudnovskyCoeff n * w ^ n

private lemma norm_Sterm_le (k n : ℕ) (w : ℂ) :
    ‖(n : ℂ) ^ k * chudnovskyCoeff n * w ^ n‖ ≤ (n : ℝ) ^ k * (1728 * ‖w‖) ^ n := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    mul_pow, ← mul_assoc]
  gcongr
  exact_mod_cast chudnovskyCoeff_le n

private lemma one728_lt_one {w : ℂ} (hw : ‖w‖ < 1728⁻¹) : ‖(1728 * ‖w‖ : ℝ)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : (1728 : ℝ)⁻¹ = 1 / 1728 := by norm_num
  linarith

private lemma hasSum_S (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1728⁻¹) :
    HasSum (fun n : ℕ => (n : ℂ) ^ k * chudnovskyCoeff n * w ^ n) (S k w) :=
  (Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one k (one728_lt_one hw))
    (fun n => norm_Sterm_le k n w)).hasSum

private lemma S_zero (w : ℂ) : S 0 w = chudnovskyF w := by
  simp only [S, pow_zero, one_mul, chudnovskyF]

-- The termwise derivative `nᵏ cₙ n y^(n-1)` is bounded on `‖y‖ < r` by a summable majorant.
private lemma norm_dSterm_le (k : ℕ) {r : ℝ} (hr : 0 < r) {y : ℂ} (hy : ‖y‖ < r) (n : ℕ) :
    ‖(n : ℂ) ^ k * chudnovskyCoeff n * ((n : ℂ) * y ^ (n - 1))‖ ≤
      r⁻¹ * ((n : ℝ) ^ (k + 1) * (1728 * r) ^ n) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Nat.add_sub_cancel]
    have hc : (chudnovskyCoeff (m + 1) : ℝ) ≤ 1728 ^ (m + 1) := by
      exact_mod_cast chudnovskyCoeff_le _
    calc ((m + 1 : ℕ) : ℝ) ^ k * (chudnovskyCoeff (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * ‖y‖ ^ m)
        ≤ ((m + 1 : ℕ) : ℝ) ^ k * 1728 ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * r ^ m) := by gcongr
      _ = _ := by field_simp; ring

private lemma hasDerivAt_S (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1728⁻¹) :
    HasDerivAt (S k) (∑' n : ℕ, (n : ℂ) ^ k * chudnovskyCoeff n * ((n : ℂ) * w ^ (n - 1))) w ∧
      w * ∑' n : ℕ, (n : ℂ) ^ k * chudnovskyCoeff n * ((n : ℂ) * w ^ (n - 1)) = S (k + 1) w := by
  obtain ⟨r, hwr, hr⟩ : ∃ r : ℝ, ‖w‖ < r ∧ r < 1728⁻¹ :=
    ⟨(‖w‖ + 1728⁻¹) / 2, by linarith, by linarith⟩
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hwr
  have hr1 : ‖(1728 * r : ℝ)‖ < 1 := by
    have h : (1728 : ℝ)⁻¹ = 1 / 1728 := by norm_num
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hu : Summable fun n : ℕ => r⁻¹ * ((n : ℝ) ^ (k + 1) * (1728 * r) ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one (k + 1) hr1).mul_left _
  have hwball : w ∈ Metric.ball (0 : ℂ) r := by simpa using hwr
  refine ⟨hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (fun n y _ => (hasDerivAt_pow n y).const_mul _)
    (fun n y hy => norm_dSterm_le k hr0 (by simpa using hy) n) hwball
    (hasSum_S k hw).summable hwball, ?_⟩
  rw [← tsum_mul_left, S]
  refine tsum_congr fun n => ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

-- The hypergeometric equation in Euler form: `θ³F = 1728 w (θ + 1/6)(θ + 1/2)(θ + 5/6) F`.
private lemma S_three_eq {w : ℂ} (hw : ‖w‖ < 1728⁻¹) :
    S 3 w = 1728 * w * (S 3 w + 3 / 2 * S 2 w + 23 / 36 * S 1 w + 5 / 72 * S 0 w) := by
  have h3 := hasSum_S 3 hw
  have hR := ((((hasSum_S 3 hw).add ((hasSum_S 2 hw).mul_left (3 / 2))).add
    ((hasSum_S 1 hw).mul_left (23 / 36))).add ((hasSum_S 0 hw).mul_left (5 / 72))).mul_left
    (1728 * w)
  rw [← hasSum_nat_add_iff' 1] at h3
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, sub_zero] at h3
  refine h3.unique (hR.congr_fun fun n => ?_)
  have hc : (chudnovskyCoeff (n + 1) : ℂ) * ((n : ℂ) + 1) ^ 3 =
      8 * (6 * n + 1) * (6 * n + 3) * (6 * n + 5) * chudnovskyCoeff n := by
    exact_mod_cast chudnovskyCoeff_succ_mul n
  push_cast
  linear_combination (w ^ (n + 1)) * hc

/-! ### The hypergeometric function of `1/j` -/

-- `1/j`, the weighted series along it, and the logarithmic derivative of `E₄^{1/2}`.
private def wj (z : ℂ) : ℂ := (kleinJ z)⁻¹

private def T (k : ℕ) (z : ℂ) : ℂ := S k (wj z)

private def ell (z : ℂ) : ℂ := 2 * π * I * (E2c z * E4c z - E6c z) / (6 * E4c z)

-- With `u = E₄^{1/2}` and `G = T 0`: `φ₁ = u (G/u)'` and `φ₂ = u (G/u)''`.
private def φ₁ (z : ℂ) : ℂ := 2 * π * I * (E6c z / E4c z) * T 1 z - ell z * T 0 z

private def φ₂ (z : ℂ) : ℂ :=
  (2 * π * I) ^ 2 / (72 * E4c z ^ 2) *
    (T 0 z * (E2c z ^ 2 * E4c z ^ 2 - 2 * E2c z * E4c z * E6c z - 5 * E4c z ^ 3 +
        6 * E6c z ^ 2) -
      12 * T 1 z * (E2c z * E4c z * E6c z + 3 * E4c z ^ 3 - 4 * E6c z ^ 2) +
      72 * E6c z ^ 2 * T 2 z)

private lemma kleinJ_ne_zero {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) : kleinJ z ≠ 0 :=
  div_ne_zero (pow_ne_zero 3 h4) (Deltac_ne_zero hz)

private lemma hasDerivAt_wj {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) :
    HasDerivAt wj (2 * π * I * wj z * E6c z / E4c z) z := by
  have hj := kleinJ_ne_zero hz h4
  refine ((hasDerivAt_kleinJ hz h4).inv hj).congr_deriv ?_
  rw [wj]
  field_simp

private lemma hasDerivAt_T (k : ℕ) {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0)
    (hw : ‖wj z‖ < 1728⁻¹) :
    HasDerivAt (T k) (2 * π * I * (E6c z / E4c z) * T (k + 1) z) z := by
  obtain ⟨hd, hm⟩ := hasDerivAt_S k hw
  refine (hd.comp z (hasDerivAt_wj hz h4)).congr_deriv ?_
  rw [T, ← hm]
  ring

private lemma one728_wj {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) :
    1728 * wj z = (E4c z ^ 3 - E6c z ^ 2) / E4c z ^ 3 := by
  have hD := E6c_sq hz
  have hΔ := Deltac_ne_zero hz
  simp only [wj, kleinJ, inv_div]
  field_simp
  linear_combination hD

private lemma hasDerivAt_ell {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) :
    HasDerivAt ell (2 * π * I * ((2 * π * I / 12 * (E2c z ^ 2 - E4c z) * E4c z +
      E2c z * (2 * π * I / 3 * (E2c z * E4c z - E6c z)) -
      2 * π * I / 2 * (E2c z * E6c z - E4c z ^ 2)) * (6 * E4c z) -
      (E2c z * E4c z - E6c z) * (6 * (2 * π * I / 3 * (E2c z * E4c z - E6c z)))) /
      (6 * E4c z) ^ 2) z := by
  have h := ((((hasDerivAt_E2c hz).fun_mul (hasDerivAt_E4c hz)).fun_sub
    (hasDerivAt_E6c hz)).fun_div ((hasDerivAt_E4c hz).const_mul 6) (by simpa using h4)).const_mul
    (2 * π * I)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · ring
  · simp only [ell]; ring

private lemma hasDerivAt_T0 {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) (hw : ‖wj z‖ < 1728⁻¹) :
    HasDerivAt (T 0) (φ₁ z + ell z * T 0 z) z := by
  refine (hasDerivAt_T 0 hz h4 hw).congr_deriv ?_
  rw [φ₁]
  ring

private lemma hasDerivAt_φ₁ {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) (hw : ‖wj z‖ < 1728⁻¹) :
    HasDerivAt φ₁ (φ₂ z + ell z * φ₁ z) z := by
  have h := ((((hasDerivAt_E6c hz).fun_div (hasDerivAt_E4c hz) h4).const_mul
    (2 * π * I)).fun_mul (hasDerivAt_T 1 hz h4 hw)).fun_sub
    ((hasDerivAt_ell hz h4).fun_mul (hasDerivAt_T 0 hz h4 hw))
  refine h.congr_deriv ?_
  simp only [φ₁, φ₂, ell]
  field_simp
  ring

private lemma hasDerivAt_φ₂ {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) (hw : ‖wj z‖ < 1728⁻¹) :
    HasDerivAt φ₂ (ell z * φ₂ z) z := by
  have e2 := hasDerivAt_E2c hz
  have e4 := hasDerivAt_E4c hz
  have e6 := hasDerivAt_E6c hz
  have t0 := hasDerivAt_T 0 hz h4 hw
  have t1 := hasDerivAt_T 1 hz h4 hw
  have t2 := hasDerivAt_T 2 hz h4 hw
  have hA := ((((e2.fun_mul e2).fun_mul (e4.fun_mul e4)).fun_sub
    (((e2.const_mul 2).fun_mul e4).fun_mul e6)).fun_sub
    (((e4.fun_mul e4).fun_mul e4).const_mul 5)).fun_add ((e6.fun_mul e6).const_mul 6)
  have hB := (((e2.fun_mul e4).fun_mul e6).fun_add
    (((e4.fun_mul e4).fun_mul e4).const_mul 3)).fun_sub ((e6.fun_mul e6).const_mul 4)
  have hP := ((t0.fun_mul hA).fun_sub ((t1.const_mul 12).fun_mul hB)).fun_add
    (((e6.fun_mul e6).const_mul 72).fun_mul t2)
  have hQ : 72 * (E4c z * E4c z) ≠ 0 := by simpa using h4
  have h := (hP.fun_div ((e4.fun_mul e4).const_mul 72) hQ).const_mul ((2 * π * I) ^ 2)
  -- the relation `E₆² θ³F = (E₄³ - E₆²)(3/2 θ²F + 23/36 θF + 5/72 F)` at `w = 1/j`
  have hrel : E6c z ^ 2 * T 3 z = (E4c z ^ 3 - E6c z ^ 2) *
      (3 / 2 * T 2 z + 23 / 36 * T 1 z + 5 / 72 * T 0 z) := by
    have h3 := S_three_eq hw
    have hx := one728_wj hz h4
    simp only [T]
    rw [hx] at h3
    have h3' : E4c z ^ 3 * S 3 (wj z) = (E4c z ^ 3 - E6c z ^ 2) * (S 3 (wj z) +
        3 / 2 * S 2 (wj z) + 23 / 36 * S 1 (wj z) + 5 / 72 * S 0 (wj z)) := by
      conv_lhs => rw [h3]
      field_simp
    linear_combination h3'
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · have hrel' : E6c z ^ 2 * T (2 + 1) z = (E4c z ^ 3 - E6c z ^ 2) *
        (3 / 2 * T 2 z + 23 / 36 * T 1 z + 5 / 72 * T 0 z) := hrel
    rw [← sub_eq_zero]
    calc _ = (2 * π * I) ^ 3 * E6c z / E4c z ^ 3 * (E6c z ^ 2 * T (2 + 1) z -
          (E4c z ^ 3 - E6c z ^ 2) * (3 / 2 * T 2 z + 23 / 36 * T 1 z + 5 / 72 * T 0 z)) := by
          simp only [φ₂, ell]
          field_simp
          ring
      _ = 0 := by rw [hrel', sub_self, mul_zero]
  · simp only [φ₂]
    field_simp

/-! ### Bounds near the cusp -/

-- `n + 1 ≤ 2 ^ n`, so `(n + 1) ^ (k + 1) ≤ (2 ^ (k + 1)) ^ n`.
private lemma succ_pow_le (k m : ℕ) : ((m : ℝ) + 1) ^ (k + 1) ≤ ((2 : ℝ) ^ (k + 1)) ^ m := by
  rw [← pow_mul, mul_comm, pow_mul]
  gcongr
  exact_mod_cast Nat.lt_two_pow_self

-- The divisor-sum series `∑ σ_k(n) qⁿ` is small for `‖q‖ ≤ 1/8000`.
private lemma norm_tsum_sigma_le (k : ℕ) (hk : (2 : ℝ) ^ (k + 1) < 8000) {q : ℂ}
    (hq : ‖q‖ ≤ 1 / 8000) :
    ‖∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) * q ^ (n : ℤ)‖ ≤
      1 / 8000 / (1 - 2 ^ (k + 1) / 8000) := by
  have hρ : 0 ≤ (2 : ℝ) ^ (k + 1) / 8000 := by positivity
  have hρ1 : (2 : ℝ) ^ (k + 1) / 8000 < 1 := by rw [div_lt_one (by norm_num)]; exact hk
  have hb : ∀ m : ℕ, ‖(ArithmeticFunction.sigma k (m + 1) : ℂ) * q ^ (m + 1)‖ ≤
      1 / 8000 * ((2 : ℝ) ^ (k + 1) / 8000) ^ m := by
    intro m
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hs : (ArithmeticFunction.sigma k (m + 1) : ℝ) ≤ ((m : ℝ) + 1) ^ (k + 1) := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ k (m + 1)
    calc (ArithmeticFunction.sigma k (m + 1) : ℝ) * ‖q‖ ^ (m + 1)
        ≤ ((2 : ℝ) ^ (k + 1)) ^ m * (1 / 8000) ^ (m + 1) := by
          gcongr
          exact hs.trans (succ_pow_le k m)
      _ = _ := by
          rw [div_eq_mul_one_div ((2 : ℝ) ^ (k + 1)) 8000, mul_pow, pow_succ]; ring
  have hsum : Summable fun m : ℕ => 1 / 8000 * ((2 : ℝ) ^ (k + 1) / 8000) ^ m :=
    (summable_geometric_of_lt_one hρ hρ1).mul_left _
  have hnorm : Summable fun m : ℕ => ‖(ArithmeticFunction.sigma k (m + 1) : ℂ) * q ^ (m + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hpnat : ∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) * q ^ (n : ℤ) =
      ∑' m : ℕ, (ArithmeticFunction.sigma k (m + 1) : ℂ) * q ^ (m + 1) := by
    simp_rw [zpow_natCast]
    exact tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma k n : ℂ) * q ^ n)
  rw [hpnat]
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  refine (hnorm.tsum_le_tsum hb hsum).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ hρ1]
  ring

-- `‖e^{2πiz}‖ ≤ 1/8000` for `Im z > 3/2`, since `e^{3π} > e^9 > 8000`.
private lemma norm_q_le {z : ℂ} (hz : 3 / 2 < z.im) : ‖cexp (2 * π * I * z)‖ ≤ 1 / 8000 := by
  rw [Complex.norm_exp]
  have hre : (2 * π * I * z).re = -(2 * π * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have h9 : (9 : ℝ) < 2 * π * z.im := by nlinarith [Real.pi_gt_three]
  have he : (8000 : ℝ) < Real.exp 9 := by
    have h1 := Real.exp_one_gt_d9
    have : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (8000 : ℝ) < 2.7182818283 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := by gcongr
  rw [Real.exp_neg, inv_eq_one_div]
  gcongr
  exact he.le.trans (Real.exp_le_exp.2 h9.le)

private lemma coe_ofComplex {z : ℂ} (hz : 0 < z.im) :
    ((UpperHalfPlane.ofComplex z : UpperHalfPlane) : ℂ) = z := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma E4c_sub_one_bound {z : ℂ} (hz : 3 / 2 < z.im) : ‖E4c z - 1‖ ≤ 1 / 30 := by
  have hz0 : 0 < z.im := by linarith
  have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide)
    (UpperHalfPlane.ofComplex z)
  have hb : bernoulli 4 = -1 / 30 := by decide +kernel
  have hE : E4c z - 1 = 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) *
      cexp (2 * π * I * z) ^ (n : ℤ) := by
    simp only [E4c, Function.comp_apply]
    rw [coe_ofComplex hz0] at h
    erw [h]
    rw [hb]
    push_cast
    ring
  rw [hE, norm_mul]
  have := norm_tsum_sigma_le 3 (by norm_num) (norm_q_le hz)
  calc ‖(240 : ℂ)‖ * _ ≤ 240 * (1 / 8000 / (1 - 2 ^ (3 + 1) / 8000)) := by
        rw [show ‖(240 : ℂ)‖ = 240 by simp]; gcongr
    _ ≤ 1 / 30 := by norm_num

private lemma E6c_sub_one_bound {z : ℂ} (hz : 3 / 2 < z.im) : ‖E6c z - 1‖ ≤ 1 / 15 := by
  have hz0 : 0 < z.im := by linarith
  have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) (by decide)
    (UpperHalfPlane.ofComplex z)
  have hb : bernoulli 6 = 1 / 42 := by decide +kernel
  have hE : E6c z - 1 = -504 * ∑' n : ℕ+, (ArithmeticFunction.sigma 5 n : ℂ) *
      cexp (2 * π * I * z) ^ (n : ℤ) := by
    simp only [E6c, Function.comp_apply]
    rw [coe_ofComplex hz0] at h
    erw [h]
    rw [hb]
    push_cast
    ring
  rw [hE, norm_mul]
  have := norm_tsum_sigma_le 5 (by norm_num) (norm_q_le hz)
  calc ‖(-504 : ℂ)‖ * _ ≤ 504 * (1 / 8000 / (1 - 2 ^ (5 + 1) / 8000)) := by
        rw [show ‖(-504 : ℂ)‖ = 504 by simp]; gcongr
    _ ≤ 1 / 15 := by norm_num

private lemma E4c_ne_zero_of {z : ℂ} (hz : 3 / 2 < z.im) : E4c z ≠ 0 := by
  intro h
  have := E4c_sub_one_bound hz
  rw [h, zero_sub, norm_neg, norm_one] at this
  norm_num at this

-- `‖j(z)‖ > 1728` for `Im z > 3/2`: `1728 Δ = E₄³ - E₆²` is much smaller than `E₄³`.
private lemma lt_norm_kleinJ {z : ℂ} (hz : 3 / 2 < z.im) : 1728 < ‖kleinJ z‖ := by
  have hz0 : 0 < z.im := by linarith
  have ha := E4c_sub_one_bound hz
  have hb := E6c_sub_one_bound hz
  set a := E4c z - 1 with ha_def
  set b := E6c z - 1 with hb_def
  have hD := E6c_sq hz0
  have hΔ := Deltac_ne_zero hz0
  have h4 : E4c z = 1 + a := by rw [ha_def]; ring
  have h6 : E6c z = 1 + b := by rw [hb_def]; ring
  have hdiff : 1728 * Deltac z = a * (a ^ 2 + 3 * a + 3) - b * (b + 2) := by
    have h : 1728 * Deltac z = E4c z ^ 3 - E6c z ^ 2 := by linear_combination hD
    rw [h4, h6] at h
    linear_combination h
  have na : ‖a * (a ^ 2 + 3 * a + 3)‖ ≤ 1 / 30 * ((1 / 30) ^ 2 + 3 * (1 / 30) + 3) := by
    rw [norm_mul]
    have : ‖a ^ 2 + 3 * a + 3‖ ≤ ‖a‖ ^ 2 + 3 * ‖a‖ + 3 := by
      refine (norm_add₃_le).trans ?_
      rw [norm_pow, norm_mul]
      norm_num
    gcongr
    exact this.trans (by gcongr)
  have nb : ‖b * (b + 2)‖ ≤ 1 / 15 * (1 / 15 + 2) := by
    rw [norm_mul]
    have : ‖b + 2‖ ≤ ‖b‖ + 2 := (norm_add_le _ _).trans (by norm_num)
    gcongr
    exact this.trans (by gcongr)
  have n4 : 29 / 30 ≤ ‖E4c z‖ := by
    have : ‖(1 : ℂ)‖ ≤ ‖E4c z‖ + ‖a‖ := by
      calc ‖(1 : ℂ)‖ = ‖E4c z - a‖ := by rw [ha_def]; ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_one] at this
    linarith
  have nD : ‖1728 * Deltac z‖ < ‖E4c z‖ ^ 3 := by
    rw [hdiff]
    calc ‖a * (a ^ 2 + 3 * a + 3) - b * (b + 2)‖
        ≤ ‖a * (a ^ 2 + 3 * a + 3)‖ + ‖b * (b + 2)‖ := norm_sub_le _ _
      _ < (29 / 30) ^ 3 := by linarith
      _ ≤ ‖E4c z‖ ^ 3 := by gcongr
  have hΔp : 0 < ‖Deltac z‖ := norm_pos_iff.2 hΔ
  rw [kleinJ, norm_div, norm_pow, lt_div_iff₀ hΔp]
  rw [norm_mul, show ‖(1728 : ℂ)‖ = 1728 by simp] at nD
  exact nD


/-! ### Uniqueness for periodic solutions -/

-- If `h' = ℓ h`, `k' = h + ℓ k` and `e' = 2 ℓ e` on a preconnected open set stable under
-- `z ↦ z + 1`, with `e` nonvanishing and `h`, `k` periodic there, then `h = 0`: otherwise
-- `h² / e` is a nonzero constant and `k / h - z` is constant, contradicting periodicity.
private lemma eq_zero_of_periodic {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hU1 : ∀ z ∈ U, z + 1 ∈ U) {e ℓ h k : ℂ → ℂ}
    (he : ∀ z ∈ U, HasDerivAt e (2 * ℓ z * e z) z) (he0 : ∀ z ∈ U, e z ≠ 0)
    (hh : ∀ z ∈ U, HasDerivAt h (ℓ z * h z) z)
    (hk : ∀ z ∈ U, HasDerivAt k (h z + ℓ z * k z) z)
    (hhp : ∀ z ∈ U, h (z + 1) = h z) (hkp : ∀ z ∈ U, k (z + 1) = k z) :
    ∀ z ∈ U, h z = 0 := by
  have hg : ∀ z ∈ U, HasDerivAt (fun y => h y * h y / e y) 0 z := by
    intro z hz
    refine (((hh z hz).fun_mul (hh z hz)).fun_div (he z hz) (he0 z hz)).congr_deriv ?_
    field_simp [he0 z hz]
    ring
  have hconst : ∀ y ∈ U, h y * h y / e y = h y * h y / e y → ∀ x ∈ U,
      h x * h x / e x = h y * h y / e y := fun y hy _ x hx =>
    hU.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t ht).deriv) hx hy
  by_contra hne
  push Not at hne
  obtain ⟨z₁, hz₁, hne⟩ := hne
  have hnz : ∀ z ∈ U, h z ≠ 0 := by
    intro z hz h0
    have := hconst z₁ hz₁ rfl z hz
    rw [h0, mul_zero, zero_div, eq_comm, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact hne (mul_self_eq_zero.1 h1)
    · exact he0 z₁ hz₁ h1
  have hm : ∀ z ∈ U, HasDerivAt (fun y => k y / h y - y) 0 z := by
    intro z hz
    refine (((hk z hz).fun_div (hh z hz) (hnz z hz)).fun_sub (hasDerivAt_id' z)).congr_deriv ?_
    field_simp [hnz z hz]
    ring
  have := hU.is_const_of_deriv_eq_zero hUc
    (fun t ht => (hm t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hm t ht).deriv) (hU1 z₁ hz₁) hz₁
  simp only [hhp z₁ hz₁, hkp z₁ hz₁] at this
  have h1 : (1 : ℂ) = 0 := by linear_combination -this
  exact one_ne_zero h1

/-! ### Fricke's identity -/

private lemma moebius_T_one (z : ℂ) :
    ((1 : ℤ) * z + (1 : ℤ)) / ((0 : ℤ) * z + (1 : ℤ)) = z + 1 := by
  push_cast
  ring

private lemma E2c_add_one {z : ℂ} (hz : 0 < z.im) : E2c (z + 1) = E2c z := by
  have h := E2c_moebius 1 1 0 1 (by norm_num) hz
  rw [moebius_T_one] at h
  rw [h]
  push_cast
  ring

private lemma E4c_add_one {z : ℂ} (hz : 0 < z.im) : E4c (z + 1) = E4c z := by
  have h := E4c_moebius 1 1 0 1 (by norm_num) hz
  rw [moebius_T_one] at h
  rw [h]
  push_cast
  ring

private lemma E6c_add_one {z : ℂ} (hz : 0 < z.im) : E6c (z + 1) = E6c z := by
  have h := E6c_moebius 1 1 0 1 (by norm_num) hz
  rw [moebius_T_one] at h
  rw [h]
  push_cast
  ring

private lemma T_add_one (k : ℕ) {z : ℂ} (hz : 0 < z.im) : T k (z + 1) = T k z := by
  have h := kleinJ_moebius 1 1 0 1 (by norm_num) hz
  rw [moebius_T_one] at h
  simp only [T, wj, h]

private lemma ell_add_one {z : ℂ} (hz : 0 < z.im) : ell (z + 1) = ell z := by
  simp only [ell, E2c_add_one hz, E4c_add_one hz, E6c_add_one hz]

private lemma φ₁_add_one {z : ℂ} (hz : 0 < z.im) : φ₁ (z + 1) = φ₁ z := by
  simp only [φ₁, ell_add_one hz, E4c_add_one hz, E6c_add_one hz, T_add_one _ hz]

private lemma φ₂_add_one {z : ℂ} (hz : 0 < z.im) : φ₂ (z + 1) = φ₂ z := by
  simp only [φ₂, E2c_add_one hz, E4c_add_one hz, E6c_add_one hz, T_add_one _ hz]

private lemma tendsto_wj : Tendsto wj (comap Complex.im atTop) (𝓝 0) := by
  have hq : Tendsto (fun y : ℂ => cexp (2 * π * I * y)) (comap Complex.im atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun y : ℂ => 2 * π * y.im) (comap Complex.im atTop) atTop :=
      tendsto_comap.const_mul_atTop (by positivity)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun y => ?_
    simp [Complex.norm_exp, Complex.mul_re]
  have h := (tendsto_kleinJ_mul_q.inv₀ one_ne_zero).mul hq
  rw [inv_one, one_mul] at h
  refine h.congr fun y => ?_
  rw [wj, mul_inv, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]

private lemma chudnovskyF_zero : chudnovskyF (0 : ℂ) = 1 := by
  rw [chudnovskyF, tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp [chudnovskyCoeff]

-- The core statement: `F(1/j)² = E₄` on the half-plane `Im z > 3/2`.
private lemma T_zero_sq {z : ℂ} (hz : 3 / 2 < z.im) : T 0 z ^ 2 = E4c z := by
  set U : Set ℂ := {z | 3 / 2 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt (3 / 2)).isPreconnected
  have hU1 : ∀ z ∈ U, z + 1 ∈ U := fun z hz => by simpa [hU] using hz
  have hpos : ∀ z ∈ U, 0 < z.im := fun z hz => by
    have : 3 / 2 < z.im := hz
    linarith
  have h4 : ∀ z ∈ U, E4c z ≠ 0 := fun z hz => E4c_ne_zero_of hz
  have hw : ∀ z ∈ U, ‖wj z‖ < 1728⁻¹ := fun z hz => by
    rw [wj, norm_inv]
    exact inv_strictAnti₀ (by norm_num) (lt_norm_kleinJ hz)
  have he : ∀ z ∈ U, HasDerivAt E4c (2 * ell z * E4c z) z := fun z hz => by
    refine (hasDerivAt_E4c (hpos z hz)).congr_deriv ?_
    have := h4 z hz
    simp only [ell]
    field_simp
    ring
  have hφ₂ := eq_zero_of_periodic hUo hUc hU1 he h4
    (fun z hz => hasDerivAt_φ₂ (hpos z hz) (h4 z hz) (hw z hz))
    (fun z hz => hasDerivAt_φ₁ (hpos z hz) (h4 z hz) (hw z hz))
    (fun z hz => φ₂_add_one (hpos z hz)) (fun z hz => φ₁_add_one (hpos z hz))
  have hφ₁ := eq_zero_of_periodic hUo hUc hU1 he h4
    (fun z hz => (hasDerivAt_φ₁ (hpos z hz) (h4 z hz) (hw z hz)).congr_deriv
      (by rw [hφ₂ z hz, zero_add]))
    (fun z hz => hasDerivAt_T0 (hpos z hz) (h4 z hz) (hw z hz))
    (fun z hz => φ₁_add_one (hpos z hz)) (fun z hz => T_add_one 0 (hpos z hz))
  -- `T₀² / E₄` is constant on `U`
  have hg : ∀ z ∈ U, HasDerivAt (fun y => T 0 y * T 0 y / E4c y) 0 z := by
    intro z hz
    have hT := (hasDerivAt_T0 (hpos z hz) (h4 z hz) (hw z hz)).congr_deriv
      (by rw [hφ₁ z hz, zero_add])
    refine ((hT.fun_mul hT).fun_div (he z hz) (h4 z hz)).congr_deriv ?_
    field_simp [h4 z hz]
    ring
  have hconst : ∀ y ∈ U, T 0 y * T 0 y / E4c y = T 0 z * T 0 z / E4c z := fun y hy =>
    hUo.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t ht).deriv) hy hz
  -- its limit at the cusp is `1`
  have : (comap Complex.im atTop).NeBot :=
    atTop_neBot.comap_of_surj fun r => ⟨r * I, by simp⟩
  have hlim : Tendsto (fun y => T 0 y * T 0 y / E4c y) (comap Complex.im atTop) (𝓝 1) := by
    have hF : Tendsto (fun y => T 0 y) (comap Complex.im atTop) (𝓝 1) := by
      have hc := (analyticAt_chudnovskyF (𝕜 := ℂ) (w := 0) (by norm_num)).continuousAt
      rw [ContinuousAt, chudnovskyF_zero] at hc
      refine (hc.comp tendsto_wj).congr fun y => ?_
      simp only [Function.comp_apply, T, S_zero]
    have h := (hF.mul hF).div tendsto_E4c one_ne_zero
    rw [one_mul, div_one] at h
    exact h.congr fun y => by simp only [Pi.div_apply]
  have hU_mem : U ∈ comap Complex.im atTop := Filter.preimage_mem_comap (Ioi_mem_atTop (3 / 2))
  have h1 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (Filter.eventually_of_mem hU_mem fun y hy => (hconst y hy).symm))
  have h4z := h4 z hz
  rw [eq_comm, div_eq_one_iff_eq h4z] at h1
  rw [sq, h1]

/-- **Fricke's identity for $E_4$.** For $\operatorname{Im} z \ge 2$,
$F(1/j(z))^2 = E_4(z)$, where $F(w) = \sum_n \frac{(6n)!}{(3n)!\,n!^3} w^n$. -/
theorem chudnovskyF_inv_kleinJ_sq {z : ℂ} (hz : 2 ≤ z.im) :
    chudnovskyF (kleinJ z)⁻¹ ^ 2 = E4c z := by
  have h := T_zero_sq (z := z) (by linarith)
  rwa [T, S_zero] at h

/-- **Size of $1/j$ near the cusp.** For $\operatorname{Im} z \ge 2$, $|1/j(z)| < 1/1728$. -/
theorem norm_inv_kleinJ_lt {z : ℂ} (hz : 2 ≤ z.im) : ‖(kleinJ z)⁻¹‖ < 1728⁻¹ := by
  rw [norm_inv]
  exact inv_strictAnti₀ (by norm_num) (lt_norm_kleinJ (by linarith))

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
