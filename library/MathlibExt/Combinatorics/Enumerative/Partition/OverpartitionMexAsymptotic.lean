/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMex
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.Assembly
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Asymptotics of the overpartition mex sum

For `r = 1` the generating function is the cube of the distinct-part product.
We extract its coefficient on the circle of radius `exp (-π / (2√n))`. The eta
transformation gives a Gaussian limit on the angular scale `n^(-3/4)`. A
factorwise bound on the product gives an integrable majorant on the entire
rescaled circle, so no Tauberian hypothesis is needed.
-/

noncomputable section

namespace MetaMathlibExt

open Filter MeasureTheory Set Complex QPochhammer ColoredPartitionsJensen
open scoped Real Topology

namespace MexAsymptotic

private def D (q : ℂ) : ℂ := qPochhammerInfRaw (-q) q

private lemma prodD {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ => 1 + q ^ (j + 1)) (D q) :=
  (hasProd_qPochhammerInf (-q) q hq).congr_fun fun j => by ring

private lemma euler_eq (q : ℂ) : qPochhammerInfRaw q q = eulerP q := by
  simp only [qPochhammerInfRaw, eulerP, pow_succ']

private lemma prod_ratio {q : ℂ} (hq : ‖q‖ < 1) : D q * eulerP q = eulerP (q ^ 2) := by
  have h2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  rw [← euler_eq, ← euler_eq]
  exact ((prodD hq).mul (hasProd_qPochhammerInf q q hq)).unique
    ((hasProd_qPochhammerInf (q ^ 2) (q ^ 2) h2).congr_fun fun j => by ring)

private lemma D_eq {q : ℂ} (hq : ‖q‖ < 1) : D q = partGen q / partGen (q ^ 2) := by
  rw [partGen, partGen, div_inv_eq_mul, mul_comm, ← prod_ratio hq, mul_inv_cancel_right₀
    (eulerP_ne_zero hq)]

private lemma series {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (sigmaMexOverpartition 1 n : ℂ) * q ^ n) (D q ^ 3) := by
  have h2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have h := sigmaMexOverpartition_generating_function 1 one_pos q hq
  rw [mul_one, pow_one, (ramanujan_psi_f_chi_eq_qPochhammer q hq).2.2.2,
    euler_eq, euler_eq] at h
  have h₁ := eulerP_ne_zero hq
  have h₂ := eulerP_ne_zero h2
  have hd : D q ≠ 0 := left_ne_zero_of_mul (prod_ratio hq ▸ h₂ : D q * eulerP q ≠ 0)
  change _ = D q * _ / _ at h
  rw [← prod_ratio hq] at h
  have he : (∑' n : ℕ, (sigmaMexOverpartition 1 n : ℂ) * q ^ n) = D q ^ 3 := by
    rw [h]; field_simp
  rw [← he]
  apply Summable.hasSum
  by_contra hn
  exact pow_ne_zero 3 hd (he.symm.trans (tsum_eq_zero_of_not_summable hn))

/-! ### Extracting a coefficient by orthogonality -/

private def arc (y θ : ℝ) : ℂ := cexp (-(y + θ * I))

private lemma arc_lt {y : ℝ} (hy : 0 < y) (θ : ℝ) : ‖arc y θ‖ < 1 := by
  rw [arc, norm_exp_neg_y_add, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hy

private lemma integral_phase (m n : ℕ) :
    (∫ θ in (-π)..π, cexp (((n : ℂ) - m) * I * θ)) = if m = n then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · subst m; simp [intervalIntegral.integral_const, real_smul]; ring
  have hne : ((n : ℂ) - m) * I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) I_ne_zero
  rw [integral_exp_mul_complex hne, ofReal_neg]
  have hper := Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - m)
  push_cast at hper
  rw [show ((n : ℂ) - m) * I * π = ((n : ℂ) - m) * (2 * π * I) +
    ((n : ℂ) - m) * I * (-π) by ring, Complex.exp_add, hper, one_mul, sub_self, zero_div]

private lemma coeff_integral (n : ℕ) {y : ℝ} (hy : 0 < y) :
    (∫ θ in (-π)..π, D (arc y θ) ^ 3 * cexp (n * I * θ)) =
      (sigmaMexOverpartition 1 n : ℂ) * cexp (-(n * (y : ℂ))) * (2 * π) := by
  let a (m : ℕ) := (sigmaMexOverpartition 1 m : ℂ) * cexp (-(m * (y : ℂ)))
  let F (m : ℕ) (θ : ℝ) := a m * cexp (((n : ℂ) - m) * I * θ)
  have hs (θ : ℝ) : HasSum (fun m => F m θ) (D (arc y θ) ^ 3 * cexp (n * I * θ)) := by
    refine ((series (arc_lt hy θ)).mul_right _).congr_fun fun m => ?_
    simp only [F, a, arc, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    ring_nf
  have hn (m : ℕ) (θ : ℝ) : ‖F m θ‖ = ‖a m‖ := by
    simp [F, norm_exp]
  have hb : Summable (fun m => ‖a m‖) := by
    simpa only [hn] using (hs 0).summable.norm
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := -π) (b := π) (F := F) (fun m _ => ‖a m‖)
    (fun m => (show Continuous (F m) by unfold F; fun_prop).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun θ _ => (hn m θ).le)
    (Eventually.of_forall fun _ _ => hb) intervalIntegrable_const
    (Eventually.of_forall fun θ _ => hs θ)
  apply hi.unique
  refine (hasSum_ite_eq n (a n * (2 * π))).congr_fun fun m => ?_
  unfold F
  rw [intervalIntegral.integral_const_mul, integral_phase]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-! ### Uniform decay away from the positive radius -/

private lemma factor_bound {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 + z‖ ≤ (1 + ‖z‖) * Real.exp ((z.re - ‖z‖) / 4) := by
  have h := re_le_norm z
  have hs : (1 + ‖z‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← normSq_eq_norm_sq, normSq_add, normSq_one, normSq_eq_norm_sq,
    one_mul, conj_re, mul_pow, ← Real.exp_nat_mul]
  have he := Real.add_one_le_exp ((2 : ℕ) * ((z.re - ‖z‖) / 4))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)]

private def loss (q : ℂ) : ℝ := (1 - ‖q‖)⁻¹ - ((1 - q)⁻¹).re

private lemma normD {q : ℂ} (hq : ‖q‖ < 1) :
    ‖D q‖ ≤ ‖D (‖q‖ : ℂ)‖ * Real.exp (-loss q / 4) := by
  have hs := (Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hq)).sub
    (hasSum_geometric_of_lt_one (norm_nonneg _) hq)
  have ht : HasSum (fun j : ℕ => ((q ^ (j + 1)).re - ‖q‖ ^ (j + 1)) / 4) (-loss q / 4) := by
    have h := (hasSum_nat_add_iff' 1).mpr hs
    simpa [loss, neg_sub] using h.div_const 4
  have hr : ‖(‖q‖ : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg (norm_nonneg _)]
  refine le_of_tendsto_of_tendsto' (prodD hq).tendsto_prod_nat.norm
    ((prodD hr).tendsto_prod_nat.norm.mul (Real.continuous_exp.continuousAt.tendsto.comp
      ht.tendsto_sum_nat)) fun N => ?_
  simp only [Function.comp_apply, norm_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have h := factor_bound (z := q ^ (j + 1)) (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le)
  rw [norm_pow] at h
  rw [← ofReal_pow, ← ofReal_one, ← ofReal_add, Complex.norm_of_nonneg (by positivity),
    ofReal_one]
  exact h

private lemma angular_gap {θ : ℝ} (hθ : |θ| ≤ π) : θ ^ 2 / 8 ≤ 1 - Real.cos θ := by
  have hb := Real.mul_abs_le_abs_sin (x := θ / 2) (by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]; linarith)
  have hp : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have h := (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hb
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, sq_abs] at hs
  have hc := Real.cos_two_mul (θ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

-- A lower bound for the loss, valid both inside and outside the cone |θ| ≤ y.
private lemma loss_bound {y θ b : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 2) (hθ : |θ| ≤ π)
    (hb : 0 ≤ b) (h₁ : 18 * y * b ≤ 1) (h₂ : 18 * y ^ 3 * b ≤ θ ^ 2) :
    b ≤ loss (arc y θ) := by
  let q := arc y θ
  let r := ‖q‖
  let d := r - q.re
  have hr : r = Real.exp (-y) := norm_exp_neg_y_add y θ
  have hr' : r < 1 := arc_lt hy θ
  have hlow : 1 - y ≤ r := by rw [hr]; linarith [Real.add_one_le_exp (-y)]
  have hd : θ ^ 2 / 16 ≤ d := by
    have hre : q.re = r * Real.cos θ := by
      simp [q, arc, hr, Complex.exp_re]
    unfold d
    rw [hre, ← mul_one_sub]
    have := mul_le_mul (show 1 / 2 ≤ r by linarith) (angular_gap hθ)
      (by positivity) (norm_nonneg _)
    linarith
  have hd0 : 0 ≤ d := by linarith [sq_nonneg θ]
  have he : normSq (1 - q) = (1 - r) ^ 2 + 2 * d := by
    rw [normSq_sub, normSq_one, one_mul, conj_re, normSq_eq_norm_sq]; unfold d r; ring
  have ha : 0 < 1 - r := by linarith
  have ha' : 1 - r ≤ y := by linarith
  have hp : 0 < (1 - r) ^ 2 + 2 * d := by positivity
  change b ≤ (1 - r)⁻¹ - ((1 - q)⁻¹).re
  rw [inv_re, sub_re, one_re, he, ← one_div,
    div_sub_div _ _ ha.ne' hp.ne', le_div_iff₀ (mul_pos ha hp)]
  calc
    _ ≤ b * (y * (y ^ 2 + 2 * d)) := by gcongr
    _ ≤ d := by nlinarith [mul_le_mul_of_nonneg_right h₁ hd0]
    _ ≤ (1 + r) * d := by nlinarith
    _ = _ := by unfold d; ring

private def k : ℝ := π / 2

private lemma k_pos : 0 < k := by unfold k; positivity

-- At t = n^(-1/4), the radial parameter is k t² and the angular scale is k t³.
private def kernel (t x : ℝ) : ℂ :=
  D (arc (k * t ^ 2) (k * t ^ 3 * x)) ^ 3 *
    cexp (-(k : ℂ) / t ^ 2 + k * x / t * I)

private lemma kernel_bound {t x : ℝ} (ht : 0 < t) (hy : k * t ^ 2 ≤ 1 / 2)
    (hx : |k * t ^ 3 * x| ≤ π) :
    ‖kernel t x‖ ≤ ‖kernel t 0‖ * Real.exp (-(min (x ^ 2) (1 / t ^ 2) / 48)) := by
  have hk := k_pos
  have hk' : k ≤ 2 := by unfold k; linarith [Real.pi_lt_four]
  let m := min (x ^ 2) (1 / t ^ 2)
  have hm : 0 ≤ m := by unfold m; positivity
  have hm₁ : t ^ 2 * m ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hm₂ : m ≤ x ^ 2 := min_le_left _ _
  have hs : m / 36 ≤ loss (arc (k * t ^ 2) (k * t ^ 3 * x)) := by
    apply loss_bound (by positivity) hy hx (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_left hm₁ hk.le]
    · have h : k * m ≤ 2 * x ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ k ^ 2 * t ^ 6 by positivity)]
  have hD := normD (arc_lt (show 0 < k * t ^ 2 by positivity) (k * t ^ 3 * x))
  have hr : (‖arc (k * t ^ 2) (k * t ^ 3 * x)‖ : ℂ) = arc (k * t ^ 2) 0 := by
    rw [arc, norm_exp_neg_y_add, arc]; simp
  rw [hr] at hD
  have hp := pow_le_pow_left₀ (norm_nonneg _) hD 3
  rw [mul_pow, ← Real.exp_nat_mul] at hp
  simp only [kernel, norm_mul, norm_pow, norm_exp, add_re, mul_I_re, div_ofReal_im,
    mul_im, ofReal_im, zero_mul, mul_zero, add_zero, zero_div, neg_zero]
  rw [mul_right_comm _ _ (Real.exp (-(min _ _ / 48)))]
  gcongr
  exact hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    change _ ≤ -(m / 48); push_cast; linarith)) (by positivity))

-- On the outer arc, x² ≤ 4/t⁶. The cubic term of exp(1/(48t²)) then suffices:
-- 4 · 48³ · 3! < 2999999. The inner arc already has Gaussian decay.
private lemma tail_bound {t x : ℝ} (ht : 0 < t) (hx : |k * t ^ 3 * x| ≤ π) :
    Real.exp (-(min (x ^ 2) (1 / t ^ 2) / 48)) ≤ 3000000 * (1 + x ^ 2)⁻¹ := by
  let s := min (x ^ 2) (1 / t ^ 2) / 48
  have hs : 0 ≤ s := by unfold s; positivity
  have h₁ : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h₂ : x ^ 2 ≤ 2999999 * Real.exp s := by
    rcases le_total (x ^ 2) (1 / t ^ 2) with h | h
    · have he := Real.add_one_le_exp s
      unfold s at he ⊢
      rw [min_eq_left h] at he ⊢
      linarith [sq_nonneg x]
    · have he := Real.pow_div_factorial_le_exp s hs 3
      norm_num at he
      have heq : s = 1 / t ^ 2 / 48 := by unfold s; rw [min_eq_right h]
      have hb : t ^ 6 * x ^ 2 ≤ 4 := by
        have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs] at hh
        apply le_of_mul_le_mul_left _ (show 0 < π ^ 2 by positivity)
        unfold k at hh
        nlinarith
      have h' : x ^ 2 ≤ 4 * 48 ^ 3 * s ^ 3 := by
        rw [heq]; field_simp; nlinarith
      linarith [pow_nonneg hs 3]
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.exp_pos _),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  change _ ≤ 3000000 * Real.exp s
  linarith

/-! ### The scaled limit at a fixed angle parameter -/

private def prefactor (z : ℂ) := (z / (2 * π)) ^ (2⁻¹ : ℂ)

private def exponent (z : ℂ) := (π : ℂ) ^ 2 / (6 * z) - z / 24

private def correction (z : ℂ) := partGen (cexp (-z)) / (prefactor z * cexp (exponent z))

private lemma prefactor_ne {z : ℂ} (hz : z ≠ 0) : prefactor z ≠ 0 := by
  have hp := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact cpow_ne_zero_iff.mpr (.inl (by exact div_ne_zero hz (mul_ne_zero two_ne_zero hp)))

private lemma correction_limit {z : ℝ → ℂ}
    (hr : Tendsto (fun t => (z t).re) (𝓝[>] 0) (𝓝[>] 0))
    (hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(z t).im| ≤ (z t).re) :
    Tendsto (fun t => correction (z t)) (𝓝[>] 0) (𝓝 1) := by
  have hp := Real.pi_pos
  have htop := (tendsto_inv_nhdsGT_zero.comp hr).const_mul_atTop
    (show 0 < 2 * π ^ 2 by positivity)
  have hexp := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)).const_mul 4
  rw [mul_zero] at hexp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hexp
  filter_upwards [hc, hr.eventually self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp hr).1.eventually
      (gt_mem_nhds (show 0 < 4 * π ^ 2 / (3 * (1 + (1 : ℝ) ^ 2)) by positivity))]
    with t hcone hpos hsmall
  change 0 < (z t).re at hpos
  have hz : z t ≠ 0 := fun he => by simp [he] at hpos
  obtain ⟨E, hE, hF⟩ := partGen_cone (M := 1) hpos (by simpa) hsmall.le
  change partGen _ = prefactor (z t) * cexp (exponent (z t)) * (1 + E) at hF
  rw [correction, hF, mul_div_cancel_left₀ _ (mul_ne_zero (prefactor_ne hz)
    (Complex.exp_ne_zero _)), add_sub_cancel_left]
  refine hE.trans_eq ?_
  simp only [Function.comp_apply]
  congr 2
  ring

private lemma D_transform {z : ℂ} (hz : 0 < z.re) :
    D (cexp (-z)) ^ 3 = (correction z / correction (2 * z) / (√2 : ℂ)) ^ 3 *
      cexp ((k : ℂ) ^ 2 / z + z / 8) := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have hq : ‖cexp (-z)‖ < 1 := by rw [norm_exp, neg_re, Real.exp_lt_one_iff]; linarith
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : prefactor (2 * z) = prefactor z * (√2 : ℂ) := by
    unfold prefactor
    rw [show 2 * z / (2 * π) = z / (2 * π) * ((2 : ℝ) : ℂ) by push_cast; ring,
      cpow_mul_ofReal_pos two_pos (div_ne_zero hn (mul_ne_zero two_ne_zero hπ)),
      Real.sqrt_eq_rpow, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hF (w : ℂ) (hw : w ≠ 0) :
      partGen (cexp (-w)) = correction w * (prefactor w * cexp (exponent w)) := by
    rw [correction, div_mul_cancel₀ _ (mul_ne_zero (prefactor_ne hw) (Complex.exp_ne_zero _))]
  rw [D_eq hq, ← Complex.exp_nat_mul, show (↑(2 : ℕ) : ℂ) * -z = -(2 * z) by push_cast; ring,
    hF z hn, hF (2 * z) (mul_ne_zero two_ne_zero hn), he]
  have heq : (k : ℂ) ^ 2 / z + z / 8 = (3 : ℕ) * (exponent z - exponent (2 * z)) := by
    unfold k exponent
    push_cast
    field_simp
    ring
  rw [heq, Complex.exp_nat_mul, Complex.exp_sub, ← mul_pow]
  congr 1
  have hp := prefactor_ne hn
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

private def point (t x : ℝ) : ℂ := ↑(k * t ^ 2) + ↑(k * t ^ 3 * x) * I

private lemma point_limit (x : ℝ) : Tendsto (fun t => point t x) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t => point t x) := by unfold point; fun_prop
  simpa [point] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private lemma correction_point (x c : ℝ) (hc : 0 < c) :
    Tendsto (fun t => correction (c * point t x)) (𝓝[>] 0) (𝓝 1) := by
  have hk := k_pos
  apply correction_limit
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp
        ((point_limit x).const_mul (c : ℂ))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change 0 < _
      simpa [point, -ofReal_mul, -ofReal_pow] using mul_pos hc (mul_pos hk (pow_pos ht 2))
  · have hlim : Tendsto (fun t : ℝ => |t * x|) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (h.mul_const x).abs
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with t ht
    have h₁ : ((c : ℂ) * point t x).im = c * (k * t ^ 3 * x) := by
      simp [point, -ofReal_mul, -ofReal_pow]
    have h₂ : ((c : ℂ) * point t x).re = c * (k * t ^ 2) := by
      simp [point, -ofReal_mul, -ofReal_pow]
    rw [h₁, h₂, show c * (k * t ^ 3 * x) = c * (k * t ^ 2) * (t * x) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ c * (k * t ^ 2) by positivity)]
    exact mul_le_of_le_one_right (by positivity) ht.le

private lemma kernel_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kernel t x = (correction (point t x) / correction (2 * point t x) / (√2 : ℂ)) ^ 3 *
      cexp (-(k : ℂ) * x ^ 2 / (1 + t * x * I) + point t x / 8) := by
  have hk := k_pos
  have hz : 0 < (point t x).re := by
    simpa [point, -ofReal_mul, -ofReal_pow] using mul_pos hk (pow_pos ht 2)
  have hne : point t x ≠ 0 := fun h => by simp [h] at hz
  have hd : (1 : ℂ) + t * x * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  change D (cexp (-point t x)) ^ 3 * _ = _
  rw [D_transform hz, mul_assoc, ← Complex.exp_add]
  congr 2
  have ht' := ofReal_ne_zero.mpr ht.ne'
  field_simp
  unfold point
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma kernel_limit (x : ℝ) :
    Tendsto (fun t => kernel t x) (𝓝[>] 0) (𝓝 (((√2 : ℂ)⁻¹) ^ 3 * ↑(Real.exp (-k * x ^ 2)))) := by
  have h₁ := correction_point x 1 one_pos
  have h₂ := correction_point x 2 two_pos
  simp only [ofReal_one, one_mul, ofReal_ofNat] at h₁ h₂
  have h₃ : Tendsto (fun t : ℝ => (1 : ℂ) + t * x * I) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun t : ℝ => (1 : ℂ) + t * x * I := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h₄ := (((tendsto_const_nhds (x := -(k : ℂ) * x ^ 2)).div h₃ one_ne_zero).add
    ((point_limit x).div_const 8)).cexp
  have h := (((h₁.div h₂ one_ne_zero).div_const (√2 : ℂ)).pow 3).mul h₄
  simp only [div_one, one_div, zero_div, add_zero] at h
  rw [ofReal_exp, ofReal_mul, ofReal_neg, ofReal_pow]
  exact h.congr' (Eventually.mono self_mem_nhdsWithin fun t ht => (kernel_eq ht x).symm)

/-! ### Passing to the integral -/

private lemma continuous_kernel {t : ℝ} (ht : 0 < t) : Continuous (kernel t) := by
  have hk := k_pos
  have hy : 0 < k * t ^ 2 := by positivity
  have hD : Continuous fun θ => D (arc (k * t ^ 2) θ) ^ 3 := by
    let f (m : ℕ) (θ : ℝ) := (sigmaMexOverpartition 1 m : ℂ) * arc (k * t ^ 2) θ ^ m
    have hc : Continuous (fun θ => ∑' m : ℕ, f m θ) := by
      refine continuous_tsum (f := f) (fun _ => by unfold f arc; fun_prop)
        (series (arc_lt hy 0)).summable.norm ?_
      intro m θ
      simp only [f, norm_mul, norm_pow, arc, norm_exp_neg_y_add, le_refl]
    exact hc.congr (fun θ => (series (arc_lt hy θ)).tsum_eq)
  exact (hD.comp (show Continuous fun x : ℝ => k * t ^ 3 * x by fun_prop)).mul
    (show Continuous fun x : ℝ => cexp (-(k : ℂ) / t ^ 2 + k * x / t * I) by fun_prop)

private def window (t : ℝ) := Ioc (-π / (k * t ^ 3)) (π / (k * t ^ 3))

private def scaled (t : ℝ) := (window t).indicator (kernel t)

private lemma scaled_limit : Tendsto (fun t => ∫ x, scaled t x) (𝓝[>] 0) (𝓝 (1 / 2 : ℂ)) := by
  have hk := k_pos
  have hp := Real.pi_pos
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let C := ‖((√2 : ℂ)⁻¹) ^ 3 * ↑(Real.exp (-k * (0 : ℝ) ^ 2))‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖kernel t 0‖ < C :=
    (kernel_limit 0).norm.eventually (gt_mem_nhds (lt_add_one _))
  let g (x : ℝ) := ((√2 : ℂ)⁻¹) ^ 3 * ↑(Real.exp (-k * x ^ 2))
  have hg : (∫ x, g x) = (1 / 2 : ℂ) := by
    unfold g
    rw [integral_const_mul, integral_complex_ofReal, integral_gaussian,
      show π / k = 2 by unfold k; field_simp]
    have he : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : (√2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(2 : ℝ) ≠ 0)
    rw [inv_pow, pow_succ, he]; field_simp
  rw [← hg]
  refine tendsto_integral_filter_of_dominated_convergence (F := scaled) (f := g)
    (fun x => C * 3000000 * (1 + x ^ 2)⁻¹) ?_ ?_
    (integrable_inv_one_add_sq.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
    exact (continuous_kernel h).aestronglyMeasurable.indicator measurableSet_Ioc
  · have hy : Tendsto (fun t => k * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ht.pow 2).const_mul k
    filter_upwards [self_mem_nhdsWithin, hb, hy.eventually (gt_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2))] with t (h : 0 < t) h₀ hsmall
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ window t
    · rw [scaled, indicator_of_mem hx, mul_assoc C]
      have ha : |k * t ^ 3 * x| ≤ π := by
        have hpos : 0 < k * t ^ 3 := by positivity
        rw [mul_comm, abs_le]
        exact ⟨((div_lt_iff₀ hpos).mp hx.1).le, (le_div_iff₀ hpos).mp hx.2⟩
      exact (kernel_bound h hsmall.le ha).trans
        (mul_le_mul h₀.le (tail_bound h ha) (by positivity) hC.le)
    · rw [scaled, indicator_of_notMem hx, norm_zero]; positivity
  · refine Eventually.of_forall fun x => (kernel_limit x).congr' ?_
    have hl : Tendsto (fun t => x * (k * t ^ 3)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((ht.pow 3).const_mul k).const_mul x
    filter_upwards [self_mem_nhdsWithin, hl.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hp) hp)]
      with t (h : 0 < t) hx
    have hpos : 0 < k * t ^ 3 := by positivity
    exact (indicator_of_mem (show x ∈ window t from
      ⟨(div_lt_iff₀ hpos).mpr hx.1, (le_div_iff₀ hpos).mpr hx.2.le⟩) _).symm

private lemma scaled_integral {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : (n : ℝ) * t ^ 4 = 1) :
    (∫ x, scaled t x) = (sigmaMexOverpartition 1 n : ℂ) *
      cexp (-(π : ℂ) / t ^ 2) * 4 / t ^ 3 := by
  have hk := k_pos
  have hp := Real.pi_pos
  have hpos : 0 < k * t ^ 3 := by positivity
  have hc : (n : ℂ) * t ^ 4 = 1 := by exact_mod_cast hn
  let f (θ : ℝ) := D (arc (k * t ^ 2) θ) ^ 3 * cexp (n * I * θ)
  have he : kernel t = fun x => cexp (-(k : ℂ) / t ^ 2) * f (k * t ^ 3 * x) := by
    ext x : 1
    unfold kernel f
    rw [Complex.exp_add, mul_left_comm]
    congr 3
    push_cast
    have ht' := ofReal_ne_zero.mpr ht.ne'
    field_simp
    linear_combination -(k : ℂ) * x * hc
  have hle : -π / (k * t ^ 3) ≤ π / (k * t ^ 3) := by gcongr; linarith
  rw [scaled, window, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle,
    he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f hpos.ne',
    mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne', real_smul]
  unfold f
  rw [coeff_integral n (by positivity)]
  have ht' := ofReal_ne_zero.mpr ht.ne'
  have hp' := ofReal_ne_zero.mpr hp.ne'
  have he' : -(π : ℂ) / t ^ 2 = -(k : ℂ) / t ^ 2 + -(n * ((k * t ^ 2 : ℝ) : ℂ)) := by
    unfold k
    push_cast
    field_simp
    linear_combination hc
  rw [he', Complex.exp_add]
  push_cast
  unfold k
  push_cast
  field_simp
  ring

private def scale (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))

private lemma scale_limit : Tendsto scale atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_rpow_neg_atTop (by norm_num :
    (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 0 < (n : ℝ) ^ (-(1 / 4 : ℝ))
  positivity

private lemma ratio (n : ℕ) (hn : 0 < n) :
    (sigmaMexOverpartition 1 n : ℝ) / (Real.exp (π * √n) / (8 * (n : ℝ) ^ ((3 : ℝ) / 4))) =
      2 * (∫ x, scaled (scale n) x).re := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h (j : ℕ) : scale n ^ j = ((n : ℝ) ^ ((j : ℝ) / 4))⁻¹ := by
    rw [scale, ← Real.rpow_mul_natCast hn'.le, show -(1 / 4 : ℝ) * j = -(j / 4 : ℝ) by ring,
      Real.rpow_neg hn'.le]
  have h₄ : (n : ℝ) * scale n ^ 4 = 1 := by rw [h]; norm_num [hn'.ne']
  have ht : 0 < scale n := by unfold scale; positivity
  have h₂ : scale n ^ 2 = (√(n : ℝ))⁻¹ := by rw [h, Real.sqrt_eq_rpow]; norm_num
  rw [scaled_integral ht n h₄, ← ofReal_pow, ← ofReal_neg, ← ofReal_div, ← ofReal_exp,
    ← ofReal_natCast, ← ofReal_mul, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_pow, ← ofReal_div,
    ofReal_re, h₂, div_inv_eq_mul, neg_mul, Real.exp_neg, h 3]
  push_cast
  ring

end MexAsymptotic

open MexAsymptotic

/--
**Asymptotic formula for the overpartition mex sum.** Let $\sigma\overline{\mathrm{mex}}(n)$ be
the sum, over all overpartitions $\pi$ of $n$, of $\overline{\mathrm{mex}}(\pi)$, the least
positive integer that does not occur among the non-overlined parts of $\pi$. Then
$\sigma\overline{\mathrm{mex}}(n) \sim e^{\pi\sqrt{n}} / (8 n^{3/4})$ as $n \to \infty$, that is,
the ratio of the two sides tends to $1$.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Theorem 3 (not read; unverified).
-/
public theorem sigmaMexOverpartition_asymptotic :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (sigmaMexOverpartition 1 n : ℝ))
      (fun n => Real.exp (Real.pi * Real.sqrt n) /
        (8 * (n : ℝ) ^ ((3 : ℝ) / 4))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := (Complex.continuous_re.continuousAt.tendsto.comp
    (scaled_limit.comp scale_limit)).const_mul 2
  rw [show 2 * (1 / 2 : ℂ).re = 1 by norm_num] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun n hn => (ratio n hn).symm)

end MetaMathlibExt
