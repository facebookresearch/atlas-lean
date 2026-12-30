/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DeBruijnNewman

import MathlibExt.NumberTheory.DeBruijnNewmanXi
import MathlibExt.Analysis.Complex.Hurwitz
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Nonreal zeros of the de Bruijn–Newman deformation at negative times

`MathlibExt.NumberTheory.DeBruijnNewmanWanted.rodgersTaoNegativeTime_wanted` proves that
for each real `lam < 0`, the function `H lam` has a zero off the real axis.

Write the time as `-4 / b` with `b > 0`. A Gaussian integral expresses the deformation in terms
of translates of the Riemann ξ function on the line of real part 4. Along a sequence of heights
where all Dirichlet phases tend to one, the normalized transforms converge locally uniformly.
If the limit were zero-free, its normalized Dirichlet series would have a polynomial logarithm
of degree at most two. The series tends to one down the imaginary axis, so the vanishing third
difference of this logarithm would force the value at zero to be one. The value is strictly
larger. Hurwitz's theorem then gives zeros of the approximating transforms whose images under
the change of variables lie below the real axis.

Source: Rodgers and Tao, *The de Bruijn--Newman constant is non-negative*, Forum Math. Pi 8
(2020).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DeBruijnNewmanWanted

open MathlibExt.NumberTheory.DeBruijnNewman
open MathlibExt.NumberTheory.DeBruijnNewmanXiWanted
open RiemannXi Complex MeasureTheory Filter Set Metric Topology

noncomputable section

/-! ### The gamma factor on the line of real part 2 -/

private def line (t : ℝ) : ℂ := 2 + t * I

@[simp] private lemma line_re (t : ℝ) : (line t).re = 2 := by simp [line]

private lemma lower (n : ℕ) (t : ℝ) : (n : ℝ) + 1 ≤ ‖n + line t‖ := by
  apply le_trans _ (re_le_norm _)
  norm_num

private lemma escape (n : ℕ) :
    Tendsto (fun t : ℝ ↦ ‖(n : ℂ) + line t‖) atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun t ↦ ?_) tendsto_id
  simpa [line] using im_le_norm ((n : ℂ) + line t)

private lemma psi_top :
    Tendsto (fun t ↦ (digamma (line t)).re) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop
    |>.eventually (eventually_gt_atTop (b + Real.eulerMascheroniConstant))).exists
  have hp (n : ℕ) : Tendsto (fun t ↦ (digammaSeriesTerm n (line t)).re)
      atTop (𝓝 (1 / ((n : ℝ) + 1))) := by
    have h : Tendsto (fun t ↦ 1 / ((n : ℂ) + line t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_div] using! (escape n).inv_tendsto_atTop
    have H := continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))).sub h)
    simp only [Function.comp_def, sub_zero, ofReal_re] at H
    push_cast at H
    exact H
  filter_upwards [(tendsto_finsetSum (Finset.range N) (fun n _ ↦ hp n)).eventually
    (lt_mem_nhds hN)] with t ht
  have hs : HasSum (fun n ↦ (digammaSeriesTerm n (line t)).re)
      (digamma (line t) + (Real.eulerMascheroniConstant : ℂ)).re :=
    reCLM.hasSum (hasSum_digamma_series (line t) (by simp))
  have h := hs.summable.sum_le_tsum (Finset.range N) (fun n _ ↦ by
    simp only [digammaSeriesTerm, sub_re, sub_nonneg]
    apply (re_le_norm _).trans
    rw [norm_div, norm_one, show (1 / ((n : ℂ) + 1)) = ↑(1 / ((n : ℝ) + 1)) by push_cast; rfl,
      ofReal_re]
    exact one_div_le_one_div_of_le (by positivity) (lower n t))
  rw [hs.tsum_eq, add_re, ofReal_re] at h
  exact le_of_lt (by linarith)

private def err (t : ℝ) (n : ℕ) := (1 / ((n : ℝ) + 1)) / ‖(n : ℂ) + line t‖

private lemma err_sum (t : ℝ) : Summable (err t) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by unfold err; positivity) (fun n ↦ ?_)
    Real.summable_one_div_add_nat_succ_sq
  unfold err
  rw [div_div, sq]
  gcongr
  exact lower n t

private lemma err_small : Tendsto (fun t ↦ ∑' n, err t n) atTop (𝓝 0) := by
  have hs := Real.summable_one_div_add_nat_succ_sq
  have h (n : ℕ) : Tendsto (fun t ↦ err t n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (escape n)
  rw [show (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) from tsum_zero.symm]
  refine tendsto_tsum_of_dominated_convergence hs h (Eventually.of_forall fun t n ↦ ?_)
  rw [Real.norm_of_nonneg (by unfold err; positivity : 0 ≤ err t n)]
  unfold err
  rw [div_div, sq]
  gcongr
  exact lower n t

private lemma psi_bound (t v : ℝ) :
    ‖digamma (line (t + v)) - digamma (line t)‖ ≤ (∑' n, err t n) * |v| := by
  have hs := (hasSum_digamma_series (line (t + v)) (by simp)).sub
    (hasSum_digamma_series (line t) (by simp))
  rw [add_sub_add_right_eq_sub] at hs
  rw [← hs.tsum_eq, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    (hs.summable.norm.tsum_le_tsum ?_ ((err_sum t).mul_right _))
  intro n
  have hn (x : ℝ) : (n : ℂ) + line x ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (lower n x))
  have he : digammaSeriesTerm n (line (t + v)) - digammaSeriesTerm n (line t) =
      (1 / ((n : ℂ) + line (t + v))) / (n + line t) * (v * I) := by
    unfold digammaSeriesTerm
    field_simp [hn]
    unfold line
    push_cast
    ring
  simp only [he, norm_mul, norm_div, norm_one, norm_I, norm_real, Real.norm_eq_abs, mul_one, err]
  gcongr
  exact lower n _

-- Separate the linear part of the change in log Γ. The remaining term is bounded by
-- a small multiple of v², which the Gaussian absorbs even for large shifts v.
private def rem (t v : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..v, (digamma (line (t + x)) - digamma (line t)) * I

private lemma psi_cont (t : ℝ) :
    Continuous fun x ↦ (digamma (line (t + x)) - digamma (line t)) * I := by
  refine Continuous.mul (Continuous.sub ?_ continuous_const) continuous_const
  exact continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_digamma_of_re_pos _ (by simp : 0 < (line (t + x)).re)).continuousAt.comp
      (f := fun y ↦ line (t + y)) (by unfold line; fun_prop)

private lemma rem_bound (t v : ℝ) : ‖rem t v‖ ≤ (∑' n, err t n) * v ^ 2 := by
  unfold rem
  have h : 0 ≤ ∑' n, err t n := tsum_nonneg fun n ↦ by unfold err; positivity
  convert intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := v) (C := (∑' n, err t n) * |v|) (f := fun x ↦
      (digamma (line (t + x)) - digamma (line t)) * I) (fun x hx ↦ ?_) using 1
  · simp [mul_assoc, ← sq]
  rw [norm_mul, norm_I, mul_one]
  apply (psi_bound t x).trans
  apply mul_le_mul_of_nonneg_left _ h
  rw [abs_le]
  rcases mem_uIcc.mp (uIoc_subset_uIcc hx) with hx | hx <;> constructor <;>
    linarith [hx.1, hx.2, abs_nonneg v, le_abs_self v, neg_le_abs v]

private lemma rem_der (t v : ℝ) : HasDerivAt (rem t)
    ((digamma (line (t + v)) - digamma (line t)) * I) v :=
  intervalIntegral.integral_hasDerivAt_right ((psi_cont t).intervalIntegrable _ _)
    (psi_cont t).stronglyMeasurable.stronglyMeasurableAtFilter (psi_cont t).continuousAt

private lemma gamma_shift (t v : ℝ) : Gamma (line (t + v)) =
    Gamma (line t) * exp (rem t v + digamma (line t) * I * v) := by
  let f (x : ℝ) := Gamma (line (t + x)) *
    exp (-(rem t x + digamma (line t) * I * x))
  have hf (x : ℝ) : HasDerivAt f 0 x := by
    have hl : HasDerivAt (fun y : ℝ ↦ line (t + y)) I x := by
      simpa [line] using ((((hasDerivAt_id' x).const_add t).ofReal_comp.mul_const I).const_add 2)
    have hg := (differentiableAt_Gamma (line (t + x)) (fun m he ↦ by
      have := congrArg re he
      simp at this
      linarith)).hasDerivAt.comp x hl
    have hd := ((rem_der t x).add
      ((hasDerivAt_id' x).ofReal_comp.const_mul (digamma (line t) * I))).neg.cexp
    convert! (hg.mul hd) using 1
    have hn := Gamma_ne_zero_of_re_pos (by simp : 0 < (line (t + x)).re)
    simp only [digamma, logDeriv_apply, Function.comp_apply, ofReal_one]
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun x ↦ (hf x).differentiableAt)
    (fun x ↦ (hf x).deriv) v 0
  simp only [f, add_zero, ofReal_zero, mul_zero, show rem t 0 = 0 by simp [rem],
    exp_zero, div_one, exp_neg, ← div_eq_mul_inv] at h
  exact (div_eq_iff (exp_ne_zero _)).mp h

/-! ### Simultaneous recurrence of the Dirichlet phases -/

private def freq (n : ℕ) : ℝ := Real.log (n + 1 : ℝ)

private def wave (t : ℝ) (n : ℕ) := exp (-2 * I * freq n * t)

@[simp] private lemma wave_norm (t : ℝ) (n : ℕ) : ‖wave t n‖ = 1 := by
  simp [wave, norm_exp]

-- Differences of widely separated indices in a convergent subsequence make all phases
-- return to one simultaneously.
private lemma recurrence : ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
    ∀ n, Tendsto (fun k ↦ wave (T k) n) atTop (𝓝 1) := by
  have hc : IsCompact {f : ℕ → ℂ | ∀ n, f n ∈ sphere 0 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_sphere _ _
  obtain ⟨f, hf, p, hp, hl⟩ := hc.tendsto_subseq (x := fun k ↦ wave k)
    (fun k n ↦ by simp)
  refine ⟨fun k ↦ (p (p k + k) : ℝ) - p k, ?_, fun n ↦ ?_⟩
  · apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro k
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hp.id_le (p k + k)
  have hn : f n ≠ 0 := norm_ne_zero_iff.mp (by
    have := hf n
    simp at this
    simp [this])
  have h := tendsto_pi_nhds.mp hl n
  have h' : Tendsto (fun k ↦ p k + k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_left k (p k)) tendsto_id
  simpa only [Function.comp_def, wave, ofReal_sub, mul_sub, exp_sub, div_self hn] using!
    (h.comp h').div h hn

private def wt (n : ℕ) : ℝ := 1 / (n + 1 : ℝ) ^ 4

private lemma wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity

private lemma weights : Summable wt := by
  unfold wt
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4))

private def Z (v : ℝ) := riemannZeta (2 * line v)

private lemma z_series (v : ℝ) : Z v = ∑' n, (wt n : ℂ) * wave v n := by
  rw [Z, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num [line])]
  refine tsum_congr fun n ↦ ?_
  have hn : (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : n + 1 ≠ 0)
  have he : (freq n : ℂ) = log (n + 1 : ℂ) := by
    rw [freq, ofReal_log (by positivity)]
    push_cast
    rfl
  unfold wt wave
  push_cast
  rw [he, cpow_def_of_ne_zero hn, show ((n : ℂ) + 1) ^ (4 : ℕ) =
    exp (log (n + 1 : ℂ) * 4) by
      rw [← cpow_ofNat, cpow_def_of_ne_zero hn]]
  simp only [one_div, ← exp_neg, ← exp_add, line]
  congr 1
  ring

private lemma z_bound (v : ℝ) : ‖Z v‖ ≤ ∑' n, wt n := by
  have h : (fun n ↦ ‖(wt n : ℂ) * wave v n‖) = wt := by
    ext n
    simp [abs_of_pos (wt_pos n)]
  rw [z_series]
  exact (norm_tsum_le_tsum_norm (h.symm ▸ weights)).trans_eq (by rw [h])

private lemma z_cont : Continuous Z := by
  exact continuous_iff_continuousAt.mpr fun v ↦
    (differentiableAt_riemannZeta (s := 2 * line v) (fun h ↦ by
      have := congrArg re h
      norm_num [line] at this)).continuousAt.comp
        (f := fun t ↦ 2 * line t) (by unfold line; fun_prop)

private lemma z_limit {T : ℕ → ℝ}
    (hT : ∀ n, Tendsto (fun k ↦ wave (T k) n) atTop (𝓝 1)) (v : ℝ) :
    Tendsto (fun k ↦ Z (T k + v)) atTop (𝓝 (Z v)) := by
  simp only [z_series]
  refine tendsto_tsum_of_dominated_convergence weights (fun n ↦ ?_)
    (Eventually.of_forall fun k n ↦ by simp [abs_of_pos (wt_pos n)])
  simpa only [wave, ofReal_add, mul_add, exp_add, one_mul] using
    ((hT n).mul_const (wave v n)).const_mul (wt n : ℂ)

/-! ### Normalized translates of the factors in ξ -/

private def fac (a t v : ℝ) := 1 + (v : ℂ) * I / (line t - a)

private lemma den (a t : ℝ) (ha : a ≤ 1) : 1 ≤ ‖line t - a‖ :=
  le_trans (by simp; linarith) (re_le_norm _)

private lemma fac_bound (a t v : ℝ) (ha : a ≤ 1) :
    ‖fac a t v‖ ≤ Real.exp |v| := by
  apply (norm_add_le _ _).trans
  rw [norm_one, norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  linarith [div_le_self (abs_nonneg v) (den a t ha), Real.add_one_le_exp |v|]

private lemma fac_lim (a v : ℝ) : Tendsto (fun t ↦ fac a t v) atTop (𝓝 1) := by
  have h : Tendsto (fun t ↦ ‖line t - a‖) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun t ↦ by simpa [line] using im_le_norm (line t - a))
      tendsto_id
  have h' : Tendsto (fun t ↦ (v : ℂ) * I / (line t - a)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div]
    exact tendsto_const_nhds.div_atTop h
  simpa [fac] using h'.const_add 1

private def W (t v : ℝ) :=
  fac 0 t v * fac (1 / 2) t v * exp (rem t v) * Z (t + v)

private lemma W_cont (t : ℝ) : Continuous (W t) := by
  have hr : Continuous (rem t) :=
    continuous_iff_continuousAt.mpr fun x ↦ (rem_der t x).continuousAt
  have hz := z_cont
  unfold W fac
  fun_prop

private lemma W_limit {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    (hT : ∀ n, Tendsto (fun k ↦ wave (T k) n) atTop (𝓝 1)) (v : ℝ) :
    Tendsto (fun k ↦ W (T k) v) atTop (𝓝 (Z v)) := by
  have hr : Tendsto (fun t ↦ rem t v) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t ↦ rem_bound t v) (by simpa using err_small.mul_const (v ^ 2))
  simpa only [W, Function.comp_def, exp_zero, one_mul] using!
    ((((fac_lim 0 v).mul (fac_lim (1 / 2) v)).mul hr.cexp).comp ht).mul (z_limit hT v)

/-! ### Gaussian transforms and locally uniform convergence -/

private def K (b : ℝ) (z : ℂ) (v : ℝ) := exp (-(b : ℂ) * v ^ 2 + z * v)

private lemma K_norm (b : ℝ) (z : ℂ) (v : ℝ) :
    ‖K b z v‖ = Real.exp (-b * v ^ 2 + z.re * v) := by
  rw [K, norm_exp]
  simp [sq]

private def transform (b : ℝ) (f : ℝ → ℂ) (z : ℂ) := ∫ v : ℝ, K b z v * f v

private def M : ℝ := ∑' n, wt n

private lemma M_pos : 0 < M := weights.tsum_pos (fun n ↦ (wt_pos n).le) 0 (wt_pos 0)

private def major (b R v : ℝ) := Real.exp (-b * v ^ 2 + R * |v|)

private lemma K_int {b : ℝ} (hb : 0 < b) (z : ℂ) : Integrable (K b z) := by
  simpa only [K, add_zero] using!
    integrable_cexp_quadratic (by simpa using hb : 0 < (b : ℂ).re) z 0

private lemma major_int {b : ℝ} (hb : 0 < b) (R : ℝ) : Integrable (major b R) := by
  apply ((K_int hb (R : ℂ)).norm.add (K_int hb (-R : ℂ)).norm).mono'
    (Continuous.aestronglyMeasurable (by unfold major; fun_prop))
  refine ae_of_all _ fun v ↦ ?_
  simp only [major, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply,
    K_norm, ofReal_re, neg_re]
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h, mul_neg, ← neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

private def Controlled (b : ℝ) (f : ℝ → ℂ) :=
  Continuous f ∧ ∀ v : ℝ, ‖f v‖ ≤ Real.exp (b / 2 * v ^ 2 + 2 * |v|) * M

private lemma control_W {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in atTop, Controlled b (W t) := by
  filter_upwards [err_small.eventually (gt_mem_nhds (half_pos hb))] with t ht
  refine ⟨W_cont t, fun v ↦ ?_⟩
  simp only [W, norm_mul, norm_exp]
  rw [add_comm (b / 2 * v ^ 2), two_mul, Real.exp_add, Real.exp_add]
  refine mul_le_mul ?_ (z_bound _) (norm_nonneg _) (by positivity)
  refine mul_le_mul (mul_le_mul (fac_bound 0 t v (by norm_num))
    (fac_bound (1 / 2) t v (by norm_num)) (norm_nonneg _) (by positivity)) ?_
    (Real.exp_pos _).le (by positivity)
  exact Real.exp_le_exp.mpr ((re_le_norm _).trans ((rem_bound t v).trans
    (mul_le_mul_of_nonneg_right ht.le (sq_nonneg _))))

private lemma control_Z {b : ℝ} (hb : 0 < b) : Controlled b Z := by
  refine ⟨z_cont, fun v ↦ (z_bound v).trans (le_mul_of_one_le_left M_pos.le ?_)⟩
  exact Real.one_le_exp_iff.mpr (by positivity)

private lemma k_bound {b R v : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖K b z v‖ ≤ major b R v := by
  rw [K_norm, major, Real.exp_le_exp]
  have h : z.re * v ≤ R * |v| := (le_abs_self (z.re * v)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_re_le_norm z).trans hz) (abs_nonneg v))
  exact add_le_add_right h _

private lemma maj_bound {b : ℝ} {f : ℝ → ℂ} (hf : Controlled b f) (R v : ℝ) :
    major b R v * ‖f v‖ ≤ major (b / 2) (R + 2) v * M := by
  refine (mul_le_mul_of_nonneg_left (hf.2 v) (Real.exp_pos _).le).trans_eq ?_
  unfold major
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma kf_int {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ} (hf : Controlled b f) (z : ℂ) :
    Integrable fun v ↦ K b z v * f v := by
  have hc := hf.1
  refine ((major_int (half_pos hb) (‖z‖ + 2)).mul_const M).mono'
    (Continuous.aestronglyMeasurable (by unfold K; fun_prop)) (ae_of_all _ fun v ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (k_bound le_rfl) (norm_nonneg _)).trans (maj_bound hf _ _)

private lemma entire {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ} (hf : Controlled b f) :
    Differentiable ℂ (transform b f) := by
  intro z
  let R := ‖z‖ + 1
  have hs : {w : ℂ | ‖w‖ < R} ∈ 𝓝 z :=
    continuous_norm.continuousAt (gt_mem_nhds (by unfold R; linarith))
  have hc := hf.1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w v ↦ K b w v * f v) (F' := fun w v ↦ K b w v * v * f v) hs
    (Eventually.of_forall fun w ↦ (kf_int hb hf w).aestronglyMeasurable)
    (kf_int hb hf z) (Continuous.aestronglyMeasurable (by unfold K; fun_prop))
    (ae_of_all _ fun v w hw ↦ ?_) ((major_int (half_pos hb) (R + 1 + 2)).mul_const M)
    (ae_of_all _ fun v w _ ↦ ?_)).2.differentiableAt
  · simp only [norm_mul, norm_real, Real.norm_eq_abs]
    apply le_trans _ (maj_bound hf (R + 1) v)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_mul (k_bound (le_of_lt hw)) (le_trans (by linarith)
      (Real.add_one_le_exp |v|)) (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    unfold major
    rw [← Real.exp_add]
    congr 1
    ring
  · simpa only [K, one_mul] using!
      ((((hasDerivAt_id' w).mul_const (v : ℂ)).const_add (-(b : ℂ) * v ^ 2)).cexp.mul_const
        (f v))

private lemma local_limit {b : ℝ} (hb : 0 < b) {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    (hT : ∀ n, Tendsto (fun k ↦ wave (T k) n) atTop (𝓝 1)) :
    TendstoLocallyUniformly (fun k ↦ transform b (W (T k))) (transform b Z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hs : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
  have hc : ∀ᶠ p in l, Controlled b (W (T p.1)) :=
    (ht.comp tendsto_fst).eventually (control_W hb)
  have h : Tendsto (fun p : ℕ × ℂ ↦ transform b (W (T p.1)) p.2) l (𝓝 (transform b Z z)) := by
    unfold transform
    refine tendsto_integral_filter_of_dominated_convergence _
      (hc.mono fun p hp ↦ (kf_int hb hp p.2).aestronglyMeasurable) ?_
      ((major_int (half_pos hb) (‖z‖ + 1 + 2)).mul_const M) (ae_of_all _ fun v ↦ ?_)
    · filter_upwards [hc, hs.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with p hp hz
      refine ae_of_all _ fun v ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (k_bound hz.le) (norm_nonneg _)).trans
        (maj_bound hp _ _)
    · exact ((continuous_iff_continuousAt.mp
        (show Continuous fun w ↦ K b w v by unfold K; fun_prop) z).tendsto.comp hs).mul
        ((W_limit ht hT v).comp tendsto_fst)
  have h' := ((entire hb (control_Z hb)).continuous.continuousAt (x := z)).tendsto.comp hs
  refine Metric.uniformity_basis_dist.tendsto_right_iff.mpr fun ε hε ↦ ?_
  exact (h'.dist h).eventually (gt_mem_nhds (by simpa using hε))

/-! ### The Dirichlet series obtained by dividing out the Gaussian transform of 1 -/

private def root (b : ℝ) := ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)

private lemma root_ne {b : ℝ} (hb : 0 < b) : root b ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    (ofReal_ne_zero.mpr hb.ne')))

private lemma gauss {b : ℝ} (hb : 0 < b) (z : ℂ) :
    (∫ v, K b z v) = root b * exp (z ^ 2 / (4 * b)) := by
  simpa [K, root, div_neg] using integral_cexp_quadratic
    (show (-(b : ℂ)).re < 0 by simpa using hb) z 0

private def term (b : ℝ) (z : ℂ) (n : ℕ) :=
  (wt n : ℂ) * exp (-((freq n : ℂ) ^ 2) / b - z * I * freq n / b)

private def D (b : ℝ) (z : ℂ) :=
  transform b Z z / (root b * exp (z ^ 2 / (4 * b)))

private lemma D_eq {b : ℝ} (hb : 0 < b) (z : ℂ) :
    D b z = ∑' n, term b z n := by
  let g (n : ℕ) (v : ℝ) := K b z v * ((wt n : ℂ) * wave v n)
  have hg (n : ℕ) : g n = fun v ↦ (wt n : ℂ) * K b (z - 2 * I * freq n) v := by
    funext v
    unfold g K wave
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  have hgi (n : ℕ) : Integrable (g n) := by
    rw [hg]
    exact (K_int hb _).const_mul _
  have hgs : Summable fun n ↦ ∫ v, ‖g n v‖ := by
    simp only [g, norm_mul, norm_real, Real.norm_eq_abs, wave_norm, mul_one,
      abs_of_pos (wt_pos _), integral_mul_const]
    exact weights.mul_left _
  rw [D, transform, show (fun v ↦ K b z v * Z v) = (fun v ↦ ∑' n, g n v) by
    funext v
    rw [z_series, ← tsum_mul_left],
    ← integral_tsum_of_summable_integral_norm hgi hgs, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [hg, integral_const_mul, gauss hb, term, div_eq_iff (mul_ne_zero (root_ne hb)
    (exp_ne_zero _))]
  have he : (z - 2 * I * freq n) ^ 2 / (4 * b) =
      -((freq n : ℂ) ^ 2) / b - z * I * freq n / b + z ^ 2 / (4 * b) := by
    have hn := ofReal_ne_zero.mpr hb.ne'
    field_simp
    ring_nf
    simp [I_sq]
    ring
  rw [he, exp_add]
  ring

private lemma term_norm {b : ℝ} (hb : 0 < b) (z : ℂ) (n : ℕ) :
    ‖term b z n‖ ≤ wt n * Real.exp (‖z‖ ^ 2 / b) := by
  rw [term, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos _), norm_exp]
  apply mul_le_mul_of_nonneg_left _ (wt_pos n).le
  rw [Real.exp_le_exp, sub_re, div_ofReal_re, div_ofReal_re, ← sub_div]
  simp only [sq, neg_re, mul_re, I_re, I_im, mul_one, ofReal_re, ofReal_im, mul_zero, sub_zero]
  apply div_le_div_of_nonneg_right _ hb.le
  nlinarith [sq_nonneg (freq n - z.im), sq_nonneg (freq n), sq_nonneg z.re,
    Complex.sq_norm z, Complex.normSq_apply z]

private lemma term_sum {b : ℝ} (hb : 0 < b) (z : ℂ) :
    Summable (term b z) :=
  Summable.of_norm_bounded (weights.mul_right _) (term_norm hb z)

private lemma D_bound {b : ℝ} (hb : 0 < b) (z : ℂ) :
    ‖D b z‖ ≤ M * Real.exp (‖z‖ ^ 2 / b) := by
  rw [D_eq hb, M, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (term_sum hb z).norm).trans
    ((term_sum hb z).norm.tsum_le_tsum (term_norm hb z) (weights.mul_right _))

private lemma D_zero {b : ℝ} (hb : 0 < b) : 1 < (D b 0).re := by
  rw [D_eq hb, Complex.re_tsum (term_sum hb 0)]
  have h (n : ℕ) : 0 < (term b 0 n).re := by
    simp only [term, zero_mul, zero_div, sub_zero]
    rw [← ofReal_pow, ← ofReal_neg, ← ofReal_div, ← ofReal_exp, ← ofReal_mul, ofReal_re]
    exact mul_pos (wt_pos _) (Real.exp_pos _)
  have hs := reCLM.summable (term_sum hb 0)
  have hl : ∑ n ∈ Finset.range 2, (term b 0 n).re ≤ ∑' n, (term b 0 n).re :=
    hs.sum_le_tsum _ (fun n _ ↦ (h n).le)
  apply lt_of_lt_of_le _ hl
  rw [Finset.sum_range_succ, Finset.sum_range_one, show term b 0 0 = 1 by simp [term, freq, wt]]
  simpa using h 1

private lemma D_lim {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ D b (-x * I)) atTop (𝓝 1) := by
  let a (x : ℝ) (n : ℕ) := -freq n ^ 2 / b - x * freq n / b
  have he (x : ℝ) (n : ℕ) :
      term b (-x * I) n = (wt n : ℂ) * (Real.exp (a x n) : ℂ) := by
    simp [a, term, ofReal_exp, mul_assoc]
  simp_rw [D_eq hb, he]
  have hs : (∑' n : ℕ, if n = 0 then (1 : ℂ) else 0) = 1 := by simp
  rw [← hs]
  refine tendsto_tsum_of_dominated_convergence weights (fun n ↦ ?_) ?_
  · split_ifs with hn
    · subst n
      simp [wt, a, freq]
    have hp : 0 < freq n := Real.log_pos (by
      have : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith)
    have ha : Tendsto (fun x ↦ a x n) atTop atBot := by
      refine tendsto_atBot.2 fun r ↦ ?_
      filter_upwards [((tendsto_id.atTop_mul_const hp).atTop_div_const hb).eventually
        (eventually_ge_atTop (-freq n ^ 2 / b - r))] with x hx
      exact sub_le_comm.mp hx
    simpa using (tendsto_ofReal_iff.mpr (Real.tendsto_exp_atBot.comp ha)).const_mul (wt n : ℂ)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx n
  have hn : 0 ≤ freq n := Real.log_nonneg (by simp)
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos _),
    abs_of_pos (Real.exp_pos _)]
  unfold a
  exact mul_le_of_le_one_right (wt_pos n).le (Real.exp_le_one_iff.mpr
    (sub_nonpos.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (sq_nonneg _)) hb.le) (by positivity))))

/-! ### The third difference of the logarithm of a zero-free function -/

private lemma quadratic_identity {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0)
    (hbound : ∀ z, ‖f z‖ ≤ M * Real.exp (‖z‖ ^ 2 / b)) (z : ℂ) :
    f (3 * z) * f z ^ 3 = f 0 * f (2 * z) ^ 3 := by
  obtain ⟨g, hg0, hg⟩ := (hf.deriv.div hf hn).isExactOn_univ.with_val_at 0 0
  have hd (w : ℂ) : HasDerivAt g (deriv f w / f w) w := hg w trivial
  have hdiff : Differentiable ℂ g := fun w ↦ (hd w).differentiableAt
  have he (w : ℂ) : f w = f 0 * exp (g w) := by
    have ha (v : ℂ) : HasDerivAt (fun u ↦ f u / exp (g u)) 0 v := by
      convert! (hf v).hasDerivAt.div (hd v).cexp (exp_ne_zero _) using 1
      have := hn v
      field_simp
      ring
    apply (div_eq_iff (exp_ne_zero _)).mp
    simpa [hg0] using is_const_of_deriv_eq_zero (fun v ↦ (ha v).differentiableAt)
      (fun v ↦ (ha v).deriv) w 0
  let A := M / ‖f 0‖
  have hp := norm_pos_iff.mpr (hn 0)
  have ha : 0 < A := div_pos M_pos hp
  have hre (w : ℂ) : (g w).re ≤ A + ‖w‖ ^ 2 / b := by
    rw [← Real.exp_le_exp, Real.exp_add]
    have h := hbound w
    rw [he w, norm_mul, norm_exp, mul_comm, ← le_div_iff₀ hp, ← div_mul_eq_mul_div] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp A])
      (Real.exp_pos _).le)
  have hO : Asymptotics.IsBigO (Bornology.cobounded ℂ) g (fun w ↦ w ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2 * (A + 4 / b), ?_⟩
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with w hw
    have hw' : 0 < ‖w‖ := by linarith
    have hu : 0 < A + (2 * ‖w‖) ^ 2 / b := by positivity
    have hh := borelCaratheodory_zero hu hdiff.differentiableOn (R := 2 * ‖w‖)
      (fun v hv ↦ (hre v).trans (by
        have hv' := mem_ball_zero_iff.mp hv
        gcongr)) (by positivity) (z := w) (mem_ball_zero_iff.mpr (by linarith)) hg0
    refine hh.trans ?_
    rw [norm_pow, show 2 * ‖w‖ - ‖w‖ = ‖w‖ by ring, mul_div_cancel_right₀ _ hw'.ne']
    have hA := mul_le_mul_of_nonneg_left (one_le_pow₀ hw (n := 2)) ha.le
    rw [mul_assoc 2 (A + 4 / b), add_mul, div_mul_eq_mul_div 4 b, mul_pow]
    norm_num
    linarith
  obtain ⟨p, hp', hg'⟩ := hdiff.exists_eq_polynomial_eval_of_isBigO_pow hO
  have hi : g (3 * z) + 3 * g z = g 0 + 3 * g (2 * z) := by
    rw [hg']
    simp only [Polynomial.eval_eq_sum_range' (show p.natDegree < 3 by omega),
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hg0, zero_add] at hi
  rw [he (3 * z), he z, he (2 * z), mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul]
  push_cast
  rw [← hi, exp_add]
  ring

private lemma limit_zero {b : ℝ} (hb : 0 < b) :
    ∃ z, transform b Z z = 0 := by
  by_contra! hn
  have hne (z : ℂ) : D b z ≠ 0 :=
    div_ne_zero (hn z) (mul_ne_zero (root_ne hb) (exp_ne_zero _))
  have hd : Differentiable ℂ (D b) := by
    exact (entire hb (control_Z hb)).div (by fun_prop) fun z ↦
      mul_ne_zero (root_ne hb) (exp_ne_zero _)
  have hl (c : ℝ) (hc : 0 < c) :
      Tendsto (fun x : ℝ ↦ D b (c * (-x * I))) atTop (𝓝 1) := by
    simpa [Function.comp_def, mul_assoc] using
      (D_lim hb).comp (tendsto_id.const_mul_atTop hc)
  have h₁ := (hl 3 (by norm_num)).mul ((D_lim hb).pow 3)
  have h₂ := ((hl 2 (by norm_num)).pow 3).const_mul (D b 0)
  have he := tendsto_nhds_unique (h₁.congr (fun x ↦ by
    push_cast
    exact quadratic_identity hb hd hne (D_bound hb) (-x * I))) h₂
  have h : D b 0 = 1 := by simpa using he.symm
  simpa [h] using D_zero hb

private lemma limit_ne {b : ℝ} (hb : 0 < b) : transform b Z 0 ≠ 0 := by
  intro h
  have he : D b 0 = 0 := by simp [D, h]
  have := D_zero hb
  norm_num [he] at this

/-! ### Gaussian convolution of the time-zero deformation -/

private def q (t : ℝ) : ℂ := 4 * t - 7 * I

private lemma q_xi (t : ℝ) : 8 * H 0 (q t) = riemannXi (2 * line t) := by
  rw [eight_mul_H_zero_eq_riemannXi]
  congr 1
  unfold line q
  ring_nf
  simp [I_sq]
  ring

private def env (u : ℝ) : ℂ := phi u * cos (q 0 * u)

-- Since ξ(4) is nonzero, the integral for H at time zero and argument -7i cannot have
-- been assigned zero by the convention for nonintegrable functions.
private lemma env_int : IntegrableOn env (Ioi 0) := by
  by_contra hn
  have hz : H 0 (q 0) = 0 := by
    simpa [H, env] using integral_undef hn
  apply riemannXi_ne_zero_of_one_le_re (s := 2 * line 0) (by norm_num [line])
  rw [← q_xi, hz, mul_zero]

private lemma env_cos (u : ℝ) :
    ‖cos (q 0 * u)‖ = Real.cosh (7 * u) := by
  rw [show q 0 * (u : ℂ) = ↑(-(7 * u)) * I by unfold q; push_cast; ring,
    cos_mul_I, ← ofReal_cosh, norm_real, Real.norm_eq_abs, Real.cosh_neg,
    abs_of_pos (Real.cosh_pos _)]

private lemma cos_bound (t u : ℝ) :
    ‖cos (q t * u)‖ ≤ ‖cos (q 0 * u)‖ := by
  rw [env_cos, cos, norm_div, norm_ofNat, Real.cosh_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (norm_add_le _ _).trans
  simp [norm_exp, q]

private lemma joint_int {b : ℝ} (hb : 0 < b) (a : ℂ) (t : ℝ) :
    Integrable (Function.uncurry fun v u : ℝ ↦
      K b a v * ((phi u : ℂ) * cos (q (t + v) * u)))
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hd (u : ℝ) : cos (q 0 * u) ≠ 0 :=
    norm_pos_iff.mp (by rw [env_cos]; exact Real.cosh_pos _)
  let r (p : ℝ × ℝ) := cos (q (t + p.1) * p.2) / cos (q 0 * p.2)
  have hc : Continuous r := by
    exact Continuous.div (by unfold q; fun_prop) (by unfold q; fun_prop) fun p ↦ hd _
  have hr (p : ℝ × ℝ) : ‖r p‖ ≤ 1 := by
    unfold r
    rw [norm_div]
    exact div_le_one_of_le₀ (cos_bound _ _) (norm_nonneg _)
  refine (((K_int hb a).mul_prod env_int).mul_bdd hc.aestronglyMeasurable
    (ae_of_all _ hr)).congr (ae_of_all _ fun p ↦ ?_)
  simp only [Function.uncurry, r, env]
  field_simp [hd]

private lemma shift_gauss {b : ℝ} (hb : 0 < b) (a : ℂ) (t : ℝ) (u : ℂ) :
    exp (q t * u * I) * (∫ v, K b (a + 4 * u * I) v) =
      root b * exp (a ^ 2 / (4 * b)) * exp (-4 / (b : ℂ) * u ^ 2) *
        exp ((q t + 2 * a / b) * u * I) := by
  rw [gauss hb, mul_left_comm, mul_assoc (root b), mul_assoc (root b),
    ← exp_add, ← exp_add, ← exp_add]
  congr 2
  have hn := ofReal_ne_zero.mpr hb.ne'
  field_simp
  ring_nf
  simp [I_sq]
  ring

private lemma gauss_cos {b : ℝ} (hb : 0 < b) (a : ℂ) (t : ℝ) (u : ℂ) :
    (∫ v : ℝ, K b a v * cos (q (t + v) * u)) =
      root b * exp (a ^ 2 / (4 * b)) * exp (-4 / (b : ℂ) * u ^ 2) *
        cos ((q t + 2 * a / b) * u) := by
  have he (v : ℝ) (w : ℂ) : K b a v * exp (q (t + v) * w * I) =
      exp (q t * w * I) * K b (a + 4 * w * I) v := by
    unfold K q
    rw [← exp_add, ← exp_add, ofReal_add]
    congr 1
    ring
  have hc (x : ℂ) : cos (x * u) = (exp (x * u * I) + exp (x * -u * I)) / 2 := by
    rw [cos, mul_neg]
  simp_rw [hc, ← mul_div_assoc, mul_add, he]
  rw [integral_div, integral_add ((K_int hb _).const_mul _) ((K_int hb _).const_mul _),
    integral_const_mul, integral_const_mul, shift_gauss hb, shift_gauss hb, neg_sq]

private lemma heat {b : ℝ} (hb : 0 < b) (a : ℂ) (t : ℝ) :
    (∫ v : ℝ, K b a v * H 0 (q (t + v))) =
      root b * exp (a ^ 2 / (4 * b)) * H (-4 / b) (q t + 2 * a / b) := by
  simp only [H, zero_mul, Real.exp_zero, one_mul, ← integral_const_mul]
  rw [integral_integral_swap (joint_int hb a t)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp_rw [mul_left_comm (K b a _) (phi u : ℂ), integral_const_mul, gauss_cos hb]
  push_cast
  ring

/-! ### Transfer of zeros to negative times -/

private lemma H_line (t : ℝ) :
    H 0 (q t) = line t * (line t - 1 / 2) / 4 *
      exp (log (Real.pi : ℂ) * -line t) * Gamma (line t) * Z t := by
  have h0 : 2 * line t ≠ 0 := fun h ↦ by
    have := congrArg re h
    norm_num [line] at this
  have h1 : 2 * line t ≠ 1 := fun h ↦ by
    have := congrArg re h
    norm_num [line] at this
  have hc : completedRiemannZeta (2 * line t) = Z t * Gammaℝ (2 * line t) :=
    ((div_eq_iff (Gammaℝ_ne_zero_of_re_pos (by norm_num [line]))).mp
      (riemannZeta_def_of_ne_zero h0).symm)
  apply mul_left_cancel₀ (show (8 : ℂ) ≠ 0 by norm_num)
  rw [q_xi, riemannXi_eq_mul_completedRiemannZeta h0 h1, hc, Gammaℝ_def,
    cpow_def_of_ne_zero (show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero),
    show -(2 * line t) / 2 = -line t by ring, show 2 * line t / 2 = line t by ring]
  ring

private lemma shift_line (a t v : ℝ) (ha : a ≤ 1) :
    line (t + v) - a = (line t - a) * fac a t v := by
  have hn := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (den a t ha))
  rw [fac, mul_add, mul_div_cancel₀ _ hn]
  unfold line
  push_cast
  ring

private def drift (t : ℝ) := (digamma (line t) - log (Real.pi : ℂ)) * I

private def scale (t : ℝ) := line t * (line t - 1 / 2) / 4 *
  exp (log (Real.pi : ℂ) * -line t) * Gamma (line t)

private lemma H_shift (t v : ℝ) :
    H 0 (q (t + v)) = scale t * exp (drift t * v) * W t v := by
  have hl : line (t + v) = line t * fac 0 t v := by
    simpa using shift_line 0 t v (by norm_num)
  have hp : line (t + v) - 1 / 2 = (line t - 1 / 2) * fac (1 / 2) t v := by
    simpa using shift_line (1 / 2) t v (by norm_num)
  have he : exp (log (Real.pi : ℂ) * -line (t + v)) *
      exp (rem t v + digamma (line t) * I * v) =
      exp (log (Real.pi : ℂ) * -line t) * exp (drift t * v) * exp (rem t v) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    unfold drift line
    push_cast
    ring
  rw [hl] at he
  rw [H_line, gamma_shift, hp, hl, scale, W]
  linear_combination line t * fac 0 t v * ((line t - 1 / 2) * fac (1 / 2) t v) / 4 *
    Gamma (line t) * Z (t + v) * he

private lemma transfer {b : ℝ} (hb : 0 < b) (t : ℝ) (z : ℂ)
    (hz : transform b (W t) z = 0) :
    H (-4 / b) (q t + 2 * (z - drift t) / b) = 0 := by
  refine (mul_eq_zero.mp (?_ : root b * exp ((z - drift t) ^ 2 / (4 * b)) *
    H (-4 / b) (q t + 2 * (z - drift t) / b) = 0)).resolve_left
    (mul_ne_zero (root_ne hb) (exp_ne_zero _))
  rw [← heat hb, ← mul_zero (scale t), ← hz, transform, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have he : K b (z - drift t) v * exp (drift t * v) = K b z v := by
    rw [K, K, ← exp_add]
    congr 1
    ring
  dsimp only
  rw [H_shift, ← he]
  ring

private lemma negative_im {b : ℝ} (hb : 0 < b) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ z ∈ ball (0 : ℂ) R,
      (q t + 2 * (z - drift t) / b).im < 0 := by
  filter_upwards [psi_top.eventually (eventually_gt_atTop
    (R + (log (Real.pi : ℂ)).re))] with t ht z hz
  have h : z.im < R := (im_le_norm _).trans_lt (mem_ball_zero_iff.mp hz)
  have hd : z.im < (drift t).im := by
    rw [drift, mul_I_im, sub_re]
    linarith
  rw [add_im, div_ofReal_im]
  have hq : (q t).im < 0 := by norm_num [q]
  have hi : (2 * (z - drift t)).im < 0 := by
    rw [two_mul, add_im, sub_im]
    linarith
  linarith [div_neg_of_neg_of_pos hi hb]

/-! ### Hurwitz’s theorem on a ball containing the origin and a zero of the limit -/

private lemma nonreal {b : ℝ} (hb : 0 < b) : ¬ ZerosAllReal (-4 / b) := by
  intro hr
  obtain ⟨T, ht, hT⟩ := recurrence
  obtain ⟨z, hz⟩ := limit_zero hb
  let R := ‖z‖ + 1
  have hd : ∀ᶠ k in atTop, DifferentiableOn ℂ (transform b (W (T k))) (ball 0 R) :=
    (ht.eventually (control_W hb)).mono fun k hk ↦ (entire hb hk).differentiableOn
  have hn : ∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℂ) R, transform b (W (T k)) w ≠ 0 := by
    filter_upwards [ht.eventually (negative_im hb R)] with k hk w hw he
    exact (hk w hw).ne (hr _ (transfer hb _ _ he))
  have h := (local_limit hb ht hT).tendstoLocallyUniformlyOn.ne_zero_of_exists_ne_zero
    hd isOpen_ball (convex_ball _ _).isPreconnected hn
    ⟨0, mem_ball_self (by unfold R; positivity), limit_ne hb⟩
  exact h z (mem_ball_zero_iff.mpr (lt_add_one _)) hz

end

/-- **Nonreal zeros of the de Bruijn–Newman deformation at negative times.** For every real
$\lambda < 0$, not every zero of the de Bruijn–Newman deformation $H_\lambda$ is real: there is
a complex $z$ with $H_\lambda(z) = 0$ and nonzero imaginary part.

Source: Rodgers and Tao, *The de Bruijn--Newman constant is
non-negative*, Forum Math. Pi 8 (2020): at every negative deformation
time, `H` has a nonreal zero. Known literature result; its proof is
not supplied here. -/
public theorem rodgersTaoNegativeTime_wanted :
    ∀ lam : ℝ, lam < 0 → ¬ ZerosAllReal lam := by
  intro lam hlam
  have hb : 0 < -4 / lam := div_pos_of_neg_of_neg (by norm_num) hlam
  simpa only [div_div_cancel₀ (show (-4 : ℝ) ≠ 0 by norm_num)] using nonreal hb

end MathlibExt.NumberTheory.DeBruijnNewmanWanted
