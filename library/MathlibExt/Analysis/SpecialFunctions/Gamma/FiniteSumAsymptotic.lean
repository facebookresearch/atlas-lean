/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.SpecialFunctions.ProdOneSubTendstoExp

/-!
# A finite Gamma-sum asymptotic

An exact integral identity turns the finite sum into a Gamma ratio times an interval
integral. The identity follows by integrating the derivative of `x ^ a * (1 - d * x) ^ n`
and telescoping with the functional equation for Gamma. Euler's limit formula and
log-convexity control the ratio, and dominated convergence controls the integral.
-/

open Set Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace Real

private def gammaWeight (a : ℝ) (n : ℕ) : ℝ := Real.Gamma (a + n) / (n.factorial : ℝ)

private def gammaKernel (a d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ (a - 1) * (1 - d * x) ^ n

private theorem gammaWeight_step {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((n : ℝ) + 1) * gammaWeight a (n + 1) = (a + n) * gammaWeight a n := by
  unfold gammaWeight
  have hne : a + (n : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul]
  rw [← add_assoc, Real.Gamma_add_one hne]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem gamma_factorial_product {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma a * (∏ j ∈ Finset.range (n + 1), (a + j)) = Real.Gamma (a + n + 1) := by
  induction n with
  | zero => simp [Real.Gamma_add_one ha.ne', mul_comm]
  | succ n ih =>
    have h : a + (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one h, mul_comm]

private theorem gamma_ratio_tendsto_fixed {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Real.Gamma (a + n + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ a))
      atTop (𝓝 1) := by
  have hp : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have ht := (tendsto_const_nhds (x := Real.Gamma a)).div (Real.GammaSeq_tendsto_Gamma a) hp
  rw [div_self hp] at ht
  refine ht.congr ?_
  intro n
  simp only [Pi.div_apply, Real.GammaSeq]
  rw [div_div_eq_mul_div, gamma_factorial_product ha, mul_comm ((n : ℝ) ^ a)]

private theorem finiteGammaKernel_integrable {a : ℝ} (ha : 0 < a) (d : ℝ) (n : ℕ) :
    IntervalIntegrable (gammaKernel a d n) volume 0 1 := by
  have hr : IntervalIntegrable (fun x : ℝ => x ^ (a - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hc : Continuous (fun x : ℝ => (1 - d * x) ^ n) := by fun_prop
  exact hr.mul_continuousOn hc.continuousOn

private theorem gammaKernel_scale (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x in (0 : ℝ)..1, x ^ (a - 1) * Real.exp (-b * x)) =
      b ^ (-a) * (∫ x in (0 : ℝ)..b, x ^ (a - 1) * Real.exp (-x)) := by
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => x ^ (a - 1) * Real.exp (-x)) (a := 0) (b := 1) hb.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hscale
  have hcompare :
      (∫ x in (0 : ℝ)..1, (b * x) ^ (a - 1) * Real.exp (-(b * x))) =
        b ^ (a - 1) * ∫ x in (0 : ℝ)..1, x ^ (a - 1) * Real.exp (-b * x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    change (b * x) ^ (a - 1) * Real.exp (-(b * x)) =
      b ^ (a - 1) * (x ^ (a - 1) * Real.exp (-b * x))
    rw [Real.mul_rpow hb.le hx.1, neg_mul, mul_assoc]
  rw [hcompare] at hscale
  have hf : b ^ (-a) = (b ^ (a - 1))⁻¹ * b⁻¹ := by
    calc
      _ = b ^ (-(a - 1) + -(1 : ℝ)) := by congr 1; ring
      _ = b ^ (-(a - 1)) * b ^ (-(1 : ℝ)) := Real.rpow_add hb _ _
      _ = _ := by rw [Real.rpow_neg hb.le, Real.rpow_neg hb.le, Real.rpow_one]
  calc
    _ = (b ^ (a - 1))⁻¹ * (b ^ (a - 1) * ∫ x in (0 : ℝ)..1,
        x ^ (a - 1) * Real.exp (-b * x)) := by field_simp [ne_of_gt (Real.rpow_pos_of_pos hb _)]
    _ = _ := by rw [hscale, ← mul_assoc, ← hf]

private theorem gammaKernel_recurrence {a : ℝ} (ha : 0 < a) (d : ℝ) (n : ℕ) :
    (a + (n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, gammaKernel a d (n + 1) x) -
        ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, gammaKernel a d n x) = (1 - d) ^ (n + 1) := by
  let f := fun x : ℝ => x ^ a * (1 - d * x) ^ (n + 1)
  let f' := fun x : ℝ => (a + (n : ℝ) + 1) * gammaKernel a d (n + 1) x -
    ((n : ℝ) + 1) * gammaKernel a d n x
  have hcont : Continuous f :=
    (Real.continuous_rpow_const ha.le).mul (by fun_prop)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x hx
    have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.1.ne')
    have hl : HasDerivAt (fun t : ℝ => 1 - d * t) (-d) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul d).const_sub 1
    have hm := hp.mul (hl.pow (n + 1))
    have he : x ^ a = x ^ (a - 1) * x := by
      rw [Real.rpow_sub_one hx.1.ne', div_mul_cancel₀ _ hx.1.ne']
    convert hm using 1
    dsimp [f', gammaKernel]
    simp only [Nat.cast_succ, he, pow_succ]
    ring
  have hleft := (finiteGammaKernel_integrable ha d (n + 1)).const_mul (a + (n : ℝ) + 1)
  have hright := (finiteGammaKernel_integrable ha d n).const_mul ((n : ℝ) + 1)
  have hi : IntervalIntegrable f' volume 0 1 := hleft.sub hright
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont.continuousOn hderiv hi
  dsimp [f', f] at h
  rw [intervalIntegral.integral_sub hleft hright, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simpa [Real.zero_rpow ha.ne'] using h

private theorem finiteGammaSum_eq {a : ℝ} (ha : 0 < a) (d : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), gammaWeight a k * (1 - d) ^ k) =
      (a + n) * gammaWeight a n * (∫ x in (0 : ℝ)..1, gammaKernel a d n x) := by
  induction n with
  | zero =>
    have h : (∫ x in (0 : ℝ)..1, gammaKernel a d 0 x) = 1 / a := by
      simp only [gammaKernel, pow_zero, mul_one]
      rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
        Real.zero_rpow ha.ne', sub_zero]
    simp [h]
    field_simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← gammaKernel_recurrence ha d n]
    push_cast
    have hstep := gammaWeight_step ha n
    linear_combination -(∫ x in (0 : ℝ)..1, gammaKernel a d n x) * hstep

private theorem gamma_add_le_rpow {y t : ℝ} (hy : 0 < y) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.Gamma (y + t) ≤ Real.Gamma y * y ^ t := by
  have hy₁ : 0 < y + 1 := by positivity
  have h := Real.convexOn_log_Gamma.2 (show y ∈ Ioi (0 : ℝ) from hy)
    (show y + 1 ∈ Ioi (0 : ℝ) from hy₁) (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
  simp only [smul_eq_mul, Function.comp_apply] at h
  rw [show (1 - t) * y + t * (y + 1) = y + t by ring, Real.Gamma_add_one hy.ne',
    Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne'] at h
  have h' : Real.log (Real.Gamma (y + t)) ≤ Real.log (Real.Gamma y) + Real.log y * t := by
    calc
      _ ≤ (1 - t) * Real.log (Real.Gamma y) + t * (Real.log y + Real.log (Real.Gamma y)) := h
      _ = _ := by ring
  calc
    _ = Real.exp (Real.log (Real.Gamma (y + t))) :=
      (Real.exp_log (Real.Gamma_pos_of_pos (by positivity))).symm
    _ ≤ Real.exp (Real.log (Real.Gamma y) + Real.log y * t) := Real.exp_le_exp.mpr h'
    _ = _ := by rw [Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hy), Real.rpow_def_of_pos hy]

private def gammaRatio (a : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (a + n + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ a)

private theorem gammaRatio_bounds {a t : ℝ} (ha : 0 < a) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    gammaRatio a n * Real.exp (- (t * Real.log n)) ≤ gammaRatio (a + t) n ∧
      gammaRatio (a + t) n ≤ gammaRatio a n * (1 + (a + 1) / (n : ℝ)) := by
  let N : ℝ := n
  let y : ℝ := a + N + 1
  let z : ℝ := 1 + (a + 1) / N
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast hn
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast (show 1 ≤ n by omega)
  have hy : 0 < y := by dsimp [y]; positivity
  have hy₂ : 2 ≤ y := by dsimp [y]; linarith
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hyz : y = N * z := by dsimp [y, z]; field_simp; ring
  have hpow₀ : 0 < N ^ t := Real.rpow_pos_of_pos hN _
  have hpow₁ : 0 < N ^ a := Real.rpow_pos_of_pos hN _
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hG : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have haeq : a + t + (n : ℝ) + 1 = y + t := by dsimp [y, N]; ring
  have hlow : Real.Gamma y ≤ Real.Gamma (y + t) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn hy₂ (show 2 ≤ y + t by linarith) (by linarith)
  have hup : Real.Gamma (y + t) ≤ Real.Gamma y * (N ^ t * z) := by
    calc
      _ ≤ Real.Gamma y * y ^ t := gamma_add_le_rpow hy ht₀ ht₁
      _ = Real.Gamma y * (N ^ t * z ^ t) := by rw [hyz, Real.mul_rpow hN.le (by linarith)]
      _ ≤ _ := by
        have hh := Real.rpow_le_rpow_of_exponent_le hz ht₁
        rw [Real.rpow_one] at hh
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hpow₀.le) hG.le
  have hexp : Real.exp (- (t * Real.log n)) = (N ^ t)⁻¹ := by
    change Real.exp (- (t * Real.log N)) = _
    rw [Real.exp_neg, Real.rpow_def_of_pos hN, mul_comm]
  change (Real.Gamma y / ((n.factorial : ℝ) * N ^ a)) * Real.exp (-(t * Real.log n)) ≤
      Real.Gamma (a + t + (n : ℝ) + 1) / ((n.factorial : ℝ) * N ^ (a + t)) ∧
    Real.Gamma (a + t + (n : ℝ) + 1) / ((n.factorial : ℝ) * N ^ (a + t)) ≤
      (Real.Gamma y / ((n.factorial : ℝ) * N ^ a)) * z
  rw [haeq, Real.rpow_add hN, hexp]
  constructor
  · calc
      _ = Real.Gamma y / ((n.factorial : ℝ) * (N ^ a * N ^ t)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hlow (by positivity)
  · calc
      _ ≤ (Real.Gamma y * (N ^ t * z)) / ((n.factorial : ℝ) * (N ^ a * N ^ t)) :=
        div_le_div_of_nonneg_right hup (by positivity)
      _ = _ := by field_simp

private theorem gammaRatio_tendsto {a : ℝ} (ha : 0 < a) (α : ℕ → ℝ)
    (hle : ∀ᶠ n in atTop, a ≤ α n) (hlim : Tendsto α atTop (𝓝 a))
    (hrate : Tendsto (fun n => (α n - a) * Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n => gammaRatio (α n) n) atTop (𝓝 1) := by
  have hfixed : Tendsto (gammaRatio a) atTop (𝓝 1) := gamma_ratio_tendsto_fixed ha
  have hneg : Tendsto (fun n => -((α n - a) * Real.log n)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hrate.neg
  have he := (Real.continuous_exp.tendsto 0).comp hneg
  have hl : Tendsto (fun n => gammaRatio a n * Real.exp (-((α n - a) * Real.log n))) atTop
      (𝓝 1) := by
    simpa using hfixed.mul he
  have hzero : Tendsto (fun n : ℕ => (a + 1) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n => gammaRatio a n * (1 + (a + 1) / (n : ℝ))) atTop (𝓝 1) := by
    simpa using hfixed.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hzero)
  have hc : ∀ᶠ n in atTop, gammaRatio a n * Real.exp (-((α n - a) * Real.log n)) ≤
      gammaRatio (α n) n ∧ gammaRatio (α n) n ≤ gammaRatio a n * (1 + (a + 1) / (n : ℝ)) := by
    filter_upwards [hle, hlim.eventually_lt_const (show a < a + 1 by linarith),
      eventually_gt_atTop (0 : ℕ)] with n hn hu hn₀
    simpa only [add_sub_cancel] using
      (gammaRatio_bounds ha (sub_nonneg.mpr hn) (show α n - a ≤ 1 by linarith) hn₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hc.mono fun _ h => h.1)
    (hc.mono fun _ h => h.2)

private theorem eventually_binomial_domain {b : ℝ} (hb : 0 < b) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 b)) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 0 ≤ β n ∧ β n ≤ (n : ℝ) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n in atTop, 0 < β n := hβ.eventually (Ioi_mem_nhds hb)
  filter_upwards [hpos, hβ.eventually_lt_const (show b < b + 1 by linarith),
    hcast.eventually (eventually_ge_atTop (b + 1))] with n h0 h1 hn
  exact ⟨by linarith, h0.le, by linarith⟩

private theorem binomial_tendsto_exp_neg {b : ℝ} (hb : 0 < b) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (1 - β n / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-b))) := by
  let raw (n : ℕ) := β (n + 1) / ((n + 1 : ℕ) : ℝ)
  let a (n : ℕ) (_ : Fin (n + 1)) := max 0 (min (1 / 2) (raw n))
  have hs : Tendsto (fun n => β (n + 1)) atTop (𝓝 b) := hβ.comp (tendsto_add_atTop_nat 1)
  have hsmall : Tendsto raw atTop (𝓝 0) :=
    hs.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hge : ∀ᶠ n in atTop, 0 < β (n + 1) := hs.eventually (Ioi_mem_nhds hb)
  have heq : ∀ᶠ n in atTop, ∀ i : Fin (n + 1), a n i = raw n := by
    filter_upwards [hge, hsmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hn' i
    have hn₀ : 0 ≤ raw n := div_nonneg hn.le (by positivity)
    simp only [a, min_eq_right hn'.le, max_eq_right hn₀]
  have hmax : Tendsto (fun n => ⨆ i : Fin (n + 1), a n i) atTop (𝓝 0) := by
    refine hsmall.congr' ?_
    filter_upwards [heq] with n hn
    simp only [hn, ciSup_const]
  have hsum : Tendsto (fun n => ∑ i : Fin (n + 1), a n i) atTop (𝓝 b) := by
    refine hs.congr' ?_
    filter_upwards [heq] with n hn
    simp only [hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, raw]
    field_simp
  have h := Real.tendsto_prod_one_sub_of_tendsto_iSup_of_tendsto_sum a b
    (fun _ _ => le_max_left _ _) (fun _ _ => max_le (by norm_num) (min_le_left _ _)) hmax hsum
  have ht : Tendsto (fun n : ℕ => (1 - β (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
      atTop (𝓝 (Real.exp (-b))) := by
    refine h.congr' ?_
    filter_upwards [heq] with n hn
    simp only [hn, raw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (tendsto_add_atTop_iff_nat 1).mp ht

private theorem gammaKernel_tendsto_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {α β : ℕ → ℝ} (hαge : ∀ᶠ n in atTop, a ≤ α n) (hα : Tendsto α atTop (𝓝 a))
    (hβ : Tendsto β atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, gammaKernel (α n) (β n / (n : ℝ)) n x) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, x ^ (a - 1) * Real.exp (-b * x))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => x ^ (a - 1))
  · filter_upwards [hαge] with n hn
    rw [uIoc_of_le zero_le_one]
    exact (finiteGammaKernel_integrable (ha.trans_le hn) (β n / (n : ℝ)) n).1.aestronglyMeasurable
  · filter_upwards [hαge, eventually_binomial_domain hb hβ] with n hαn hn
    refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    obtain ⟨hn₀, hβ₀, hβn⟩ := hn
    have hrate₀ : 0 ≤ β n / (n : ℝ) := div_nonneg hβ₀ hn₀.le
    have hrate₁ : β n / (n : ℝ) ≤ 1 := (div_le_one hn₀).mpr hβn
    have hbase : 0 ≤ 1 - β n / (n : ℝ) * x := by
      exact sub_nonneg.mpr ((mul_le_of_le_one_right hrate₀ hx.2).trans hrate₁)
    have hbase' : 1 - β n / (n : ℝ) * x ≤ 1 := sub_le_self _ (mul_nonneg hrate₀ hx.1.le)
    have hrpow : x ^ (α n - 1) ≤ x ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (sub_le_sub_right hαn 1)
    have hx₀ : 0 ≤ x ^ (α n - 1) := Real.rpow_nonneg hx.1.le _
    simp only [gammaKernel, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx₀,
      abs_of_nonneg (pow_nonneg hbase _)]
    exact (mul_le_of_le_one_right hx₀ (pow_le_one₀ hbase hbase')).trans hrpow
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hr : Tendsto (fun n => x ^ (α n - 1)) atTop (𝓝 (x ^ (a - 1))) := by
      simp only [Real.rpow_def_of_pos hx.1]
      exact (Real.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds (x := Real.log x)).mul (hα.sub_const 1))
    have hs := binomial_tendsto_exp_neg (mul_pos hb hx.1) (hβ.mul_const x)
    simpa only [gammaKernel, div_mul_eq_mul_div, neg_mul] using hr.mul hs

/-- **Rescaled Gamma-sum asymptotic for Langmuir birth-death weights.** For
`α > 0` and `β > 0`, let `N₀ ≥ 1` and let `α_seq : ℕ → ℝ` be non-increasing on
`N ≥ N₀` with `α ≤ α_seq N`, `α_seq N → α`, and
`(α_seq N - α) * log N → 0`, and let `β_seq : ℕ → ℝ` satisfy `β_seq N → β`.
Then `N ^ (-α_seq N) * ∑ k ∈ Finset.range (N + 1),
Real.Gamma (α_seq N + k) / k ! * (1 - β_seq N / N) ^ k` tends to
`∫ x in (0 : ℝ)..1, x ^ (α - 1) * Real.exp (-β * x)`, and that integral equals
`β ^ (-α) * ∫ s in (0 : ℝ)..β, s ^ (α - 1) * Real.exp (-s)`, the scaled lower
incomplete gamma function. `Real.Gamma` is the Euler gamma function; the
sequences are modelled on all of `ℕ` with hypotheses above `N₀`, the finite
prefix being irrelevant to the limits.

Rempala and Pawlikowska assume $N_0 \ge 1$ and that $\alpha_N$ is eventually non-increasing;
the statement without those two hypotheses is derived here.

Source: Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for
hybridization reactions on oligonucleotide microarrays", *Journal of Multivariate
Analysis* 99(9) (2008), 2082–2095, https://doi.org/10.1016/j.jmva.2008.02.014;
Section 3 (Lemma 2) of the authors' manuscript https://doi.org/10.48550/arXiv.0802.1192. -/
public theorem langmuir_gamma_sum_asymptotic
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (N₀ : ℕ)
    (α_seq β_seq : ℕ → ℝ)
    (hα_ge : ∀ N, N₀ ≤ N → α ≤ α_seq N)
    (hα_lim : Tendsto α_seq atTop (𝓝 α))
    (hα_rate : Tendsto (fun N => (α_seq N - α) * Real.log N) atTop (𝓝 0))
    (hβ_lim : Tendsto β_seq atTop (𝓝 β)) :
    Tendsto
      (fun N : ℕ => (N : ℝ) ^ (-α_seq N) *
        ∑ k ∈ Finset.range (N + 1),
          Real.Gamma (α_seq N + k) / (Nat.factorial k : ℝ) *
            (1 - β_seq N / N) ^ k)
      atTop
      (𝓝 (∫ x in (0 : ℝ)..1, x ^ (α - 1) * Real.exp (-β * x))) ∧
    (∫ x in (0 : ℝ)..1, x ^ (α - 1) * Real.exp (-β * x)) =
      β ^ (-α) * (∫ s in (0 : ℝ)..β, s ^ (α - 1) * Real.exp (-s)) := by
  refine ⟨?_, gammaKernel_scale α hβ⟩
  -- Only the eventual lower bound and the two limit conditions on `α_seq` are used.
  have hge : ∀ᶠ n in atTop, α ≤ α_seq n := (eventually_ge_atTop N₀).mono hα_ge
  have ht := (gammaRatio_tendsto hα α_seq hge hα_lim hα_rate).mul
    (gammaKernel_tendsto_integral hα hβ hge hα_lim hβ_lim)
  simp only [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hge, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hp : 0 < α_seq n := hα.trans_le hn
  change gammaRatio (α_seq n) n * (∫ x in (0 : ℝ)..1,
      gammaKernel (α_seq n) (β_seq n / (n : ℝ)) n x) =
    (n : ℝ) ^ (-α_seq n) *
      ∑ k ∈ Finset.range (n + 1), gammaWeight (α_seq n) k * (1 - β_seq n / (n : ℝ)) ^ k
  rw [finiteGammaSum_eq hp, gammaRatio, gammaWeight,
    Real.Gamma_add_one (show α_seq n + (n : ℝ) ≠ 0 by positivity), Real.rpow_neg hr.le]
  have hpow : (n : ℝ) ^ α_seq n ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  field_simp

end Real
