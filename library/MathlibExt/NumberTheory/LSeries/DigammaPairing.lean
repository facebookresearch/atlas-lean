/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.PositiveLogDerivative
public import MathlibExt.Analysis.Fourier.TentInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing the logarithmic derivative of xi with a tent

The positivity inequality comes from a line strictly to the right of the
critical line. Moving the integral to real part three lets us evaluate each
term by Fourier inversion.
-/

open Complex MeasureTheory Set Filter Topology ArithmeticFunction RiemannXi
open scoped Real

namespace MetaMathlibExt.Tent

variable {a d c σ : ℝ}

/-- The convolution of a one-sided exponential with the tent at `v`. -/
@[expose] public noncomputable def moment (a c v : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-c * u) * tent a (v - u)

/-- The contribution of the `m`-th von Mangoldt term on the line of real part `σ`. -/
@[expose] public noncomputable def primeTerm (a σ v : ℝ) (m : ℕ) : ℝ :=
  Λ m * Real.exp (-σ * Real.log m) * tent a (v - Real.log m)

/-- The real part of the inverse transform of the logarithmic derivative of xi
multiplied by the tent kernel on the line of real part `σ`. -/
@[expose] public noncomputable def pairing (a σ v : ℝ) : ℝ :=
  (∫ t : ℝ, logDeriv riemannXi (σ + t * I) * weight a v (t * I)).re / (2 * π)

private theorem exp_weight (a v u : ℝ) (z : ℂ) :
    exp (-(z + c) * u) * weight a v z =
      (Real.exp (-c * u) : ℂ) * weight a (v - u) z := by
  rw [weight, weight, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_sub, mul_left_comm,
    mul_left_comm (exp _ : ℂ) (kernel a z), ← exp_add, ← exp_add]
  congr 2
  ring

private theorem integral_div_weight (ha : 0 < a) (v : ℝ) (hp : 0 < d + c) :
    Integrable (fun t : ℝ => 1 / ((d : ℂ) + t * I + c) * weight a v (d + t * I)) ∧
    (∫ t : ℝ, 1 / ((d : ℂ) + t * I + c) * weight a v (d + t * I)) =
      (2 * π : ℂ) * moment a c v := by
  let F := fun t u : ℝ =>
    exp (-((d : ℂ) + t * I + c) * u) * weight a v (d + t * I)
  have hw := (differentiable_weight ha v).continuous
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    have hi := (integrable_weight ha v d).norm.mul_prod
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0)
    apply hi.mono' (by unfold F Function.uncurry; fun_prop)
    filter_upwards with p
    simp only [Function.uncurry, F, norm_mul, norm_exp, mul_re, neg_re, ofReal_im,
      add_re, ofReal_re, I_re, mul_zero, sub_zero, add_zero, mul_comm, le_refl]
  have he (t : ℝ) : (∫ u in Ioi (0 : ℝ), F t u) =
      1 / ((d : ℂ) + t * I + c) * weight a v (d + t * I) := by
    unfold F
    rw [integral_mul_const, integral_exp_mul_complex_Ioi (by simp; linarith)]
    simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
  have he' (u : ℝ) : (∫ t : ℝ, F t u) =
      (2 * π : ℂ) * ↑(Real.exp (-c * u) * tent a (v - u)) := by
    simp only [F, exp_weight, integral_const_mul, integral_weight ha, ofReal_mul]
    ring
  constructor
  · exact hint.integral_prod_left.congr (Eventually.of_forall he)
  · simp_rw [← he, integral_integral_swap hint, he', integral_const_mul,
      integral_complex_ofReal, moment]

private theorem integral_gammaTerm (ha : 0 < a) (v : ℝ) (h : d + σ = 3) (j : ℕ) :
    Integrable (fun t : ℝ => gammaTerm j (σ + (d + t * I)) * weight a v (d + t * I)) ∧
    (∫ t : ℝ, gammaTerm j (σ + (d + t * I)) * weight a v (d + t * I)) =
      (2 * π : ℂ) * ↑(tent a v / (2 * ((j : ℝ) + 1)) - moment a (σ + 2 * (j + 1)) v) := by
  let r := 2 * ((j : ℝ) + 1)
  have hp : 0 < d + (σ + r) := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨hi, he⟩ := integral_div_weight ha v hp
  have hw := (integrable_weight ha v d).const_mul (1 / (r : ℂ))
  have eq (t : ℝ) : gammaTerm j (σ + (d + t * I)) * weight a v (d + t * I) =
      1 / (r : ℂ) * weight a v (d + t * I) -
      1 / ((d : ℂ) + t * I + ↑(σ + r)) * weight a v (d + t * I) := by
    unfold gammaTerm r
    push_cast
    rw [sub_mul]
    congr 3
    ring
  simp_rw [eq]
  refine ⟨hw.sub hi, ?_⟩
  rw [integral_sub hw hi, integral_const_mul, integral_weight ha, he]
  unfold r
  push_cast
  ring

private theorem integral_primeTerm (ha : 0 < a) (v σ d : ℝ) (m : ℕ) :
    Integrable (fun t : ℝ => LSeries.term (fun n => (Λ n : ℂ)) (σ + (d + t * I)) m *
      weight a v (d + t * I)) ∧
    (∫ t : ℝ, LSeries.term (fun n => (Λ n : ℂ)) (σ + (d + t * I)) m *
      weight a v (d + t * I)) = (2 * π : ℂ) * primeTerm a σ v m := by
  by_cases hm : m = 0
  · simp [hm, primeTerm]
  have hm' : 0 < (m : ℝ) := by positivity
  have eq (t : ℝ) : LSeries.term (fun n => (Λ n : ℂ)) (σ + (d + t * I)) m *
      weight a v (d + t * I) =
      (Λ m : ℂ) * ((Real.exp (-σ * Real.log m) : ℂ) *
        weight a (v - Real.log m) (d + t * I)) := by
    rw [LSeries.term_of_ne_zero hm, div_eq_mul_inv, mul_assoc, ← exp_weight,
      cpow_def_of_ne_zero (by exact_mod_cast hm), ← exp_neg,
      ofReal_log hm'.le]
    push_cast
    congr 3
    ring
  simp_rw [eq]
  refine ⟨((integrable_weight ha (v - Real.log m) d).const_mul _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_weight ha, primeTerm]
  push_cast
  ring

private theorem summable_integrals {F : ℕ → ℝ → ℂ} {b : ℕ → ℝ} {g : ℝ → ℝ}
    (hi : ∀ j, Integrable (F j)) (hb : Summable b) (hg : Integrable g)
    (h : ∀ j t, ‖F j t‖ ≤ b j * g t) : Summable (fun j => ∫ t, ‖F j t‖) := by
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
    (hb.mul_right (∫ t, g t))
  intro j
  rw [← integral_const_mul]
  exact integral_mono (hi j).norm (hg.const_mul _) (h j)

private theorem pairing_shift (ha : 0 < a) (hRH : RiemannHypothesis) (hs : 1 / 2 < σ)
    (hd : 0 ≤ d) (h : d + σ = 3) (v : ℝ) :
    pairing a σ v =
      (∫ t : ℝ, logDeriv riemannXi (σ + (d + t * I)) * weight a v (d + t * I)).re / (2 * π) := by
  obtain ⟨C, hC, hb⟩ := logDeriv_riemannXi_bound hRH hs
  have hshift := integral_mul_weight_shift (F := fun z => logDeriv riemannXi (σ + z)) ha v hd
    (fun z hz => (differentiableAt_logDeriv_riemannXi hRH (s := σ + z)
      (by rw [add_re, ofReal_re]; linarith [hz.1])).comp z
        ((hasDerivAt_id' z).const_add (σ : ℂ)).differentiableAt) hC (by
      intro z hz
      simpa only [add_im, ofReal_im, zero_add] using hb (σ + z)
        (by rw [add_re, ofReal_re]; linarith [hz.1]) (by rw [add_re, ofReal_re]; linarith [hz.2]))
  unfold pairing
  rw [hshift]

/-- The `j`-th integrated digamma difference. The two terms are kept together
when summing over `j`. -/
@[expose] public noncomputable def gammaPair (a σ v : ℝ) (j : ℕ) : ℝ :=
  tent a v / (2 * ((j : ℝ) + 1)) - moment a (σ + 2 * (j + 1)) v

/-- The pole term and the constant term in the inverse transform of the
logarithmic derivative of xi. -/
@[expose] public noncomputable def mainTerm (a σ v : ℝ) : ℝ :=
  moment a (σ - 1) v - (Real.log π + Real.eulerMascheroniConstant) / 2 * tent a v

private theorem integral_mainTerm (ha : 0 < a) (h : d + σ = 3) (v : ℝ) :
    let A := ((Real.log π : ℂ) + Real.eulerMascheroniConstant) / 2
    let F := fun t : ℝ => (1 / (σ + ((d : ℂ) + t * I) - 1) - A) * weight a v (d + t * I)
    Integrable F ∧ (∫ t, F t) = (2 * π : ℂ) * mainTerm a σ v := by
  intro A F
  obtain ⟨hi, he⟩ := integral_div_weight ha v (show 0 < d + (σ - 1) by linarith)
  have hw := (integrable_weight ha v d).const_mul A
  have hF (t : ℝ) : F t = 1 / ((d : ℂ) + t * I + ↑(σ - 1)) * weight a v (d + t * I) -
      A * weight a v (d + t * I) := by
    unfold F
    rw [sub_mul, ofReal_sub, ofReal_one, add_sub_assoc, add_comm (σ : ℂ)]
    ring
  have heq := funext hF
  rw [heq]
  refine ⟨hi.sub hw, ?_⟩
  rw [integral_sub hi hw, he, integral_const_mul, integral_weight ha]
  unfold A mainTerm
  push_cast
  ring

private theorem integral_pair_series (ha : 0 < a) (h : d + σ = 3) (v : ℝ) :
    HasSum (fun j => (2 * π : ℂ) * ↑(gammaPair a σ v j - primeTerm a σ v j))
      (∫ t : ℝ, (logDeriv riemannXi (σ + (d + t * I)) -
        (1 / (σ + ((d : ℂ) + t * I) - 1) -
          ((Real.log π : ℂ) + Real.eulerMascheroniConstant) / 2)) * weight a v (d + t * I)) := by
  let Z := fun t : ℝ => (d : ℂ) + t * I
  let S := fun t : ℝ => (σ : ℂ) + Z t
  let W := fun t => weight a v (Z t)
  let V := fun m : ℕ => (Λ m : ℂ)
  let G := fun j t => gammaTerm j (S t) * W t
  let P := fun j t => LSeries.term V (S t) j * W t
  have hS (t) : (S t).re = 3 := by simp [S, Z]; linarith
  obtain ⟨b, hb, he⟩ := exists_summable_gammaTerm_bound
  have hv : Summable (LSeries.term V 3) := LSeriesSummable_vonMangoldt (by norm_num)
  have hn (j t) : ‖LSeries.term V (S t) j‖ = ‖LSeries.term V 3 j‖ := by
    simp [LSeries.norm_term_eq, hS]
  have hg (j) : Integrable (G j) := (integral_gammaTerm ha v h j).1
  have hp (j) : Integrable (P j) := (integral_primeTerm ha v σ d j).1
  have hi (j) : Integrable (fun t => G j t - P j t) := (hg j).sub (hp j)
  have hmaj := (integrable_weight_sqrt ha v d).add (integrable_weight ha v d).norm
  have hsum := summable_integrals hi (hb.add hv.norm) hmaj (by
    intro j t
    have h1 := (he j).2 (S t) (hS t)
    have h2 : (S t).im = t := by simp [S, Z]
    rw [h2] at h1
    change ‖G j t - P j t‖ ≤ (b j + ‖LSeries.term V 3 j‖) *
      (‖W t‖ * Real.sqrt (3 + |t|) + ‖W t‖)
    apply (norm_sub_le _ _).trans
    unfold G P
    rw [norm_mul, norm_mul, hn, add_mul, mul_comm ‖W t‖, mul_add (b j), ← mul_assoc]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg (he j).1 (norm_nonneg _)))
    · gcongr
      exact le_add_of_nonneg_left (by positivity))
  have eq (t : ℝ) : (∑' j, (G j t - P j t)) =
      (logDeriv riemannXi (S t) - (1 / (S t - 1) -
        ((Real.log π : ℂ) + Real.eulerMascheroniConstant) / 2)) * W t := by
    have hs : 1 < (S t).re := by rw [hS]; norm_num
    have hγ : Summable (fun j => gammaTerm j (S t)) :=
      Summable.of_norm_bounded (hb.mul_right _) (fun j => (he j).2 _ (hS t))
    have hΛ : Summable (LSeries.term V (S t)) := LSeriesSummable_vonMangoldt hs
    unfold G P
    rw [(hγ.mul_right (W t)).tsum_sub (hΛ.mul_right (W t)), hγ.tsum_mul_right,
      hΛ.tsum_mul_right, logDeriv_riemannXi_eq_series hs]
    unfold LSeries V
    ring
  have hh := hasSum_integral_of_summable_integral_norm hi hsum
  simp_rw [eq] at hh
  apply hh.congr_fun
  intro j
  rw [integral_sub (hg j) (hp j)]
  unfold G P S W Z V gammaPair
  rw [(integral_gammaTerm ha v h j).2, (integral_primeTerm ha v σ d j).2, ofReal_sub, mul_sub]

/-- Assume the Riemann hypothesis and a positive tent width `a`. For `1 / 2 < σ < 1`
and every real `v`, the series of paired Gamma differences minus the weighted
von Mangoldt terms sums to `pairing a σ v - mainTerm a σ v`. -/
public theorem hasSum_pairing (ha : 0 < a) (hRH : RiemannHypothesis) (hs : 1 / 2 < σ)
    (hs' : σ < 1) (v : ℝ) :
    HasSum (fun j => gammaPair a σ v j - primeTerm a σ v j)
      (pairing a σ v - mainTerm a σ v) := by
  let d := 3 - σ
  have hd : 0 ≤ d := by unfold d; linarith
  have h : d + σ = 3 := by unfold d; ring
  obtain ⟨C, _, hb⟩ := logDeriv_riemannXi_bound hRH hs
  have hin : Integrable (fun t : ℝ => logDeriv riemannXi (σ + (d + t * I)) *
      weight a v (d + t * I)) := by
    apply integrable_mul_weight (F := fun z => logDeriv riemannXi (σ + z)) (C := C) ha
    · rw [continuous_iff_continuousAt]
      intro t
      exact (differentiableAt_logDeriv_riemannXi hRH
        (s := σ + (d + t * I)) (by simp; linarith)).continuousAt.comp
          (f := fun y : ℝ => (σ : ℂ) + (d + y * I)) (by fun_prop)
    · intro t
      simpa using hb (σ + (d + t * I)) (by simp; linarith) (by simp; linarith)
  obtain ⟨hm, he⟩ := integral_mainTerm ha h v
  have hh := integral_pair_series ha h v
  simp only [sub_mul (logDeriv riemannXi _), integral_sub hin hm, he] at hh
  have hp : 2 * π ≠ 0 := by positivity
  have hr := (Complex.hasSum_re hh).div_const (2 * π)
  have he' (x : ℝ) : ((2 * π : ℂ) * x).re = 2 * π * x := by simp [mul_re]
  simp only [sub_re, he', sub_div, mul_div_cancel_left₀ _ hp] at hr
  rw [pairing_shift ha hRH hs hd h]
  exact hr

private theorem integrable_pair (ha : 0 < a) (hRH : RiemannHypothesis) (hs : 1 / 2 < σ)
    (hs' : σ < 1) (v : ℝ) :
    Integrable (fun t : ℝ => logDeriv riemannXi (σ + t * I) * weight a v (t * I)) := by
  obtain ⟨C, _, hb⟩ := logDeriv_riemannXi_bound hRH hs
  have hc : Continuous (fun t : ℝ => logDeriv riemannXi (σ + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (differentiableAt_logDeriv_riemannXi hRH (s := σ + t * I)
      (by simpa using hs)).continuousAt.comp (f := fun y : ℝ => (σ : ℂ) + y * I) (by fun_prop)
  have h (t : ℝ) : ‖logDeriv riemannXi (σ + t * I)‖ ≤ C * Real.sqrt (3 + |t|) := by
    simpa using hb (σ + t * I) (by simp) (by simp; linarith)
  simpa using integrable_mul_weight (F := fun z => logDeriv riemannXi (σ + z)) (C := C)
    (d := 0) ha v (by simpa using hc) (by simpa using h)

/-- Under RH, for `a > 0`, `1/2 < σ < 1`, and real `x`, the sum of the pairings at `x` and
`-x` is at most twice the pairing at zero. -/
public theorem pairing_add_neg_le (ha : 0 < a) (hRH : RiemannHypothesis) (hs : 1 / 2 < σ)
    (hs' : σ < 1) (x : ℝ) : pairing a σ x + pairing a σ (-x) ≤ 2 * pairing a σ 0 := by
  let F := fun v t : ℝ => logDeriv riemannXi (σ + t * I) * weight a v (t * I)
  have hi (v) : Integrable (F v) := integrable_pair ha hRH hs hs' v
  have h (t : ℝ) : (F x t).re + (F (-x) t).re ≤ 2 * (F 0 t).re := by
    let D := logDeriv riemannXi (σ + t * I)
    obtain ⟨r, hr, he⟩ := kernel_imaginary ha t
    have hd : 0 ≤ D.re := logDeriv_riemannXi_re_nonneg hRH (by simpa using hs)
    have he' : F x t + F (-x) t = D * r * ↑(2 * Real.cos (t * x)) := by
      unfold F weight D
      rw [he, ← mul_assoc, ← mul_assoc, ← mul_add, ofReal_mul, ofReal_ofNat, ofReal_cos,
        two_cos, ofReal_mul, ofReal_neg, mul_right_comm (t : ℂ) I, mul_neg, ← neg_mul,
        show -((t : ℂ) * I) * x = -(t * (x : ℂ)) * I by ring]
    rw [← add_re, he']
    have hzero : F 0 t = D * r := by simp [F, D, weight, he]
    rw [hzero]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith [mul_nonneg (mul_nonneg hd hr) (sub_nonneg.mpr (Real.cos_le_one (t * x)))]
  have hle := integral_mono ((hi x).re.add (hi (-x)).re) ((hi 0).re.const_mul 2) h
  simp only [Pi.add_apply] at hle
  rw [integral_add (hi x).re (hi (-x)).re, integral_const_mul,
    integral_re (hi x), integral_re (hi (-x)), integral_re (hi 0)] at hle
  unfold pairing
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle (by positivity)

private theorem moment_nonneg (a c v : ℝ) : 0 ≤ moment a c v :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (tent_nonneg _ _)

private theorem shifted_tent (ha : 0 < a) (x : ℝ) :
    Integrable (fun u : ℝ => tent a (x - u)) ∧ (∫ u : ℝ, tent a (x - u)) = a := by
  have hs : Function.support (fun u => tent a (x - u)) ⊆ Ioc (x - a) (x + a) := by
    intro u hu
    have h : |x - u| < a := lt_of_not_ge (fun h => hu (tent_eq_zero ha h))
    obtain ⟨hl, hr⟩ := abs_lt.mp h
    exact ⟨by linarith, by linarith⟩
  have hi : Integrable (fun u => tent a (x - u)) :=
    (integrableOn_iff_integrable_of_support_subset hs).mp
      (by fun_prop : Continuous (fun u => tent a (x - u))).integrableOn_Ioc
  refine ⟨hi, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (x - a) (x + a)) (fun u hu => by_contra fun h => hu (hs h)),
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left,
    show x - (x + a) = -a by ring, show x - (x - a) = a by ring, integral_tent ha]

private theorem moment_zero_le (ha : 0 < a) (ha' : a ≤ 1 / 10) (hs : 1 / 2 < σ) :
    moment a (σ - 1) 0 ≤ 2 * a := by
  obtain ⟨hi, he⟩ := shifted_tent ha 0
  have hle : moment a (σ - 1) 0 ≤ ∫ u in Ioi (0 : ℝ), 2 * tent a (0 - u) := by
    apply integral_mono_of_nonneg
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (tent_nonneg _ _))
      (hi.integrableOn.const_mul 2)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hpos : 0 < u := hu
    by_cases h : u < a
    · apply mul_le_mul_of_nonneg_right _ (tent_nonneg _ _)
      apply (Real.exp_le_exp.mpr (show -(σ - 1) * u ≤ 1 / 2 by nlinarith)).trans
      exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
        (by norm_num)
    · rw [tent_eq_zero ha (show a ≤ |0 - u| by simpa [abs_of_pos hpos] using le_of_not_gt h)]
      simp
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral hi (Eventually.of_forall fun _ => tent_nonneg _ _)).trans he.le)
    (by norm_num))

private theorem moment_zero_ge (ha : 0 < a) (hc : 0 < c) :
    1 / c - 1 / (a * c ^ 2) ≤ moment a c 0 := by
  have he : (∫ u in Ioi (0 : ℝ), u * Real.exp (-c * u)) = 1 / c ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hc
    norm_num [← neg_mul, Real.Gamma_two, div_pow] at h
    simpa only [one_div] using h
  have hi : IntegrableOn (fun u => u * Real.exp (-c * u)) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at he
    exact (by positivity : (0 : ℝ) < 1 / c ^ 2).ne he
  have hex := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have htent : IntegrableOn (fun u => Real.exp (-c * u) * tent a (0 - u)) (Ioi 0) := by
    apply hex.mono' (by fun_prop)
    filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (tent_nonneg _ _))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (tent_le_one ha _)
  have hle := integral_mono_ae (hex.sub (hi.div_const a)) htent (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 0 < u := hu
    have hl : 1 - u / a ≤ tent a (0 - u) := by
      simp only [tent, zero_sub, abs_neg, abs_of_pos h]
      exact le_max_right _ _
    simp only [Pi.sub_apply]
    convert mul_le_mul_of_nonneg_left hl (Real.exp_pos (-c * u)).le using 1
    ring)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hex (hi.div_const a), integral_div, he,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hc)] at hle
  apply le_trans _ hle
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  exact le_of_eq (by ring)

private theorem primeTerm_nonneg (a σ v : ℝ) (j : ℕ) : 0 ≤ primeTerm a σ v j :=
  mul_nonneg (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le) (tent_nonneg _ _)

private theorem gammaPair_le (ha : 0 < a) (hs : 1 / 2 < σ) (j : ℕ) :
    gammaPair a σ 0 j ≤ (σ + 1 / a) / (4 * ((j : ℝ) + 1) ^ 2) := by
  let k := (j : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  have hs0 : 0 < σ := by linarith
  have he : 1 / (2 * k) - 1 / (σ + 2 * k) = σ / (2 * k * (σ + 2 * k)) := by
    field_simp
    ring
  rw [gammaPair, tent_zero]
  apply (sub_le_sub_left (moment_zero_ge ha (show 0 < σ + 2 * k by positivity)) _).trans
  rw [← sub_add, he, add_div, div_div]
  have hu : 4 * k ^ 2 ≤ 2 * k * (σ + 2 * k) := by nlinarith
  have hv : a * (4 * k ^ 2) ≤ a * (σ + 2 * k) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) ha.le
  change _ ≤ σ / (4 * k ^ 2) + 1 / (a * (4 * k ^ 2))
  gcongr

private theorem sum_gammaPair_le (ha : 0 < a) (hs : 1 / 2 < σ) {J : ℕ} (hJ : 0 < (J : ℝ))
    (n : ℕ) : (∑ j ∈ Finset.range (J + n), gammaPair a σ 0 j) ≤
      (1 + Real.log J) / 2 + (σ + 1 / a) / (4 * J) := by
  rw [Finset.sum_range_add]
  apply add_le_add
  · apply le_trans _ (div_le_div_of_nonneg_right
      (harmonic_le_one_add_log J) (by norm_num : (0 : ℝ) ≤ 2))
    rw [harmonic, Rat.cast_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [gammaPair, tent_zero, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    apply (sub_le_self _ (moment_nonneg _ _ _)).trans
    exact le_of_eq (by field_simp)
  · let f (i : ℕ) := (σ + 1 / a) / (4 * ((J : ℝ) + i))
    have hs0 : 0 < σ := by linarith
    calc
      _ ≤ ∑ i ∈ Finset.range n, (f i - f (i + 1)) := by
        apply Finset.sum_le_sum
        intro i _
        apply (gammaPair_le ha hs (J + i)).trans
        have hh : 0 < (J : ℝ) + i := by positivity
        unfold f
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ← add_assoc (J : ℝ)]
        have he : (σ + 1 / a) / (4 * ((J : ℝ) + i)) -
            (σ + 1 / a) / (4 * ((J : ℝ) + i + 1)) =
            (σ + 1 / a) / (4 * (((J : ℝ) + i) * ((J : ℝ) + i + 1))) := by
          field_simp
          ring
        rw [he, sq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
            (by positivity)) (by norm_num))
      _ ≤ _ := by
        rw [Finset.sum_range_sub']
        apply (sub_le_self (f 0) (show 0 ≤ f n by unfold f; positivity)).trans
        simp [f]

/-- Under RH, if `0 < a ≤ 1/10` and `1/2 < σ < 1`, twice the pairing at zero is at most
`log (1/a) + 3/2`. -/
public theorem pairing_zero_le (ha : 0 < a) (ha' : a ≤ 1 / 10) (hRH : RiemannHypothesis)
    (hs : 1 / 2 < σ) (hs' : σ < 1) :
    2 * pairing a σ 0 ≤ Real.log (1 / a) + 3 / 2 := by
  let J := ⌈1 / a⌉₊
  have hJ := show 1 / a ≤ (J : ℝ) from Nat.le_ceil _
  have hJ0 : 0 < (J : ℝ) := lt_of_lt_of_le (by positivity) hJ
  have hh := (hasSum_pairing ha hRH hs hs' 0).tendsto_sum_nat.comp
    (show Tendsto (fun n => J + n) atTop atTop by
      simpa only [add_comm J] using tendsto_add_atTop_nat J)
  have hu : pairing a σ 0 - mainTerm a σ 0 ≤
      (1 + Real.log J) / 2 + (σ + 1 / a) / (4 * J) := by
    apply le_of_tendsto hh
    filter_upwards with n
    apply le_trans _ (sum_gammaPair_le ha hs hJ0 n)
    exact Finset.sum_le_sum (fun j _ => sub_le_self _ (primeTerm_nonneg _ _ _ _))
  have hlog : Real.log J ≤ Real.log (1 / a) + a := by
    have he : (J : ℝ) ≤ 1 / a * (1 + a) := by
      rw [show 1 / a * (1 + a) = 1 / a + 1 by field_simp]
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / a)).le
    apply (Real.log_le_log hJ0 he).trans
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a)]
  have hfrac : (σ + 1 / a) / (4 * J) ≤ (1 + a) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(div_le_iff₀ ha).mp hJ]
  have hpi : 1 < Real.log π := (Real.lt_log_iff_exp_lt Real.pi_pos).mpr
    (by linarith [Real.exp_one_lt_d9, Real.pi_gt_three])
  rw [mainTerm, tent_zero, mul_one] at hu
  linarith [moment_zero_le ha ha' hs, Real.one_half_lt_eulerMascheroniConstant]

private theorem pairing_neg (ha : 0 < a) (hRH : RiemannHypothesis) (hs : 1 / 2 < σ)
    (hs' : σ < 1) {x : ℝ} (hx : a ≤ x) : pairing a σ (-x) = 0 := by
  have hv (u : ℝ) (hu : 0 ≤ u) : tent a (-x - u) = 0 :=
    tent_eq_zero ha (by linarith [neg_le_abs (-x - u)])
  have ht : tent a (-x) = 0 := by simpa only [sub_zero] using hv 0 le_rfl
  have hm (c : ℝ) : moment a c (-x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [hv u (le_of_lt hu), mul_zero, Pi.zero_apply]
  have hp (m : ℕ) : primeTerm a σ (-x) m = 0 := by
    by_cases h : m = 0
    · simp [h, primeTerm]
    have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [primeTerm, hv _ (Real.log_nonneg h1), mul_zero]
  have h := hasSum_pairing ha hRH hs hs' (-x)
  simp only [gammaPair, mainTerm, ht, hm, hp, zero_div, mul_zero, sub_zero] at h
  exact h.unique hasSum_zero

private theorem moment_lower (ha : 0 < a) (hs : σ < 1) {x : ℝ} (hx : a ≤ x) :
    a * Real.exp ((1 - σ) * (x - a)) ≤ moment a (σ - 1) x := by
  obtain ⟨hi, he⟩ := shifted_tent ha x
  have he' : (∫ u in Ioi (0 : ℝ), tent a (x - u)) = a := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, he]
    intro u hu
    exact tent_eq_zero ha (by linarith [le_of_not_gt (show ¬ 0 < u from hu), le_abs_self (x - u)])
  have hint : Integrable (fun u : ℝ => Real.exp (-(σ - 1) * u) * tent a (x - u)) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (x - a) (x + a)) ?_).mp
    · exact (by fun_prop : Continuous (fun u => Real.exp (-(σ - 1) * u) *
        tent a (x - u))).integrableOn_Icc
    intro u hu
    have hu' : |x - u| < a :=
      lt_of_not_ge (fun h => hu (by simp only [tent_eq_zero ha h, mul_zero]))
    obtain ⟨hl, hr⟩ := abs_lt.mp hu'
    exact ⟨by linarith, by linarith⟩
  rw [mul_comm]
  have hl := (hi.integrableOn (s := Ioi (0 : ℝ))).const_mul (Real.exp ((1 - σ) * (x - a)))
  have hle := integral_mono hl hint.integrableOn (by
    intro u
    by_cases h : a ≤ |x - u|
    · simp [tent_eq_zero ha h]
    · apply mul_le_mul_of_nonneg_right _ (tent_nonneg _ _)
      rw [Real.exp_le_exp, neg_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (x - u)]) (by linarith))
  rw [integral_const_mul, he'] at hle
  exact hle

private theorem moment_upper (ha : 0 < a) (ha' : a ≤ 1 / 10) (hs : 1 / 2 < σ)
    {x : ℝ} (hx : 12 ≤ x - a) (j : ℕ) :
    moment a (σ + 2 * (j + 1)) x ≤ 1 / 200 * (1 / 2 : ℝ) ^ j := by
  obtain ⟨hi, he⟩ := shifted_tent ha x
  let A := 1 / 20 * (1 / 2 : ℝ) ^ j
  have hA : 0 ≤ A := by unfold A; positivity
  have hle : moment a (σ + 2 * (j + 1)) x ≤ ∫ u in Ioi (0 : ℝ), A * tent a (x - u) := by
    apply integral_mono_of_nonneg
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (tent_nonneg _ _))
      (hi.integrableOn.const_mul A)
    filter_upwards with u
    by_cases h : a ≤ |x - u|
    · simp [tent_eq_zero ha h]
    apply mul_le_mul_of_nonneg_right _ (tent_nonneg _ _)
    have hu : 12 ≤ u := by linarith [le_abs_self (x - u)]
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ Real.exp (-24 + j * (-1 : ℝ)) := by
        rw [Real.exp_le_exp]
        nlinarith
      _ ≤ A := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_neg]
        exact mul_le_mul (by rw [← one_div]; gcongr; linarith [Real.add_one_le_exp 24])
          (pow_le_pow_left₀ (by positivity)
            (by rw [← one_div]; gcongr; linarith [Real.add_one_le_exp 1]) _) (by positivity)
          (by norm_num)
  rw [integral_const_mul] at hle
  apply hle.trans
  have hu := (setIntegral_le_integral hi (s := Ioi (0 : ℝ))
    (Eventually.of_forall fun _ => tent_nonneg _ _)).trans (he.le.trans ha')
  exact (mul_le_mul_of_nonneg_left hu hA).trans (le_of_eq (by unfold A; ring))

/-- Assume RH, `0 < a ≤ 1/10`, `1/2 < σ < 1`, and `12 ≤ x - a`. If every partial sum of
`primeTerm a σ x` is at most `B`, then `a exp ((1 - σ)(x - a)) ≤ log (1/a) + 3/2 + 1/100 + B`. -/
public theorem prime_interval_inequality (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hRH : RiemannHypothesis) (hs : 1 / 2 < σ) (hs' : σ < 1) {x B : ℝ} (hx : 12 ≤ x - a)
    (hp : ∀ n : ℕ, (∑ j ∈ Finset.range n, primeTerm a σ x j) ≤ B) :
    a * Real.exp ((1 - σ) * (x - a)) ≤ Real.log (1 / a) + 3 / 2 + 1 / 100 + B := by
  have ht : tent a x = 0 := tent_eq_zero ha (by linarith [le_abs_self x])
  have hh := (hasSum_pairing ha hRH hs hs' x).tendsto_sum_nat
  have hle : -(1 / 100) - B ≤ pairing a σ x - mainTerm a σ x := by
    apply ge_of_tendsto hh
    filter_upwards with n
    rw [Finset.sum_sub_distrib]
    apply sub_le_sub _ (hp n)
    have hgeo := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)).mul_left (1 / 200 : ℝ)
    have hu := hgeo.summable.sum_le_tsum (Finset.range n) (fun i _ => by positivity)
    rw [hgeo.tsum_eq] at hu
    norm_num at hu
    simp only [gammaPair, ht, zero_div, zero_sub, Finset.sum_neg_distrib, neg_le_neg_iff]
    exact (Finset.sum_le_sum fun j _ => moment_upper ha ha' hs hx j).trans hu
  rw [mainTerm, ht, mul_zero, sub_zero] at hle
  have hl := (pairing_add_neg_le ha hRH hs hs' x).trans (pairing_zero_le ha ha' hRH hs hs')
  rw [pairing_neg ha hRH hs hs' (by linarith : a ≤ x)] at hl
  linarith [moment_lower ha hs' (by linarith : a ≤ x)]

end MetaMathlibExt.Tent
