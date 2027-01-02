/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Continuation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.Order

/-!
# Boundary values for the prime race

Assume `a` is real with `a² = 1` and `|excess n| = a * excess n` for all sufficiently large `n`.
Then every zero of the centered completed beta function lies on the imaginary axis. At each real
ordinate the logarithmically normalized series recovers the boundary weight multiplied by `a`.
The resulting quadratic forms force `a = 1`.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex Filter DirichletCharacter LSeries Set
open scoped Topology

/-- The order of vanishing of the completed beta function at $1/2+it$, zero when the
function is nonzero there. -/
@[expose] public def mult (t : ℝ) : ℕ := analyticOrderNatAt completed (t * I)

/-- The order of vanishing of the completed beta function at the central point is zero. -/
public lemma mult_zero : mult 0 = 0 := by
  simp [mult, analyticOrderNatAt, (completed_entire.analyticAt 0).analyticOrderAt_eq_zero.mpr
    completed_zero_ne]

/-- For every complex `z` there is a function `g` analytic and nonzero at `z` such that near
`z`, `completed w` is `(w - z)^k * g w`, where `k` is the order of vanishing of `completed` at
`z`. -/
public lemma local_factor (z : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, completed w = (w - z) ^ analyticOrderNatAt completed z * g w := by
  have h : AnalyticOnNhd ℂ completed univ := fun w _ => completed_entire.analyticAt w
  have h0 := (completed_entire.analyticAt 0).analyticOrderAt_eq_zero.mpr completed_zero_ne
  have hn := h.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ 0) (mem_univ z) (by rw [h0]; simp)
  exact ((completed_entire.analyticAt z).analyticOrderNatAt_eq_iff hn).mp rfl

/-- Suppose `a` is real with `a² = 1` and `|excess n| = a * excess n` for all sufficiently large
`n`. If `completed z = 0`, then `Re z = 0`. -/
public lemma zero_on_axis {a : ℝ} (ha : a ^ 2 = 1)
    (hd : ∀ᶠ n in atTop, |excess n| = a * excess n) {z : ℂ} (hz : completed z = 0) :
    z.re = 0 := by
  obtain ⟨_, B, _, h⟩ := continuation ha hd
  have hright (w : ℂ) (hw : 0 < w.re) : completed w ≠ 0 := by
    intro he
    have hs : 1 / 2 < (w + 1 / 2).re := by simp; linarith
    have heq := h _ hs
    rw [add_sub_cancel_right, he, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at heq
    exact exp_ne_zero _ heq
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
  · apply False.elim
    apply hright (-z) (by simpa)
    rw [completed, show -z + 1 / 2 = 1 - (z + 1 / 2) by ring,
      chi_primitive.completedLFunction_one_sub, chi_quadratic.inv]
    exact mul_eq_zero_of_right _ hz
  · exact hzero
  · exact (hright z hpos hz).elim

/-- The point of the critical line with ordinate $t$. -/
public abbrev rho (t : ℝ) : ℂ := 1 / 2 + t * I

private lemma rho_re (t : ℝ) : (rho t).re = 1 / 2 := by simp [rho]

/-- For every real `t`, the point `1/2 + it` on the critical line is nonzero. -/
public lemma rho_ne (t : ℝ) : rho t ≠ 0 := by
  intro h
  have := rho_re t
  norm_num [h] at this

private def degree (t : ℝ) := (if t = 0 then 1 else 0) + 2 * mult t

private lemma boundary_factor (t : ℝ) {B : ℂ → ℂ} (hB : AnalyticAt ℂ B (rho t))
    (hn : B (rho t) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (rho t) ∧ g (rho t) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (rho t), (2 * z - 1) * completed (z - 1 / 2) ^ 2 * B z =
        (z - rho t) ^ degree t * g z := by
  obtain ⟨G, hG, hG0, hge⟩ := local_factor (t * I)
  have hr : rho t - 1 / 2 = t * I := by rw [rho]; ring
  let L (z : ℂ) := if t = 0 then 2 else 2 * z - 1
  have hl : AnalyticAt ℂ L (rho t) := by
    by_cases h : t = 0
    · simp only [L, h, ↓reduceIte]; exact analyticAt_const
    · simp only [L, h, ↓reduceIte]; exact (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  have hn' : L (rho t) ≠ 0 := by
    by_cases h : t = 0
    · simp [L, h]
    · rw [show L (rho t) = 2 * t * I by simp [L, h, rho]; ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr h)) I_ne_zero
  have hG' : AnalyticAt ℂ G (rho t - 1 / 2) := hr.symm ▸ hG
  have hg : AnalyticAt ℂ (fun z => G (z - 1 / 2)) (rho t) :=
    hG'.comp (f := fun z : ℂ => z - 1 / 2) (analyticAt_id.sub analyticAt_const)
  refine ⟨fun z => L z * G (z - 1 / 2) ^ 2 * B z, (hl.mul (hg.pow 2)).mul hB,
    mul_ne_zero (mul_ne_zero hn' (pow_ne_zero 2 (hr.symm ▸ hG0))) hn, ?_⟩
  have ht : Tendsto (fun z : ℂ => z - 1 / 2) (𝓝 (rho t)) (𝓝 (t * I)) := by
    rw [← hr]; exact (continuous_id.sub continuous_const).tendsto _
  filter_upwards [ht.eventually hge] with z hz
  rw [hz, show z - 1 / 2 - t * I = z - rho t by rw [rho]; ring, degree, pow_add,
    mul_comm 2 (mult t), pow_mul, mul_pow]
  have hL : 2 * z - 1 = (z - rho t) ^ (if t = 0 then 1 else 0 : ℕ) * L z := by
    by_cases h : t = 0 <;> simp [h, L, rho]
    ring
  rw [hL, mult]
  ring

private lemma boundary_log {a : ℝ} (ha : a ^ 2 = 1)
    (hd : ∀ᶠ n in atTop, |excess n| = a * excess n) (t : ℝ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (rho t) ∧ ∀ᶠ z in 𝓝 (rho t), (rho t).re < z.re →
      -2 * (a : ℂ) * z * raceSeries z = degree t * log (z - rho t) + G z := by
  obtain ⟨hb, B, hB, he⟩ := continuation ha hd
  obtain ⟨haB, hBn⟩ := hB _ (rho_re t).ge
  obtain ⟨g, hg, hgn, hge⟩ := boundary_factor t haB hBn
  refine lift_log hg hgn ?_ ?_
  · rw [rho_re]
    exact (differentiable_id.const_mul _).differentiableOn.mul
      ((LSeries_differentiableOn _).mono (fun _ hz => hb.trans_lt (EReal.coe_lt_coe_iff.mpr hz)))
  · filter_upwards [hge] with z hz hzr
    exact (he z (by rwa [rho_re] at hzr)).trans hz

/-- The multiplicity at ordinate `t`, increased by one half if `t = 0`, divided by `rho t`. -/
@[expose] public def weight (t : ℝ) : ℂ :=
  ((mult t : ℂ) + if t = 0 then 1 / 2 else 0) / rho t

/-- The boundary weight at ordinate zero is one. -/
public lemma weight_zero : weight 0 = 1 := by norm_num [weight, mult_zero, rho]

/-- If `a² = 1` and `|excess n| = a * excess n` for all sufficiently large `n`, then for each
real `t` the quotient `raceSeries (rho t + x) / (-log x)` tends to `a * weight t` as `x`
decreases to zero. -/
private theorem boundary_limit {a : ℝ} (ha : a ^ 2 = 1)
    (hd : ∀ᶠ n in atTop, |excess n| = a * excess n) (t : ℝ) :
    Tendsto (fun x : ℝ => raceSeries (rho t + x) / ↑(-Real.log x)) (𝓝[>] 0)
      (𝓝 ((a : ℂ) * weight t)) := by
  obtain ⟨G, hg, he⟩ := boundary_log ha hd t
  have hz : Tendsto (fun x : ℝ => rho t + x) (𝓝[>] 0) (𝓝 (rho t)) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := rho t)).add h.ofReal
  have hi : Tendsto (fun x : ℝ => ((-Real.log x : ℝ) : ℂ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).ofReal
  have hlim := ((tendsto_const_nhds (x := (degree t : ℂ))).sub
    ((hg.continuousAt.tendsto.comp hz).mul hi)).div
      ((tendsto_const_nhds (x := 2 * (a : ℂ))).mul hz)
      (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (show a ≠ 0 by
        rintro rfl; norm_num at ha))) (rho_ne t))
  have ha' : (a : ℂ) ^ 2 = 1 := by exact_mod_cast ha
  have ha0 : (a : ℂ) ≠ 0 := by intro h; norm_num [h] at ha'
  have e : ((degree t : ℂ) - G (rho t) * 0) / (2 * a * rho t) = a * weight t := by
    rw [mul_zero, sub_zero, weight, degree]
    split_ifs <;> push_cast <;> field_simp [rho_ne t] <;> rw [ha'] <;> ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [hz.eventually he, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hx0 hx1
  have hp : 0 < x := hx0
  have hs : (rho t).re < (rho t + x).re := by simpa using hp
  specialize hx hs
  rw [add_sub_cancel_left, ← ofReal_log hp.le] at hx
  have hn : rho t + x ≠ 0 := by
    intro h; rw [h, zero_re, rho_re] at hs; norm_num at hs
  have hlog := ofReal_ne_zero.mpr (Real.log_neg hp hx1).ne
  simp only [Pi.div_apply, Function.comp_apply, ofReal_neg]
  generalize rho t + (x : ℂ) = z at hn hx ⊢
  field_simp
  linear_combination -hx

open scoped ComplexConjugate

/-- For every finite set of reals and every choice of complex coefficients `q`, the sum of
`q u * conj (q v) * c (u - v)` over all ordered pairs in the set has nonnegative real part. -/
@[expose] public def NonnegativeForms (c : ℝ → ℂ) : Prop :=
  ∀ (S : Finset ℝ) (q : ℝ → ℂ),
    0 ≤ (∑ u ∈ S, ∑ v ∈ S, q u * conj (q v) * c (u - v)).re

private lemma term_form (S : Finset ℝ) (q : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    0 ≤ (∑ u ∈ S, ∑ v ∈ S, q u * conj (q v) *
      term (fun n => (coeff n : ℂ)) (rho (u - v) + x) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let b := coeff n / (n : ℝ) ^ (1 / 2 + x)
  let e (t : ℝ) := exp ((-log n) * t * I)
  have he (u v : ℝ) : term (fun n => (coeff n : ℂ)) (rho (u - v) + x) n =
      e u * conj (e v) * b := by
    have hc : conj (log n) = log (n : ℂ) := by rw [← natCast_log, conj_ofReal]
    unfold e b
    rw [term_of_ne_zero hn, ofReal_div, ofReal_cpow (by positivity), ofReal_natCast,
      ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat, ← exp_conj, map_mul, map_mul,
      map_neg, hc, conj_ofReal, conj_I, div_eq_mul_inv, div_eq_mul_inv, ← cpow_neg, ← cpow_neg,
      cpow_def_of_ne_zero (show (n : ℂ) ≠ 0 by exact_mod_cast hn),
      cpow_def_of_ne_zero (show (n : ℂ) ≠ 0 by exact_mod_cast hn), ← exp_add,
      mul_left_comm _ (coeff n : ℂ), ← exp_add, rho, ofReal_sub]
    congr 2
    ring
  have heq : (∑ u ∈ S, ∑ v ∈ S, q u * conj (q v) *
      term (fun n => (coeff n : ℂ)) (rho (u - v) + x) n) =
      (∑ u ∈ S, q u * e u) * conj (∑ v ∈ S, q v * e v) * b := by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [he, map_mul]; ring
  rw [heq, mul_conj, ← ofReal_mul, ofReal_re]
  exact mul_nonneg (normSq_nonneg _) (div_nonneg (coeff_nonneg _) (by positivity))

private lemma series_form (S : Finset ℝ) (q : ℝ → ℂ) (x : ℝ) (hx : 0 < x)
    (hb : abscissaOfAbsConv (fun n => (coeff n : ℂ)) ≤ ((1 / 2 : ℝ) : EReal)) :
    0 ≤ (∑ u ∈ S, ∑ v ∈ S, q u * conj (q v) * raceSeries (rho (u - v) + x)).re := by
  have h (t : ℝ) : HasSum (term (fun n => (coeff n : ℂ)) (rho t + x))
      (raceSeries (rho t + x)) := by
    have hr : 1 / 2 < (rho t + x).re := by rw [add_re, ofReal_re, rho_re]; linarith
    exact (LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (hb.trans_lt (EReal.coe_lt_coe_iff.mpr hr))).hasSum
  have H := hasSum_sum (s := S) fun u _ => hasSum_sum (s := S) fun v _ =>
    (h (u - v)).mul_left (q u * conj (q v))
  exact (hasSum_re H).nonneg (fun n => term_form S q n x)

/-- If `a` is real with `a² = 1` and `|excess n| = a * excess n` for all sufficiently large `n`,
then `a = 1` and every finite quadratic form on differences defined by `weight` has nonnegative
real part. -/
public theorem weight_forms {a : ℝ} (ha : a ^ 2 = 1)
    (hd : ∀ᶠ n in atTop, |excess n| = a * excess n) : a = 1 ∧ NonnegativeForms weight := by
  have hf : NonnegativeForms (fun t => a * weight t) := by
    intro S q
    have h := tendsto_finsetSum S fun u _ => tendsto_finsetSum S fun v _ =>
      (boundary_limit ha hd (u - v)).const_mul (q u * conj (q v))
    refine ge_of_tendsto ((continuous_re.tendsto _).comp h) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hx1
    simp only [Function.comp_apply, ← mul_div_assoc, ← Finset.sum_div, div_ofReal_re]
    exact div_nonneg (series_form S q x hx (continuation ha hd).1)
      (neg_nonneg.mpr (Real.log_neg hx hx1).le)
  have h0 : 0 ≤ a := by simpa [weight_zero] using hf {0} (fun _ => 1)
  have ha1 : a = 1 := by nlinarith
  exact ⟨ha1, by simpa [ha1] using hf⟩

end MathlibExt.NumberTheory.ChebyshevRace
