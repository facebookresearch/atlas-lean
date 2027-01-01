/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.SmoothSeries
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.PartialFractions
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A zero-free region for the Riemann zeta function with a cutoff on the logarithm

If every zero of `ζ` with `|Im z| ≤ 2` has real part below `99 / 100`, then every zero `z` with
`2 < |Im z|` satisfies `1 / 6 ≤ max 17 (log |Im z|) * (1 - Re z)` (`zero_free_capped`). The
module also proves the partial-fraction identity for `re (ζ'/ζ (s))` on `re s > 1`
(`riemannZeta_partial_fractions`) and a bound for sums of `re (1 / (s - z))` over zeros `z` near
`1 + i t` (`riemannZeta_local_zero_bound`).
-/

namespace MetaMathlibExt

open Real Filter Topology MeasureTheory

noncomputable section

private def wave (w : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ := w n * cos (t * log n)

private lemma three_four_one {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {t a b c : ℝ}
    (ha : HasSum (wave w 0) a) (hb : HasSum (wave w t) b) (hc : HasSum (wave w (2 * t)) c) :
    0 ≤ 3 * a + 4 * b + c := by
  have h := ((ha.mul_left 3).add (hb.mul_left 4)).add hc
  rw [← h.tsum_eq]
  refine tsum_nonneg fun n => ?_
  simp only [wave, zero_mul, cos_zero, mul_one, mul_assoc, cos_two_mul]
  nlinarith only [mul_nonneg (hw n) (sq_nonneg (1 + cos (t * log n)))]

private lemma four_harmonics {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {t a b c d e : ℝ}
    (ha : HasSum (wave w 0) a) (hb : HasSum (wave w t) b) (hc : HasSum (wave w (2 * t)) c)
    (hd : HasSum (wave w (3 * t)) d) (he : HasSum (wave w (4 * t)) e) :
    0 ≤ 10.91692658 * a + 18.63362 * b + 11.4517 * c + 4.7 * d + e := by
  have h := ((((ha.mul_left 10.91692658).add (hb.mul_left 18.63362)).add
    (hc.mul_left 11.4517)).add (hd.mul_left 4.7)).add he
  rw [← h.tsum_eq]
  refine tsum_nonneg fun n => ?_
  have h4 (x : ℝ) : cos (4 * x) = 2 * (2 * cos x ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, cos_two_mul, cos_two_mul]
  simp only [wave, zero_mul, cos_zero, mul_one, mul_assoc, cos_two_mul, cos_three_mul, h4]
  exact le_trans (show 0 ≤ w n * 8 * (0.91 + cos (t * log n)) ^ 2 *
      (0.265 + cos (t * log n)) ^ 2 by have := hw n; positivity) (le_of_eq (by ring))

open ZetaAsymptotics in
private lemma termTSum_antitone : AntitoneOn termTSum (Set.Ici 1) := by
  have hterm (n : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
      term (n + 1) y ≤ term (n + 1) x := by
    apply intervalIntegral.integral_mono_on (by simp)
      (term_welldef n.succ_pos (by linarith)) (term_welldef n.succ_pos (by linarith))
    intro t ht
    have ht' : 1 ≤ t := le_trans (by simp) ht.1
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.1) (by positivity)
      (rpow_le_rpow_of_exponent_le ht' (by linarith))
  have hs (x : ℝ) (hx : 1 ≤ x) : Summable fun n => term (n + 1) x :=
    term_tsum_one.summable.of_nonneg_of_le (fun n => term_nonneg _ _) (fun n => hterm n le_rfl hx)
  exact fun x hx y hy hxy => (hs y hy).tsum_le_tsum (fun n => hterm n hx hxy) (hs x hx)

open ZetaAsymptotics in
private lemma real_zeta_expansion {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta σ = ((riemannZeta σ).re : ℂ) ∧
    1 / (σ - 1) - (riemannZeta σ).re / σ = termTSum σ := by
  have hs : riemannZeta σ = ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa), Complex.ofReal_tsum]
    congr 1 with n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    norm_cast
  rw [hs, Complex.ofReal_re, termTSum_of_lt hσ]
  simp [div_eq_mul_inv, mul_comm]

open ZetaAsymptotics in
private lemma real_log_deriv_bound {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 11 / 10) :
    -(deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / (σ - 1) - 1 / 3 := by
  have hσ0 : 0 < σ := by linarith
  have h1 : 0 < σ - 1 := by linarith
  have ht := termTSum_antitone (a := 1) (b := σ) le_rfl hσ.le hσ.le
  have h0 : termTSum 1 = 1 - eulerMascheroniConstant := term_tsum_one.tsum_eq
  obtain ⟨hζ, he⟩ := real_zeta_expansion hσ
  have hZ : σ / (σ - 1) - σ / 2 ≤ (riemannZeta σ).re := by
    have hh : 1 / (σ - 1) - (riemannZeta σ).re / σ ≤ 1 / 2 := by
      linarith only [ht, he, h0, one_half_lt_eulerMascheroniConstant]
    field_simp at hh ⊢
    linarith
  have hz : 0 < (riemannZeta σ).re := by
    refine lt_of_lt_of_le ?_ hZ
    rw [sub_pos, lt_div_iff₀ h1]
    nlinarith
  let f : ℝ → ℝ := fun x => 1 / (x - 1) - (riemannZeta x).re / x
  have hf : AntitoneOn f (Set.Ioi 1) := by
    intro x hx y hy hxy
    rw [show f y = termTSum y from (real_zeta_expansion hy).2,
      show f x = termTSum x from (real_zeta_expansion hx).2]
    exact termTSum_antitone (le_of_lt hx) (le_of_lt hy) hxy
  have hd := (differentiableAt_riemannZeta (show (σ : ℂ) ≠ 1 by exact_mod_cast hσ.ne')).hasDerivAt
  have hd' : HasDerivAt f ((0 * (σ - 1) - 1 * 1) / (σ - 1) ^ 2 -
      ((deriv riemannZeta σ).re * σ - (riemannZeta σ).re * 1) / σ ^ 2) σ :=
    ((hasDerivAt_const σ (1 : ℝ)).div ((hasDerivAt_id' σ).sub_const 1) h1.ne').sub
      (hd.real_of_complex.div (hasDerivAt_id' σ) hσ0.ne')
  have hv := hf.derivWithin_nonpos (x := σ)
  rw [derivWithin_of_isOpen isOpen_Ioi hσ, hd'.deriv] at hv
  have hv' : -(deriv riemannZeta σ).re ≤ σ / (σ - 1) ^ 2 - (riemannZeta σ).re / σ := by
    field_simp at hv ⊢
    linarith
  rw [hζ, Complex.div_ofReal_re, ← neg_div, div_le_iff₀ hz]
  apply hv'.trans
  have hpos : 0 ≤ 1 / (σ - 1) - 1 / 3 + 1 / σ := by
    have hh : 1 / 3 ≤ 1 / σ := one_div_le_one_div_of_le hσ0 (by linarith)
    linarith [one_div_pos.mpr h1]
  have hmul := mul_le_mul_of_nonneg_left hZ hpos
  have hh : σ / (σ - 1) ^ 2 ≤ (1 / (σ - 1) - 1 / 3 + 1 / σ) * (σ / (σ - 1) - σ / 2) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ') h1.le]
  rw [sub_le_iff_le_add]
  refine (hh.trans hmul).trans_eq ?_
  ring

private def mangoldt (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private def mangoldtWeight (σ : ℝ) (j : ℕ) (n : ℕ) : ℝ :=
  log n ^ j * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ

private lemma mangoldt_weight_summable {σ : ℝ} (hσ : 1 < σ) (j : ℕ) :
    Summable (mangoldtWeight σ j) := by
  have hΛ : LSeries.abscissaOfAbsConv mangoldt ≤ ((1 : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    exact fun y hy => ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa)
  have hs : LSeriesSummable (LSeries.logMul^[j] mangoldt) (σ : ℂ) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul, Complex.ofReal_re]
    exact hΛ.trans_lt (EReal.coe_lt_coe_iff.mpr hσ)
  unfold LSeriesSummable at hs
  refine hs.norm.congr fun n => ?_
  have hf : (LSeries.logMul^[j] mangoldt) n = Complex.log n ^ j * mangoldt n := by
    clear hs
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']
      ring
  rw [LSeries.norm_term_eq, hf]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mangoldtWeight]
  rw [ite_eq_right hn, norm_mul, norm_pow, ← Complex.natCast_log, Complex.norm_real,
    Real.norm_of_nonneg (log_natCast_nonneg _), Complex.ofReal_re]
  simp [mangoldt, mangoldtWeight, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private lemma zeta_wave_sum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (wave (mangoldtWeight σ 0) t)
      (-(deriv riemannZeta (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)).re) := by
  let s : ℂ := σ + t * Complex.I
  have hs : 1 < s.re := by simpa [s]
  have hΛ : HasSum (LSeries.term mangoldt s) (-deriv riemannZeta s / riemannZeta s) := by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum
  have h := Complex.reCLM.hasSum hΛ
  simp only [Complex.reCLM_apply, neg_div, Complex.neg_re] at h
  refine h.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [wave, mangoldtWeight]
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_def_of_ne_zero hnc,
    ← Complex.exp_neg, ← Complex.natCast_log]
  simp only [mangoldt, Complex.exp_re, s, Complex.neg_re,
    Complex.neg_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, mul_one, sub_zero,
    add_zero, zero_add, cos_neg, wave, mangoldtWeight, pow_zero, one_mul,
    rpow_def_of_pos hn0, exp_neg]
  rw [mul_comm (log n) t]
  ring

private lemma log_deriv_three_four_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(deriv riemannZeta σ / riemannZeta σ).re) +
      4 * (-(deriv riemannZeta (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)).re) +
      (-(deriv riemannZeta (σ + ((2 * t : ℝ) : ℂ) * Complex.I) /
        riemannZeta (σ + ((2 * t : ℝ) : ℂ) * Complex.I)).re) := by
  have h0 := zeta_wave_sum hσ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
  apply three_four_one _ h0 (zeta_wave_sum hσ _) (zeta_wave_sum hσ _)
  intro n
  simp only [mangoldtWeight, pow_zero, one_mul]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

private lemma log_deriv_bound {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 11 / 10) (t : ℝ) :
    (deriv riemannZeta (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)).re ≤
      1 / (σ - 1) - 1 / 3 := by
  have h := log_deriv_three_four_one hσ t
  have h0 := zeta_wave_sum hσ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
  have h2 := zeta_wave_sum hσ (2 * t)
  have hp := h2.summable.tsum_le_tsum (g := wave (mangoldtWeight σ 0) 0) (fun n => by
    simp only [wave, zero_mul, cos_zero, mul_one]
    refine mul_le_of_le_one_right ?_ (cos_le_one _)
    simp only [mangoldtWeight, pow_zero, one_mul]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) h0.summable
  rw [h2.tsum_eq, h0.tsum_eq] at hp
  linarith only [h, hp, real_log_deriv_bound hσ hσ']

private abbrev zetaStrip := {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re}

private def zetaMass (z : zetaStrip) : ℝ := analyticOrderNatAt riemannZeta z.val

private def resolvent (s : ℂ) (z : zetaStrip) : ℝ := zetaMass z * (1 / (s - z.val)).re

open RiemannXi in
private lemma strip_of_xi_zero {z : ℂ} (hz : riemannXi z = 0) :
    riemannZeta z = 0 ∧ 0 < z.re := by
  obtain ⟨hl, hr⟩ := riemannXi_mem_strip hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hl
  have hz1 : z ≠ 1 := by rintro rfl; simp at hr
  rw [riemannXi_eq_mul_completedRiemannZeta hz0 hz1] at hz
  have he := (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) two_ne_zero)
  exact ⟨by rw [riemannZeta_def_of_ne_zero hz0, he, zero_div], hl⟩

private lemma strip_re_lt (z : zetaStrip) : z.val.re < 1 :=
  lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h z.property.1

private lemma resolvent_nonneg {s : ℂ} (hs : 1 < s.re) (z : zetaStrip) : 0 ≤ resolvent s z := by
  unfold resolvent zetaMass
  rw [one_div, Complex.inv_re, Complex.sub_re]
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith [strip_re_lt z])
    (Complex.normSq_nonneg _))

open RiemannXi in
private lemma finite_resolvent_le {s : ℂ} (hs : 1 < s.re) (S : Finset zetaStrip) :
    ∑ z ∈ S, resolvent s z ≤ (logDeriv riemannXi s).re := by
  let e : zetaStrip ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  have h := riemannZeta_partial_fraction_le hs (S.map e) (by
    intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
    exact w.property)
  rw [Finset.sum_map] at h
  rw [logDeriv_riemannXi_eq hs, Complex.add_re, Complex.add_re, Complex.div_ofNat_re,
    Complex.sub_re, Complex.ofReal_re]
  exact h

open RiemannXi in
private lemma xi_sum_le_tsum {s : ℂ} (hs : 1 < s.re) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, riemannXi z = 0) :
    ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - z)).re ≤
      ∑' z, resolvent s z := by
  let e : {z // z ∈ Z} ↪ zetaStrip :=
    ⟨fun z => ⟨z.val, strip_of_xi_zero (hZ _ z.property)⟩,
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  have hsum := summable_of_sum_le (resolvent_nonneg hs) (finite_resolvent_le hs)
  have h := hsum.sum_le_tsum (Z.attach.map e) (fun z _ => resolvent_nonneg hs z)
  rw [Finset.sum_map] at h
  rw [← Finset.sum_attach Z]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz := strip_of_xi_zero (hZ _ z.property)
  rw [(riemannXi_eq_zero_and_order_eq hz.1 hz.2).2]
  rfl

open RiemannXi in
private lemma xi_zero_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re} =>
      (analyticOrderNatAt riemannZeta z.val : ℝ) * (1 / (s - z.val)).re)
      (deriv riemannXi s / riemannXi s).re := by
  classical
  change HasSum (resolvent s) (logDeriv riemannXi s).re
  have hsum := summable_of_sum_le (resolvent_nonneg hs) (finite_resolvent_le hs)
  refine hsum.hasSum_iff.mpr (le_antisymm (hsum.tsum_le_of_sum_le (finite_resolvent_le hs)) ?_)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨Z, _, hZ, he⟩ := riemannXi_zero_sum_approx hs ∅ (by simp) hε
  have ha := xi_sum_le_tsum hs Z hZ
  have hb := xi_sum_le_tsum hs (Z.image (fun z => 1 - z)) (by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [riemannXi_one_sub, hZ w hw])
  rw [Finset.sum_image (show Set.InjOn (fun z : ℂ => 1 - z) Z from
    fun _ _ _ _ h => sub_right_inj.mp h)] at hb
  simp only [analyticOrderNatAt_riemannXi_one_sub] at hb
  have hv := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).2
  rw [logDeriv_riemannXi_one_sub, sub_neg_eq_add, Complex.sub_re, Complex.add_re,
    Complex.re_sum] at hv
  have hid (z : ℂ) : 1 / (1 - s - z) = -(1 / (s - (1 - z))) := by
    rw [show 1 - s - z = -(s - (1 - z)) by ring, div_neg]
  simp only [hid, sub_neg_eq_add, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.add_re, mul_add,
    Finset.sum_add_distrib] at hv
  linarith only [ha, hb, hv, hε]

/-- For `Re s > 1`, the real part of the logarithmic derivative of zeta,
corrected by its pole and gamma factor, is the sum of the contributions of
all zeros with positive real part, counted with their analytic multiplicities. -/
public theorem riemannZeta_partial_fractions {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re} =>
      (analyticOrderNatAt riemannZeta z.val : ℝ) * (1 / (s - z.val)).re)
      ((deriv riemannZeta s / riemannZeta s).re + (1 / (s - 1)).re +
        ((Complex.digamma (s / 2 + 1)).re - Real.log Real.pi) / 2) := by
  have h := xi_zero_sum hs
  rw [← logDeriv_apply, logDeriv_riemannXi_eq hs, Complex.add_re, Complex.add_re,
    Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re] at h
  exact h

private lemma digamma_cutoff {w : ℂ} (hw : 1 < w.re) (hw' : w.re ≤ 2)
    {N : ℕ} (hN : 2 ≤ (N : ℝ)) (hi : |w.im| ≤ N / 2) :
    (Complex.digamma w).re ≤ (harmonic N : ℝ) + 1 := by
  have hN0 : 0 < (N : ℝ) := by linarith
  have hs := Complex.reCLM.hasSum ((Complex.hasSum_digamma_series w hw).sub
    (Complex.hasSum_digamma_series (N + 1) (by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, lt_add_iff_pos_left]
      exact hN0)))
  let g (j : ℕ) := if j < N then 1 / (N : ℝ) else 0
  have hg : HasSum g 1 := by
    have hh : ∑ j ∈ Finset.range N, g j = 1 := by
      rw [Finset.sum_congr rfl (g := fun _ => 1 / (N : ℝ))
        (fun j hj => ite_eq_left (Finset.mem_range.mp hj)), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one_div, div_self hN0.ne']
    rw [← hh]
    exact hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right fun h => hj (Finset.mem_range.mpr h)
  have h := hs.summable.tsum_le_tsum (g := g) (fun j => by
    simp only [Complex.reCLM_apply, Complex.digammaSeriesTerm, sub_sub_sub_cancel_left]
    have hj : 0 ≤ (j : ℝ) := by positivity
    have hm : 0 < (j : ℝ) + w.re := by linarith
    have hq : 0 < (j : ℝ) + ((N : ℝ) + 1) := by positivity
    have hc : (1 / ((j : ℂ) + ((N : ℂ) + 1))).re = 1 / ((j : ℝ) + (N + 1)) := by
      rw [← Complex.ofReal_re (1 / ((j : ℝ) + (N + 1)))]
      push_cast
      rfl
    rw [Complex.sub_re, hc, one_div ((j : ℂ) + w), Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, zero_add]
    unfold g
    split
    · have hv := add_nonneg (mul_self_nonneg (j + w.re)) (mul_self_nonneg w.im)
      exact (sub_le_self _ (div_nonneg hm.le hv)).trans
        (one_div_le_one_div_of_le hN0 (by linarith))
    · rename_i hjN
      have hNj : (N : ℝ) ≤ j := by exact_mod_cast le_of_not_gt hjN
      rw [sub_nonpos, div_le_div_iff₀ hq (by nlinarith [sq_pos_of_pos hm, sq_nonneg w.im])]
      have hsq := sq_le_sq.mpr (show |w.im| ≤ |(N : ℝ) / 2| by rwa [abs_of_pos (by positivity :
        0 < (N : ℝ) / 2)])
      nlinarith [mul_le_mul (show (N : ℝ) ≤ j + w.re by linarith)
        (show (N : ℝ) / 2 ≤ N + 1 - w.re by linarith) (by positivity) hm.le]) hg.summable
  rw [hs.tsum_eq, hg.tsum_eq, Complex.digamma_nat_add_one] at h
  simp only [Complex.reCLM_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.ratCast_re] at h
  linarith only [h, one_half_lt_eulerMascheroniConstant]

private lemma digamma_large {s : ℂ} {L : ℝ} (hs : 1 < s.re) (hs' : s.re ≤ 2)
    (hi : |s.im| ≤ exp L) (hL : 17 ≤ L) : (Complex.digamma (s / 2 + 1)).re ≤ L + 3 := by
  let N := ⌈exp L⌉₊
  have hN : exp L ≤ N := Nat.le_ceil _
  have hL' : 2 ≤ exp L := by linarith [add_one_le_exp L]
  have hN' : (N : ℝ) ≤ 2 * exp L := by
    unfold N
    linarith [Nat.ceil_lt_add_one (exp_pos L).le]
  have hl := log_le_log (show 0 < (N : ℝ) by linarith) hN'
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hl
  have hd := digamma_cutoff (w := s / 2 + 1) (by simp; linarith) (by simp; linarith)
    (hL'.trans hN) (by simp [abs_div]; linarith)
  linarith only [hd, harmonic_le_one_add_log N, hl, log_two_lt_d9]

private lemma sum_at_two (S : Finset ℂ) (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (2 - z)).re ≤ 1 := by
  have h := zeta_wave_sum (show (1 : ℝ) < 2 by norm_num) 0
  have h0 : 0 ≤ -(deriv riemannZeta 2 / riemannZeta 2).re := by
    simp only [Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, add_zero] at h
    rw [← h.tsum_eq]
    refine tsum_nonneg fun n => ?_
    simp only [wave, zero_mul, cos_zero, mul_one, mangoldtWeight, pow_zero, one_mul]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hg : Complex.digamma 2 = 1 - eulerMascheroniConstant := by
    simpa [harmonic, one_add_one_eq_two] using Complex.digamma_nat_add_one 1
  have hπ : log 2 ≤ log π := log_le_log (by norm_num) (by linarith [pi_gt_three])
  refine (riemannZeta_partial_fraction_le (s := 2) (by norm_num) S hS).trans ?_
  norm_num [show (2 : ℂ) / 2 + 1 = 2 by norm_num, hg]
  linarith only [h0, one_half_lt_eulerMascheroniConstant, hπ, log_two_gt_d9]

private lemma kernel_small_t {x X y t δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10)
    (hX : 1 ≤ X) (hx : x = X - 1 + δ) (ht : |t| ≤ 1 / 4) :
    x / (x * x + (t - y) * (t - y)) ≤ 7 / 6 / δ * (X / (X * X + y * y)) := by
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have hx' : δ * X ≤ x := by nlinarith
  have hsq : X * X + y * y ≤ 7 / 6 * (X * X) + 2 * ((t - y) * (t - y)) := by
    nlinarith [sq_nonneg (y - 2 * t), sq_abs t, abs_nonneg t]
  have h1 : δ * x * (7 / 6 * (X * X)) ≤ 7 / 6 * X * (x * x) := by
    nlinarith only [mul_le_mul_of_nonneg_right hx' (show 0 ≤ x * X by positivity)]
  have h2 : δ * x * 2 ≤ 7 / 6 * X := by nlinarith
  have hd : 0 < x * x + (t - y) * (t - y) := by nlinarith [sq_nonneg (t - y)]
  have hD : 0 < X * X + y * y := by nlinarith [sq_nonneg y]
  rw [div_mul_div_comm, div_le_div_iff₀ hd (by positivity)]
  linarith only [h1, mul_le_mul_of_nonneg_left hsq (show 0 ≤ δ * x by positivity),
    mul_le_mul_of_nonneg_right h2 (mul_self_nonneg (t - y))]

/-- Let `L ≥ 17`, `1 / 6 ≤ q ≤ L / 10` and `|t| ≤ exp L`. The sum of the real parts of
`1 / (1 + q/L + it - z)` over a finite set of zeta zeros `z` of positive real part, each counted
with its multiplicity, is at most `7 L`. -/
public theorem riemannZeta_local_zero_bound {q L t : ℝ} (hq : 1 / 6 ≤ q) (hq' : q / L ≤ 1 / 10)
    (ht : |t| ≤ Real.exp L) (hL : 17 ≤ L) (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
      (1 / (1 + ((q / L : ℝ) : ℂ) + t * Complex.I - z)).re ≤ 7 * L := by
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < q := by linarith
  let δ := q / L
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 / 10 := hq'
  have hratio : 1 / δ ≤ 6 * L := by
    unfold δ
    rw [one_div_div, div_le_iff₀ hq0]
    nlinarith
  rcases le_or_gt |t| (1 / 4) with hsmall | hbig
  · let c := 7 / 6 / δ
    have hc : 0 ≤ c := by unfold c; positivity
    calc
      _ ≤ c * ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (2 - z)).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz => ?_
        rw [mul_left_comm c]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hr : z.re ≤ 1 := le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h (hS z hz).1
        rw [one_div, Complex.inv_re, one_div, Complex.inv_re, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.re_ofNat,
          Complex.add_im, Complex.one_im, Complex.sub_im, Complex.im_ofNat, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, add_zero, sub_zero, mul_one, zero_add, zero_sub, neg_mul_neg]
        exact kernel_small_t hδ hδ' (by linarith) (by unfold δ; ring) hsmall
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (sum_at_two S hS) hc
      _ ≤ 7 * L := by
        unfold c
        rw [mul_one, div_eq_mul_inv]
        rw [one_div] at hratio
        linarith
  let s : ℂ := 1 + (δ : ℂ) + t * Complex.I
  have hr : s.re = 1 + δ := by simp [s]
  have hi : s.im = t := by simp [s]
  have hs : 1 < s.re := by linarith
  have hg := digamma_large hs (by linarith) (by rw [hi]; exact ht) hL
  have hp : (1 / (s - 1)).re ≤ 4 := by
    have hnorm : 1 / 4 ≤ ‖s - 1‖ :=
      hbig.le.trans (by simpa [hi] using Complex.abs_im_le_norm (s - 1))
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  have hd := log_deriv_bound (show 1 < 1 + δ by linarith) (by linarith) t
  rw [Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left] at hd
  have hd' : (deriv riemannZeta s / riemannZeta s).re ≤ 1 / δ - 1 / 3 := hd
  refine (riemannZeta_partial_fraction_le hs S hS).trans ?_
  linarith only [hd', hg, hp, hL, hratio, log_nonneg (show 1 ≤ π by linarith [pi_gt_three])]

private def cutoff (t : ℝ) := max 17 (log |t|)

private def shift (u : ℝ) := 0.62 * (1 - 1.84 * u)

private def testWeight (u : ℝ) (n : ℕ) : ℝ :=
  let x := 13.5 * u * log n
  ArithmeticFunction.vonMangoldt n *
    ((1 + x + 680 / 759 * x ^ 2 / 2 + 778 / 759 * x ^ 3 / 6 + 280 / 6831 * x ^ 4 / 24 +
      9800 / 6831 * x ^ 5 / 120) / (n : ℝ) ^ (1 + 12.58 * u) -
        0.439 / (n : ℝ) ^ (1 - 0.92 * u + shift u))

private lemma testWeight_nonneg {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) (n : ℕ) :
    0 ≤ testWeight u n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [testWeight]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl : 0 ≤ log n := log_nonneg hn'
  have hpow := rpow_le_rpow_of_exponent_le hn'
    (show 1 + 12.58 * u ≤ 1 - 0.92 * u + shift u by unfold shift; linarith)
  refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr ?_)
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hx : 0 ≤ 13.5 * u * log n := by positivity
  exact le_trans (by norm_num : (0.439 : ℝ) ≤ 1)
    (by repeat' first | apply le_add_of_le_of_nonneg _ (by positivity) | exact le_rfl)

private def testSum (u t : ℝ) := ∑' n, wave (testWeight u) t n

private lemma test_hasSum {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) (t : ℝ) :
    HasSum (wave (testWeight u) t) (testSum u t) := by
  have hs (j : ℕ) := mangoldt_weight_summable (show 1 < 1 + 12.58 * u by linarith) j
  have hs' := mangoldt_weight_summable (show 1 < 1 - 0.92 * u + shift u by
    unfold shift; linarith) 0
  have hp := ((((((hs 0).add ((hs 1).mul_left (13.5 * u))).add
    ((hs 2).mul_left (680 / 759 * (13.5 * u) ^ 2 / 2))).add
    ((hs 3).mul_left (778 / 759 * (13.5 * u) ^ 3 / 6))).add
    ((hs 4).mul_left (280 / 6831 * (13.5 * u) ^ 4 / 24))).add
    ((hs 5).mul_left (9800 / 6831 * (13.5 * u) ^ 5 / 120))).sub (hs'.mul_left 0.439)
  have hw : Summable (testWeight u) := by
    refine hp.congr fun n => ?_
    simp only [testWeight, mangoldtWeight]
    ring
  apply Summable.hasSum
  refine hw.of_norm_bounded fun n => ?_
  rw [wave, norm_mul, Real.norm_of_nonneg (testWeight_nonneg hu hu' n), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (testWeight_nonneg hu hu' n) (abs_cos_le_one _)

private def rawTransform (u : ℝ) (w : ℂ) : ℂ :=
  let v : ℂ := 1 / (w + 13.5 * u)
  let r : ℂ := 13.5 * u * v
  v * (1 + r + 680 / 759 * r ^ 2 + 778 / 759 * r ^ 3 + 280 / 6831 * r ^ 4 +
    9800 / 6831 * r ^ 5)

private def poisson (x y : ℝ) := x / (x ^ 2 + y ^ 2)

private def transform (u x y : ℝ) : ℝ :=
  (rawTransform u (x + y * Complex.I)).re - 0.439 * poisson (x + shift u) y

private def residual (r : ℂ) :=
  -79 / 759 + 98 / 759 * r - 6722 / 6831 * r ^ 2 + 9520 / 6831 * r ^ 3 -
    9800 / 6831 * r ^ 4

private lemma residual_bound {r : ℂ} (hr : ‖r‖ ≤ 0.136) : ‖residual r‖ ≤ 0.15 := by
  unfold residual
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _).trans ?_
  norm_num [norm_mul, norm_div, norm_pow]
  calc
    _ ≤ (79 : ℝ) / 759 + 98 / 759 * 0.136 + 6722 / 6831 * 0.136 ^ 2 +
        9520 / 6831 * 0.136 ^ 3 + 9800 / 6831 * 0.136 ^ 4 := by gcongr
    _ ≤ _ := by norm_num

private lemma raw_error {u : ℝ} {w : ℂ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (hw : -0.92 * u ≤ w.re) (hw' : 0.98 ≤ ‖w‖) :
    ‖rawTransform u w - 1 / w‖ ≤ 0.003 / ‖w‖ ^ 2 := by
  let p : ℂ := 13.5 * u
  let r := p * (1 / (w + p))
  have hwp : ‖w‖ ≤ ‖w + p‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [p]
    nlinarith [mul_le_mul_of_nonneg_left hw hu.le]
  have hn : 0 < ‖w‖ := by linarith
  have hd : 0 < ‖w + p‖ := hn.trans_le hwp
  have hw0 := norm_pos_iff.mp hn
  have hwp0 := norm_pos_iff.mp hd
  have hp : ‖p‖ ≤ 0.133 := by
    norm_num [p, norm_mul, abs_of_pos hu]
    linarith
  have hr : ‖r‖ * ‖w‖ ≤ 0.133 := by
    calc
      _ ≤ ‖r‖ * ‖w + p‖ := mul_le_mul_of_nonneg_left hwp (norm_nonneg _)
      _ = ‖p‖ := by rw [← norm_mul]; congr 1; unfold r; field_simp
      _ ≤ _ := hp
  have hr' : ‖r‖ ≤ 0.136 := by nlinarith [norm_nonneg r]
  have he : (rawTransform u w - 1 / w) * w = r ^ 2 * residual r := by
    have hrv : 1 / (w + p) * w = 1 - r := by unfold r; field_simp; ring
    change (1 / (w + p) * (1 + r + 680 / 759 * r ^ 2 + 778 / 759 * r ^ 3 +
      280 / 6831 * r ^ 4 + 9800 / 6831 * r ^ 5) - 1 / w) * w = _
    rw [sub_mul, mul_right_comm, hrv, one_div_mul_cancel hw0]
    unfold residual
    ring
  rw [le_div_iff₀ (by positivity), sq, ← mul_assoc, ← norm_mul, he, norm_mul, norm_pow]
  calc
    _ = ‖r‖ * (‖r‖ * ‖w‖) * ‖residual r‖ := by ring
    _ ≤ 0.136 * 0.133 * 0.15 := by gcongr; exact residual_bound hr'
    _ ≤ _ := by norm_num

private lemma raw_error_re {u x y : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (hx : -0.92 * u ≤ x) (hxy : 0.98 ^ 2 ≤ x ^ 2 + y ^ 2) :
    |(rawTransform u (x + y * Complex.I)).re - poisson x y| ≤ 0.003 / (x ^ 2 + y ^ 2) := by
  let w : ℂ := x + y * Complex.I
  have hr : w.re = x := by simp [w]
  have hi : w.im = y := by simp [w]
  have hs : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hr, hi, sq, sq]
  have hp : (1 / w).re = poisson x y := by
    rw [one_div, Complex.inv_re, ← Complex.sq_norm, hs, hr, poisson]
  have hw : 0.98 ≤ ‖w‖ := le_of_sq_le_sq (by rwa [hs]) (by positivity)
  have h := (Complex.abs_re_le_norm _).trans (raw_error hu hu' (by rwa [hr]) hw)
  rw [Complex.sub_re, hp, hs] at h
  exact h

private def pairTerm (u b y : ℝ) :=
  transform u (1 - 0.92 * u - b) y + transform u (b - 0.92 * u) y

private lemma transform_far {u x y : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (hx : -0.92 * u ≤ x) (hx' : x ≤ 1) (hy : 32 ≤ |y|) :
    (x - 0.004 - 0.439 * (x + shift u)) / y ^ 2 ≤ transform u x y := by
  have hy' : 1024 ≤ y ^ 2 := by nlinarith [sq_abs y]
  have hy0 : 0 < y ^ 2 := by linarith
  have hd : 0 < x ^ 2 + y ^ 2 := by positivity
  have he := (abs_le.mp (raw_error_re hu hu' hx (y := y) (by nlinarith))).1
  have hp : (x - 0.001) / y ^ 2 ≤ poisson x y := by
    rw [poisson, div_le_div_iff₀ hy0 hd]
    have hv : x ^ 2 ≤ 1 := by nlinarith [show -1 ≤ x by linarith]
    nlinarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]
  have hq : poisson (x + shift u) y ≤ (x + shift u) / y ^ 2 :=
    div_le_div_of_nonneg_left (by unfold shift; linarith) hy0 (by nlinarith)
  have hr : 0.003 / (x ^ 2 + y ^ 2) ≤ 0.003 / y ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) hy0 (by nlinarith)
  unfold transform
  rw [sub_div, sub_div, mul_div_assoc]
  rw [sub_div] at hp
  rw [show (0.004 : ℝ) = 0.001 + 0.003 by norm_num, add_div]
  linarith only [he, hp, hq, hr]

private lemma pair_far {u b y : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hy : 32 ≤ |y|) : 0 ≤ pairTerm u b y := by
  unfold pairTerm
  refine le_trans ?_ (add_le_add (transform_far hu hu' (by linarith) (by linarith) hy)
    (transform_far hu hu' (by linarith) (by linarith) hy))
  rw [← add_div]
  apply div_nonneg _ (sq_nonneg _)
  unfold shift
  linarith

private lemma unit_kernel_positive (t : ℝ) :
    let z : ℂ := 1 / (1 + t * Complex.I)
    0 ≤ (z + z ^ 2 + 680 / 759 * z ^ 3 + 778 / 759 * z ^ 4 +
      280 / 6831 * z ^ 5 + 9800 / 6831 * z ^ 6).re := by
  intro z
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hr : z.re = 1 / (1 + t ^ 2) := by
    simp [z, one_div, Complex.inv_re, Complex.normSq_apply, sq]
  have hi : z.im = -t / (1 + t ^ 2) := by
    simp [z, one_div, Complex.inv_im, Complex.normSq_apply, sq]
  have hp : 0 ≤ 4096 / 759 * (1 - 5 / 3 * t ^ 2 + 1 / 4 * t ^ 4) ^ 2 / (1 + t ^ 2) ^ 6 := by
    positivity
  refine hp.trans_eq ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  simp only [Complex.add_re, Complex.div_ofNat_re, pow_succ, pow_zero, Complex.mul_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_im, hr, hi,
    zero_mul, one_mul, sub_zero]
  field_simp
  ring

private lemma raw_at_imag {u : ℝ} (hu : 0 < u) (y : ℝ) :
    0 ≤ (rawTransform u ((0 : ℝ) + y * Complex.I)).re := by
  let t := y / (13.5 * u)
  let z : ℂ := 1 / (1 + t * Complex.I)
  let p : ℝ := 13.5 * u
  have hp : 0 < p := by unfold p; positivity
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (0 : ℝ) + y * Complex.I + (13.5 : ℂ) * u = (1 + t * Complex.I) * p := by
    change (0 : ℝ) + y * Complex.I + (13.5 : ℂ) * u = (1 + ((y / p : ℝ) : ℂ) * Complex.I) * p
    rw [Complex.ofReal_div]
    field_simp
    simp [p]
    ring
  have hcz : (13.5 : ℂ) * u = p := by unfold p; push_cast; rfl
  have hv : 1 / ((1 + t * Complex.I) * (p : ℂ)) = z / p := by unfold z; rw [div_div]
  have h : rawTransform u ((0 : ℝ) + y * Complex.I) =
      (z + z ^ 2 + 680 / 759 * z ^ 3 + 778 / 759 * z ^ 4 +
        280 / 6831 * z ^ 5 + 9800 / 6831 * z ^ 6) / p := by
    simp only [rawTransform, he, hv]
    rw [hcz, mul_div_cancel₀ _ hp0]
    ring
  rw [h, Complex.div_ofReal_re]
  exact div_nonneg (unit_kernel_positive t) hp.le

private lemma stechkin_ineq {A : ℝ} (hA : 0 < A) (y : ℝ) :
    0.439 * (poisson (0.62 * A) y + poisson (A + 0.62 * A) y) ≤ 0.995 * poisson A y := by
  unfold poisson
  field_simp
  linarith only [show 0 ≤ A ^ 4 by positivity, show 0 ≤ A ^ 2 * y ^ 2 by positivity,
    show 0 ≤ y ^ 4 by positivity, show 0 ≤ A ^ 5 by positivity,
    show 0 ≤ A ^ 3 * y ^ 2 by positivity, show 0 ≤ A * y ^ 4 by positivity]

private lemma vertical_edge {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) (y : ℝ) :
    0 ≤ transform u 0 y + transform u (1 - 1.84 * u) y := by
  let A := 1 - 1.84 * u
  have hA : 0.98 ≤ A := by unfold A; linarith
  have ha : 0 < A := by linarith
  have h1 := (abs_le.mp (raw_error_re hu hu' (x := A) (y := y) (by linarith)
    (by nlinarith [sq_nonneg y]))).1
  have h2 : 0.003 / (A ^ 2 + y ^ 2) ≤ 0.005 * poisson A y := by
    rw [poisson, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold transform shift
  rw [zero_add]
  have h3 := stechkin_ineq ha y
  unfold A at h1 h2 h3
  linarith only [h1, h2, raw_at_imag hu y, h3]

private def kernel (u : ℝ) (z : ℂ) : ℂ :=
  rawTransform u z - ((0.439 : ℝ) : ℂ) / (z + shift u)

private lemma kernel_re (u : ℝ) (z : ℂ) :
    (kernel u z).re = transform u z.re z.im := by
  unfold transform kernel poisson
  rw [Complex.re_add_im, Complex.sub_re, Complex.div_re, Complex.normSq_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, zero_mul,
    add_zero, sq]
  ring

open scoped ComplexConjugate in
private lemma kernel_pair_re (u A : ℝ) (z : ℂ) :
    (kernel u z + kernel u (A - z)).re =
      transform u z.re z.im + transform u (A - z.re) z.im := by
  have h (w : ℂ) : kernel u (conj w) = conj (kernel u w) := by
    have h13 : conj (13.5 : ℂ) = 13.5 := by
      rw [show (13.5 : ℂ) = (↑(13.5 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have h4 : conj (0.439 : ℂ) = 0.439 := by
      rw [show (0.439 : ℂ) = (↑(0.439 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    simp [kernel, rawTransform, map_ofNat, h13, h4]
  rw [Complex.add_re, kernel_re, ← Complex.conj_re (kernel u _), ← h, kernel_re]
  simp

private lemma kernel_diff {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) {z : ℂ} (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (kernel u) z := by
  have h1 : z + (13.5 : ℂ) * u ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith
  have h2 : z + (shift u : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hh
    unfold shift at hh
    linarith
  unfold kernel rawTransform
  fun_prop (disch := assumption)

open Complex Set Metric in
private lemma pair_near {u b y : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (hb : 1 / 2 ≤ b) (hb' : b ≤ 1 - 0.92 * u) : 0 ≤ pairTerm u b y := by
  rcases le_or_gt 32 |y| with hy | hy
  · exact pair_far hu hu' (by linarith) (by linarith) hy
  let A := 1 - 1.84 * u
  have hA : 0 < A := by unfold A; linarith
  let f (z : ℂ) := Complex.exp (-(kernel u z + kernel u (A - z)))
  have hf (z : ℂ) : ‖f z‖ ≤ 1 ↔
      0 ≤ transform u z.re z.im + transform u (A - z.re) z.im := by
    unfold f
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos, kernel_pair_re]
  have hd : DiffContOnCl ℂ f (Ioo 0 A ×ℂ Ioo (-32) 32) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_reProdIm, closure_Ioo hA.ne, closure_Ioo (by norm_num)]
    intro z hz
    have hz' : z.re ≤ A := hz.1.2
    have hv := kernel_diff hu hu' (z := A - z) (by
      simp only [sub_re, ofReal_re, sub_nonneg]
      exact hz')
    exact ((kernel_diff hu hu' hz.1.1).add
      (hv.comp z ((differentiableAt_const (A : ℂ)).sub differentiableAt_id))).neg.cexp
      |>.differentiableWithinAt
  have hp : ∀ z ∈ frontier (Ioo 0 A ×ℂ Ioo (-32) 32), ‖f z‖ ≤ 1 := by
    intro z hz
    rw [hf]
    rw [frontier_reProdIm, closure_Ioo hA.ne, frontier_Ioo hA, closure_Ioo (by norm_num),
      frontier_Ioo (by norm_num)] at hz
    rcases hz with hz | hz
    · obtain ⟨⟨hl, hr⟩, hi⟩ := hz
      have hi' : 32 ≤ |z.im| := by
        rcases (show z.im = -32 ∨ z.im = 32 from hi) with h | h <;> rw [h] <;> norm_num
      have h := pair_far hu hu' (b := 1 - 0.92 * u - z.re) (by unfold A at hr; linarith)
        (by linarith) hi'
      unfold pairTerm at h
      rwa [sub_sub_cancel, show 1 - 0.92 * u - z.re - 0.92 * u = A - z.re by
        unfold A; ring] at h
    · rcases (show z.re = 0 ∨ z.re = A from hz.1) with h | h
      · rw [h, sub_zero]; exact vertical_edge hu hu' _
      · rw [h, sub_self, add_comm]; exact vertical_edge hu hu' _
  let z : ℂ := ((1 - 0.92 * u - b : ℝ) : ℂ) + y * Complex.I
  have hr : z.re = 1 - 0.92 * u - b := by simp [z]
  have hi : z.im = y := by simp [z]
  have hz : z ∈ closure (Ioo 0 A ×ℂ Ioo (-32) 32) := by
    rw [closure_reProdIm, closure_Ioo hA.ne, closure_Ioo (by norm_num)]
    refine ⟨⟨by linarith, by unfold A; linarith⟩, ?_⟩
    change z.im ∈ Icc (-32) 32
    rw [hi]
    exact abs_le.mp hy.le
  have hv := Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hd hp hz
  rw [hf, hr, hi, show A - (1 - 0.92 * u - b) = b - 0.92 * u by unfold A; ring] at hv
  exact hv

private def shape (a : ℝ) : ℝ :=
  let r := 13.5 / (a + 13.5)
  (1 + r + 680 / 759 * r ^ 2 + 778 / 759 * r ^ 3 + 280 / 6831 * r ^ 4 +
    9800 / 6831 * r ^ 5) / (a + 13.5)

private lemma raw_real_scaled {u : ℝ} (hu : 0 < u) (a : ℝ) :
    (rawTransform u (((a * u : ℝ) : ℂ) + (↑(0 : ℝ) : ℂ) * Complex.I)).re = shape a / u := by
  have hc : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [← Complex.ofReal_re (shape a / u)]
  congr 1
  simp only [rawTransform, shape, Complex.ofReal_zero, zero_mul, add_zero]
  push_cast
  rw [← add_mul, show (13.5 : ℂ) * u * (1 / ((a + 13.5) * u)) = 13.5 / (a + 13.5) by
    rw [mul_one_div, mul_div_mul_right _ _ hc]]
  rw [one_div, inv_mul_eq_div, div_div]

private lemma poisson_zero {x : ℝ} (hx : 0 < x) : poisson x 0 = 1 / x := by
  unfold poisson
  field_simp
  ring

private lemma pair_at_zero {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) :
    0.3916 / u ≤ pairTerm u (1 - u) 0 := by
  let X := 1 - 1.92 * u
  have hX : 0.98 ≤ X := by unfold X; linarith
  have hX' : X ≤ 1 := by unfold X; linarith
  have hs : 0.607 ≤ shift u := by unfold shift; linarith
  have h1 := (abs_le.mp (raw_error_re hu hu' (x := X) (by linarith) (y := 0)
    (by nlinarith))).1
  rw [poisson_zero (by linarith), zero_pow (by decide : 2 ≠ 0), add_zero] at h1
  have h2 := one_div_le_one_div_of_le (by linarith : 0 < X) hX'
  have h3 : 0.003 / X ^ 2 ≤ 0.004 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have h4 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 0.607)
    (show 0.607 ≤ 0.08 * u + shift u by linarith)
  have h5 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1.587)
    (show 1.587 ≤ X + shift u by linarith)
  have h6 : 0.3916 / u + 0.01 ≤ shape 0.08 / u := by
    rw [div_add' _ _ _ hu.ne', div_le_div_iff_of_pos_right hu]
    linarith only [hu', show 0.3917 ≤ shape 0.08 by norm_num [shape]]
  unfold pairTerm transform
  rw [show 1 - 0.92 * u - (1 - u) = 0.08 * u by ring,
    show 1 - u - 0.92 * u = X by unfold X; ring, raw_real_scaled hu,
    poisson_zero (by linarith), poisson_zero (by linarith)]
  linarith only [h1, h2, h3, h4, h5, h6]

private def rightZeros := {z : ℂ // riemannZeta z = 0 ∧ 1 / 2 ≤ z.re}

private def zeroTerm (u t : ℝ) (z : rightZeros) :=
  (analyticOrderNatAt riemannZeta z.val : ℝ) *
    (if z.val.re = 1 / 2 then 1 / 2 else 1) * pairTerm u z.val.re (t - z.val.im)

private def gammaTerm (u t : ℝ) :=
  -0.561 / 2 * (log π + eulerMascheroniConstant) +
    ∑' n : ℕ, (0.561 / (2 * (n + 1 : ℝ)) - transform u (1 - 0.92 * u + 2 * (n + 1)) t)

private def reciprocalMoment (j : ℕ) (x y : ℝ) :=
  (1 / (((x : ℂ) + y * Complex.I) ^ (j + 1))).re

private def zeroMoment (t : ℝ) (j : ℕ) (σ : ℝ) (z : zetaStrip) :=
  zetaMass z * reciprocalMoment j (σ - z.val.re) (t - z.val.im)

private def primeMoment (t : ℝ) (j : ℕ) (σ : ℝ) (n : ℕ) :=
  wave (mangoldtWeight σ j) t n / (j.factorial : ℝ)

private def trivialMoment (t : ℝ) (j : ℕ) (σ : ℝ) (n : ℕ) :=
  (if j = 0 then 1 / (2 * (n + 1 : ℝ)) else 0) - reciprocalMoment j (σ + 2 * (n + 1)) t

private def poleMoment (t : ℝ) (j : ℕ) (σ : ℝ) :=
  reciprocalMoment j (σ - 1) t - (if j = 0 then (log π + eulerMascheroniConstant) / 2 else 0)

private def momentLaw (t : ℝ) (j : ℕ) (σ : ℝ) : Prop :=
  Summable (primeMoment t j σ) ∧ Summable (zeroMoment t j σ) ∧ Summable (trivialMoment t j σ) ∧
  (∑' n, primeMoment t j σ n) + (∑' z, zeroMoment t j σ z) =
    poleMoment t j σ + ∑' n, trivialMoment t j σ n

private lemma reciprocal_zero (x y : ℝ) : reciprocalMoment 0 x y = poisson x y := by
  simp [reciprocalMoment, poisson, Complex.inv_re, Complex.normSq_apply, sq]

private lemma base_moment_law (t : ℝ) {σ : ℝ} (hσ : 1 < σ) : momentLaw t 0 σ := by
  let s : ℂ := σ + t * Complex.I
  have hr : s.re = σ := by simp [s]
  have hi : s.im = t := by simp [s]
  have hs : 1 < s.re := by rwa [hr]
  have hp : HasSum (primeMoment t 0 σ) (-(deriv riemannZeta s / riemannZeta s).re) := by
    refine (zeta_wave_sum hσ t).congr_fun fun n => ?_
    simp [primeMoment]
  have hz : HasSum (zeroMoment t 0 σ) ((deriv riemannZeta s / riemannZeta s).re +
      (1 / (s - 1)).re + ((Complex.digamma (s / 2 + 1)).re - log π) / 2) := by
    refine (riemannZeta_partial_fractions hs).congr_fun fun z => ?_
    have he : (((σ - z.val.re : ℝ) : ℂ) + (↑(t - z.val.im) : ℂ) * Complex.I) = s - z.val := by
      apply Complex.ext <;> simp [hr, hi]
    simp only [zeroMoment, reciprocalMoment, zetaMass, he, zero_add, pow_one]
  have hg : HasSum (trivialMoment t 0 σ)
      (((Complex.digamma (s / 2 + 1)).re + eulerMascheroniConstant) / 2) := by
    have h := Complex.reCLM.hasSum (Complex.hasSum_digamma_series (s / 2 + 1)
      (by simp; linarith))
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re] at h
    refine (h.div_const 2).congr_fun fun n => ?_
    have h1 : (1 / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
      rw [← Complex.ofReal_re (1 / ((n : ℝ) + 1))]
      push_cast
      rfl
    have h2 : (((σ + 2 * (n + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 2 * (n + (s / 2 + 1)) := by
      unfold s
      push_cast
      ring
    simp only [trivialMoment, reciprocalMoment, Complex.digammaSeriesTerm, Complex.sub_re,
      h1, h2, zero_add, pow_one, ↓reduceIte]
    rw [sub_div, mul_comm (2 : ℂ), ← div_div (1 : ℂ), Complex.div_ofNat_re,
      mul_comm (2 : ℝ), ← div_div (1 : ℝ)]
  refine ⟨hp.summable, hz.summable, hg.summable, ?_⟩
  rw [hp.tsum_eq, hz.tsum_eq, hg.tsum_eq]
  have he : (((σ - 1 : ℝ) : ℂ) + t * Complex.I) = s - 1 := by unfold s; push_cast; ring
  simp only [poleMoment, reciprocalMoment, zero_add, pow_one, he, ↓reduceIte]
  ring

private lemma reciprocal_deriv (j : ℕ) (a y : ℝ) {σ : ℝ} (h : 0 < σ - a) :
    HasDerivAt (fun x => reciprocalMoment j (x - a) y)
      (-(j + 1 : ℝ) * reciprocalMoment (j + 1) (σ - a) y) σ := by
  let w (x : ℂ) := x - (a : ℂ) + y * Complex.I
  have hd : HasDerivAt w 1 (σ : ℂ) :=
    (((hasDerivAt_id' (σ : ℂ)).sub_const (a : ℂ)).add_const (y * Complex.I))
  have hn : w σ ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [w] at this
    linarith
  have h1 := ((hd.pow (j + 1)).inv (pow_ne_zero _ hn))
  have h2 : HasDerivAt (fun z => (w z ^ (j + 1))⁻¹)
      (((-(j + 1 : ℝ)) : ℂ) * (1 / w σ ^ (j + 1 + 1))) (σ : ℂ) := by
    convert h1 using 1
    push_cast
    rw [Pi.pow_apply, pow_succ _ (j + 1), pow_succ _ j]
    field_simp
  have h3 := h2.real_of_complex
  rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, ← neg_mul] at h3
  simpa only [reciprocalMoment, Complex.ofReal_sub, w, one_div] using h3

private lemma reciprocal_le (j : ℕ) {a x y d : ℝ} (ha : 0 < a) (hx : a ≤ x) (hd : d ≤ a)
    (hd' : 0 < d) :
    ‖reciprocalMoment (j + 1) x y‖ ≤ (1 / d ^ (j + 1)) * reciprocalMoment 0 a y := by
  let w : ℂ := x + y * Complex.I
  have hx' : 0 < x := ha.trans_le hx
  have hn : d ≤ ‖w‖ := hd.trans (hx.trans (by simpa [w] using Complex.re_le_norm w))
  have hw : 0 < ‖w‖ := hd'.trans_le hn
  have hnorm : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [w, sq]
  have hsq : a ^ 2 + y ^ 2 ≤ ‖w‖ ^ 2 := by rw [hnorm]; gcongr
  rw [reciprocal_zero, poisson]
  refine (Complex.abs_re_le_norm (1 / w ^ (j + 1 + 1))).trans ?_
  rw [norm_div, norm_pow, norm_one, show j + 1 + 1 = j + 2 by omega, pow_add]
  calc
    _ ≤ 1 / (d ^ j * (a ^ 2 + y ^ 2)) := by gcongr
    _ = 1 / d ^ (j + 1) * (d / (a ^ 2 + y ^ 2)) := by
      rw [pow_succ]
      field_simp
      exact pow_succ _ _
    _ ≤ _ := by gcongr

private def momentRegular {ι : Type} (f : ℕ → ℝ → ι → ℝ) : Prop :=
  (∀ j i σ, 1 < σ → HasDerivAt (fun x => f j x i) (-(j + 1 : ℝ) * f (j + 1) σ i) σ) ∧
  (∀ j d, 1 < d → ∃ v : ι → ℝ, Summable v ∧ ∀ i σ, d ≤ σ → ‖f (j + 1) σ i‖ ≤ v i)

private lemma regular_prime (t : ℝ) : momentRegular (primeMoment t) := by
  constructor
  · intro j n σ hσ
    rcases eq_or_ne n 0 with rfl | hn
    · simp [primeMoment, wave, mangoldtWeight, hasDerivAt_const]
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hd : HasDerivAt (fun x : ℝ => (n : ℝ) ^ x)
        ((n : ℝ) ^ σ * log n) σ := by
      simp_rw [rpow_def_of_pos hp]
      simpa using ((hasDerivAt_id' σ).const_mul (log (n : ℝ))).exp
    have hf := ((((hasDerivAt_const σ (log n ^ j * ArithmeticFunction.vonMangoldt n)).div hd
      (rpow_pos_of_pos hp σ).ne').mul_const (cos (t * log n))).div_const (j.factorial : ℝ))
    unfold primeMoment wave mangoldtWeight
    convert hf using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
    have hpow := rpow_pos_of_pos hp σ
    have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    field_simp
    ring
  · intro j d hd
    refine ⟨_, (mangoldt_weight_summable hd (j + 1)).div_const ((j + 1).factorial : ℝ), ?_⟩
    intro n σ hσ
    rcases eq_or_ne n 0 with rfl | hn
    · simp [primeMoment, wave, mangoldtWeight]
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hm : 0 ≤ log n ^ (j + 1) * ArithmeticFunction.vonMangoldt n :=
      mul_nonneg (pow_nonneg (log_natCast_nonneg _) _) ArithmeticFunction.vonMangoldt_nonneg
    have hv : 0 ≤ mangoldtWeight σ (j + 1) n := div_nonneg hm (by positivity)
    rw [primeMoment, wave, norm_div, norm_mul, Real.norm_of_nonneg hv, Real.norm_eq_abs,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (mul_le_of_le_one_right hv (abs_cos_le_one _)).trans ?_
    exact div_le_div_of_nonneg_left hm (by positivity) (rpow_le_rpow_of_exponent_le hn' hσ)

private lemma regular_zero (t : ℝ) : momentRegular (zeroMoment t) := by
  constructor
  · intro j z σ hσ
    have h := (reciprocal_deriv j z.val.re (t - z.val.im) (σ := σ)
      (by linarith [strip_re_lt z])).const_mul (zetaMass z)
    unfold zeroMoment
    rw [mul_left_comm]
    exact h
  · intro j d hd
    have hd' : 0 < d - 1 := by linarith
    refine ⟨_, (base_moment_law t hd).2.1.mul_left (1 / (d - 1) ^ (j + 1)), ?_⟩
    intro z σ hσ
    have hm : 0 ≤ zetaMass z := Nat.cast_nonneg _
    rw [zeroMoment, zeroMoment, norm_mul, Real.norm_of_nonneg hm, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hm
    exact reciprocal_le j (by linarith [strip_re_lt z]) (by linarith)
      (by linarith [strip_re_lt z]) hd'

private lemma regular_trivial (t : ℝ) : momentRegular (trivialMoment t) := by
  constructor
  · intro j n σ hσ
    have h := (reciprocal_deriv j (-(2 * (n + 1 : ℝ))) t (σ := σ)
      (by rw [sub_neg_eq_add]; linarith [Nat.cast_nonneg (α := ℝ) n])).const_sub
      (if j = 0 then 1 / (2 * (n + 1 : ℝ)) else 0)
    simp only [sub_neg_eq_add] at h
    simp only [trivialMoment, Nat.succ_ne_zero, ↓reduceIte, zero_sub, mul_neg]
    exact h
  · intro j d hd
    have hsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℝ) ^ 2)) := by
      simpa only [Nat.cast_add_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine ⟨_, hsum, ?_⟩
    intro n σ hσ
    simp only [trivialMoment, Nat.succ_ne_zero, ↓reduceIte, zero_sub, norm_neg]
    let w : ℂ := ((σ + 2 * (n + 1) : ℝ) : ℂ) + t * Complex.I
    have h1 : n + 1 ≤ ‖w‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp [w]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 ≤ ‖w‖ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (Complex.abs_re_le_norm (1 / w ^ (j + 1 + 1))).trans ?_
    rw [norm_div, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 2).trans (pow_le_pow_right₀ h2 (by omega)))

private lemma differentiate_moment {ι : Type} {f : ℕ → ℝ → ι → ℝ} (hf : momentRegular f)
    (j : ℕ) {σ : ℝ} (hσ : 1 < σ) (hs : Summable (f j σ)) :
    Summable (f (j + 1) σ) ∧ HasDerivAt (fun x => ∑' i, f j x i)
      (-(j + 1 : ℝ) * ∑' i, f (j + 1) σ i) σ := by
  obtain ⟨d, hd, hd'⟩ := exists_between hσ
  obtain ⟨v, hv, hb⟩ := hf.2 j d hd
  have hnext : Summable (f (j + 1) σ) := hv.of_norm_bounded (fun i => hb i σ hd'.le)
  refine ⟨hnext, ?_⟩
  rw [← hnext.tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun i x => f j x i)
    (g' := fun i x => -(j + 1 : ℝ) * f (j + 1) x i) (hv.mul_left ‖-(j + 1 : ℝ)‖)
    isOpen_Ioi isPreconnected_Ioi (fun i x hx => hf.1 j i x (hd.trans hx)) ?_
    (Set.mem_Ioi.mpr hd') hs (Set.mem_Ioi.mpr hd')
  intro i x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb i x (le_of_lt hx)) (norm_nonneg _)

private lemma moment_law (t : ℝ) (j : ℕ) {σ : ℝ} (hσ : 1 < σ) : momentLaw t j σ := by
  induction j generalizing σ with
  | zero => exact base_moment_law t hσ
  | succ j ih =>
    obtain ⟨hp, hz, hg, _⟩ := ih hσ
    obtain ⟨hp', dp⟩ := differentiate_moment (regular_prime t) j hσ hp
    obtain ⟨hz', dz⟩ := differentiate_moment (regular_zero t) j hσ hz
    obtain ⟨hg', dg⟩ := differentiate_moment (regular_trivial t) j hσ hg
    have dpole : HasDerivAt (poleMoment t j) (-(j + 1 : ℝ) * poleMoment t (j + 1) σ) σ := by
      simp only [poleMoment, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
      exact (reciprocal_deriv j 1 t (sub_pos.mpr hσ)).sub_const _
    have he : (fun x => (∑' n, primeMoment t j x n) + ∑' z, zeroMoment t j x z) =ᶠ[𝓝 σ]
        fun x => poleMoment t j x + ∑' n, trivialMoment t j x n := by
      filter_upwards [lt_mem_nhds hσ] with x hx using (ih hx).2.2.2
    have h := ((dp.add dz).congr_of_eventuallyEq he.symm).unique (dpole.add dg)
    rw [← mul_add, ← mul_add] at h
    exact ⟨hp', hz', hg', mul_left_cancel₀ (by exact neg_ne_zero.mpr (by positivity)) h⟩

private def blend (u : ℝ) (f : ℕ → ℝ → ℝ) :=
  let p := 13.5 * u
  let σ := 1 + 12.58 * u
  f 0 σ + p * f 1 σ + (680 / 759 * p ^ 2) * f 2 σ + (778 / 759 * p ^ 3) * f 3 σ +
    (280 / 6831 * p ^ 4) * f 4 σ + (9800 / 6831 * p ^ 5) * f 5 σ -
      0.439 * f 0 (1 - 0.92 * u + shift u)

private lemma hasSum_blend {ι : Type} {f : ℕ → ℝ → ι → ℝ} {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ 1 / 102) (hs : ∀ j σ, 1 < σ → Summable (f j σ)) :
    HasSum (fun i => blend u (fun j σ => f j σ i)) (blend u (fun j σ => ∑' i, f j σ i)) := by
  let p := 13.5 * u
  have h (j : ℕ) := (hs j (1 + 12.58 * u) (by linarith)).hasSum
  have h' := (hs 0 (1 - 0.92 * u + shift u) (by unfold shift; linarith)).hasSum
  exact ((((((h 0).add ((h 1).mul_left p)).add ((h 2).mul_left (680 / 759 * p ^ 2))).add
    ((h 3).mul_left (778 / 759 * p ^ 3))).add ((h 4).mul_left (280 / 6831 * p ^ 4))).add
    ((h 5).mul_left (9800 / 6831 * p ^ 5))).sub (h'.mul_left 0.439)

private lemma raw_moments (u : ℝ) (w : ℂ) :
    (rawTransform u w).re =
      (1 / (w + 13.5 * u)).re + (13.5 * u) * (1 / (w + 13.5 * u) ^ 2).re +
      (680 / 759 * (13.5 * u) ^ 2) * (1 / (w + 13.5 * u) ^ 3).re +
      (778 / 759 * (13.5 * u) ^ 3) * (1 / (w + 13.5 * u) ^ 4).re +
      (280 / 6831 * (13.5 * u) ^ 4) * (1 / (w + 13.5 * u) ^ 5).re +
      (9800 / 6831 * (13.5 * u) ^ 5) * (1 / (w + 13.5 * u) ^ 6).re := by
  simp only [← Complex.re_ofReal_mul, ← Complex.add_re]
  congr 1
  unfold rawTransform
  push_cast
  simp only [one_div, ← inv_pow]
  ring

private lemma blend_reciprocal (u a y : ℝ) :
    blend u (fun j σ => reciprocalMoment j (σ - a) y) = transform u (1 - 0.92 * u - a) y := by
  have he : ((1 + 12.58 * u - a : ℝ) : ℂ) + y * Complex.I =
      ((1 - 0.92 * u - a : ℝ) : ℂ) + y * Complex.I + 13.5 * u := by
    push_cast
    ring
  dsimp only [blend, transform]
  rw [reciprocal_zero (1 - 0.92 * u + shift u - a),
    show 1 - 0.92 * u + shift u - a = 1 - 0.92 * u - a + shift u by ring, raw_moments]
  simp only [reciprocalMoment, he, Nat.reduceAdd, pow_one]

private lemma blend_prime (u t : ℝ) (n : ℕ) :
    blend u (fun j σ => primeMoment t j σ n) = wave (testWeight u) t n := by
  simp only [blend, primeMoment, wave, mangoldtWeight, testWeight, Nat.factorial]
  push_cast
  ring

private lemma blend_zero (u t : ℝ) (z : zetaStrip) :
    blend u (fun j σ => zeroMoment t j σ z) =
    zetaMass z * transform u (1 - 0.92 * u - z.val.re) (t - z.val.im) := by
  rw [← blend_reciprocal]
  unfold blend zeroMoment
  ring

private lemma blend_trivial (u t : ℝ) (n : ℕ) :
    blend u (fun j σ => trivialMoment t j σ n) =
      0.561 / (2 * (n + 1 : ℝ)) - transform u (1 - 0.92 * u + 2 * (n + 1)) t := by
  rw [← sub_neg_eq_add (1 - 0.92 * u), ← blend_reciprocal]
  simp only [blend, trivialMoment, sub_neg_eq_add, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  ring

private lemma blend_pole (u t : ℝ) :
    blend u (poleMoment t) = transform u (-0.92 * u) t -
      0.561 / 2 * (log π + eulerMascheroniConstant) := by
  rw [show -0.92 * u = 1 - 0.92 * u - 1 by ring, ← blend_reciprocal]
  simp only [blend, poleMoment, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  ring

private lemma blend_relation {p z a g : ℕ → ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (h : ∀ j σ, 1 < σ → p j σ + z j σ = a j σ + g j σ) :
    blend u p + blend u z = blend u a + blend u g := by
  have hσ : 1 < 1 + 12.58 * u := by linarith
  have hd : 1 < 1 - 0.92 * u + shift u := by unfold shift; linarith
  unfold blend
  linear_combination h 0 _ hσ + (13.5 * u) * h 1 _ hσ + (680 / 759 * (13.5 * u) ^ 2) * h 2 _ hσ +
    (778 / 759 * (13.5 * u) ^ 3) * h 3 _ hσ + (280 / 6831 * (13.5 * u) ^ 4) * h 4 _ hσ +
    (9800 / 6831 * (13.5 * u) ^ 5) * h 5 _ hσ - 0.439 * h 0 _ hd

private lemma blended_zero_sum {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) (t : ℝ) :
    HasSum (fun z : zetaStrip => zetaMass z * transform u (1 - 0.92 * u - z.val.re)
      (t - z.val.im)) (transform u (-0.92 * u) t + gammaTerm u t - testSum u t) := by
  have hp := hasSum_blend (f := primeMoment t) hu hu' (fun j _ hσ => (moment_law t j hσ).1)
  have hz := hasSum_blend (f := zeroMoment t) hu hu' (fun j _ hσ => (moment_law t j hσ).2.1)
  have hg := hasSum_blend (f := trivialMoment t) hu hu' (fun j _ hσ => (moment_law t j hσ).2.2.1)
  simp only [blend_prime] at hp
  simp only [blend_zero] at hz
  simp only [blend_trivial] at hg
  have h := blend_relation (p := fun j σ => ∑' n, primeMoment t j σ n)
    (z := fun j σ => ∑' z, zeroMoment t j σ z) (a := poleMoment t)
    (g := fun j σ => ∑' n, trivialMoment t j σ n) hu hu' (fun j _ hσ => (moment_law t j hσ).2.2.2)
  rw [blend_pole, ← hp.tsum_eq, ← hg.tsum_eq] at h
  unfold gammaTerm testSum
  convert hz using 1
  linarith only [h]

open scoped ComplexConjugate in
private lemma zero_conjugate_order {z : ℂ} (hz : riemannZeta z = 0) :
    analyticOrderNatAt riemannZeta (conj z) = analyticOrderNatAt riemannZeta z := by
  have hz' : riemannZeta (conj z) = 0 := by rw [riemannZeta_conj, hz, map_zero]
  have h1 : z ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
  have h2 : conj z ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz')
  have hne : analyticOrderAt riemannZeta z ≠ ⊤ := by
    refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (x := 2) (by simp) h1 ?_
    rw [analyticOrderAt_eq_zero.mpr (.inr (riemannZeta_ne_zero_of_one_le_re (by norm_num)))]
    simp
  have he (k : ℕ) : conj ∘ iteratedDeriv k riemannZeta ∘ conj = iteratedDeriv k riemannZeta := by
    induction k with
    | zero => funext s; simp [riemannZeta_conj]
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact (deriv_conj_conj.symm.trans (congrArg deriv ih))
  have hc (k : ℕ) :
      iteratedDeriv k riemannZeta (conj z) = 0 ↔ iteratedDeriv k riemannZeta z = 0 := by
    conv_rhs => rw [← he k]
    simp
  have ho : analyticOrderAt riemannZeta (conj z) = analyticOrderNatAt riemannZeta z := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticOn_riemannZeta _ h2)]
    have hn := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (analyticOn_riemannZeta _ h1)).mp (Nat.cast_analyticOrderNatAt hne).symm
    exact ⟨fun k hk => (hc k).mpr (hn.1 k hk), fun h => hn.2 ((hc _).mp h)⟩
  exact congrArg ENat.toNat ho |>.trans (by simp)

open RiemannXi in
open scoped ComplexConjugate in
private def stripReflect (z : zetaStrip) : zetaStrip := by
  have h : riemannZeta (conj z.val) = 0 := by rw [riemannZeta_conj, z.property.1, map_zero]
  have hx := (riemannXi_eq_zero_and_order_eq h (by rw [Complex.conj_re]; exact z.property.2)).1
  exact ⟨1 - conj z.val, strip_of_xi_zero (by rw [riemannXi_one_sub]; exact hx)⟩

private def stripReflection : zetaStrip ≃ zetaStrip where
  toFun := stripReflect
  invFun := stripReflect
  left_inv z := by apply Subtype.ext; simp [stripReflect]
  right_inv z := by apply Subtype.ext; simp [stripReflect]

open RiemannXi in
open scoped ComplexConjugate in
private lemma reflection_mass (z : zetaStrip) : zetaMass (stripReflection z) = zetaMass z := by
  have h : riemannZeta (conj z.val) = 0 := by rw [riemannZeta_conj, z.property.1, map_zero]
  have ho := (riemannXi_eq_zero_and_order_eq h (by rw [Complex.conj_re]; exact z.property.2)).2
  have h' := (riemannXi_eq_zero_and_order_eq (stripReflection z).property.1
    (stripReflection z).property.2).2
  unfold zetaMass
  rw [← h']
  change (analyticOrderNatAt riemannXi (1 - conj z.val) : ℝ) = _
  rw [analyticOrderNatAt_riemannXi_one_sub, ho, zero_conjugate_order z.property.1]

private def rightShare (x : ℝ) : ℝ :=
  if x < 1 / 2 then 0 else if x = 1 / 2 then 1 / 2 else 1

private lemma rightShare_reflect (x : ℝ) : 1 - rightShare (1 - x) = rightShare x := by
  rcases lt_trichotomy x (1 / 2) with h | h | h
  · rw [rightShare, rightShare, ite_eq_left h, ite_eq_right (by linarith : ¬1 - x < 1 / 2),
      ite_eq_right (by linarith : 1 - x ≠ 1 / 2)]
    ring
  · norm_num [h, rightShare]
  · rw [rightShare, rightShare, ite_eq_left (by linarith : 1 - x < 1 / 2),
      ite_eq_right h.not_gt, ite_eq_right h.ne']
    ring

private lemma pair_zero_sum {u t v : ℝ}
    (h : HasSum (fun z : zetaStrip => zetaMass z * transform u (1 - 0.92 * u - z.val.re)
      (t - z.val.im)) v) : HasSum (zeroTerm u t) v := by
  let f (z : zetaStrip) := zetaMass z * transform u (1 - 0.92 * u - z.val.re) (t - z.val.im)
  change HasSum f v at h
  let g (z : zetaStrip) := rightShare z.val.re * f z
  have hg : Summable g := h.summable.norm.of_norm_bounded fun z => by
    have he : ‖rightShare z.val.re‖ ≤ 1 := by
      unfold rightShare
      split_ifs <;> norm_num
    unfold g
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) he
  have hr := stripReflection.hasSum_iff.mpr (h.sub hg.hasSum)
  have hc := hg.hasSum.add hr
  rw [add_sub_cancel] at hc
  let F (z : zetaStrip) := zetaMass z * rightShare z.val.re * pairTerm u z.val.re (t - z.val.im)
  have hF : HasSum F v := by
    refine hc.congr_fun fun z => ?_
    have hre : (stripReflection z).val.re = 1 - z.val.re := by simp [stripReflection, stripReflect]
    have him : (stripReflection z).val.im = z.val.im := by simp [stripReflection, stripReflect]
    simp only [g, f, F, Function.comp_apply, hre, him, reflection_mass, pairTerm]
    rw [show 1 - 0.92 * u - (1 - z.val.re) = z.val.re - 0.92 * u by ring,
      show rightShare (1 - z.val.re) = 1 - rightShare z.val.re by
        linarith only [rightShare_reflect z.val.re]]
    ring
  let e (z : rightZeros) : zetaStrip := ⟨z.val, z.property.1,
    lt_of_lt_of_le (by norm_num) z.property.2⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hsub : ∀ z, z ∉ Set.range e → F z = 0 := by
    intro z hz
    have hl : z.val.re < 1 / 2 := lt_of_not_ge fun h => hz ⟨⟨z.val, z.property.1, h⟩, rfl⟩
    simp only [F, rightShare, ite_eq_left hl, mul_zero, zero_mul]
  refine ((he.hasSum_iff hsub).mpr hF).congr_fun fun z => ?_
  simp only [Function.comp_apply, F, e, zetaMass, rightShare, zeroTerm,
    ite_eq_right (not_lt.mpr z.property.2)]

private lemma test_partial_fractions {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) (t : ℝ) :
    HasSum (zeroTerm u t) (transform u (-0.92 * u) t + gammaTerm u t - testSum u t) :=
  pair_zero_sum (blended_zero_sum hu hu' t)

private lemma gamma_summand_zero {u m : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) (hm : 1 ≤ m) :
    0.561 / (2 * m) - transform u (1 - 0.92 * u + 2 * m) 0 ≤
      0.3 / m - 0.3 / (m + 1) := by
  let x := 1 - 0.92 * u + 2 * m
  have hx : 2 * m ≤ x := by unfold x; linarith
  have hx' : x ≤ 2 * m + 1 := by unfold x; linarith
  have hm' : 0 < m := by linarith
  have hδ : 0 < shift u := by unfold shift; linarith
  have he := (abs_le.mp (raw_error_re hu hu' (x := x) (by linarith) (y := 0)
    (by nlinarith))).1
  rw [poisson_zero (by linarith), zero_pow (by decide : 2 ≠ 0), add_zero] at he
  have h1 := one_div_le_one_div_of_le (by linarith : 0 < x) hx'
  have h2 := one_div_le_one_div_of_le (by linarith : 0 < x) (show x ≤ x + shift u by linarith)
  have h3 : 0.003 / x ^ 2 ≤ 0.003 / (2 * m) ^ 2 := by gcongr
  have h4 : 0.561 / (2 * m) - 0.561 * (1 / (2 * m + 1)) + 0.003 / (2 * m) ^ 2 ≤
      0.3 / m - 0.3 / (m + 1) := by
    field_simp
    nlinarith
  change 0.561 / (2 * m) - transform u x 0 ≤ _
  rw [transform, poisson_zero (by linarith)]
  linarith only [he, h1, h2, h3, h4]

private lemma gamma_pole_zero {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) :
    transform u (-0.92 * u) 0 + gammaTerm u 0 ≤ 0.5142 / u := by
  have hπ : log 2 ≤ log π := log_le_log (by norm_num) (by linarith [pi_gt_three])
  have hg : gammaTerm u 0 ≤ 0 := by
    let f (n : ℕ) := 0.561 / (2 * (n + 1 : ℝ)) - transform u (1 - 0.92 * u + 2 * (n + 1)) 0
    have hs : ∑' n, f n ≤ 0.3 := by
      by_cases hh : Summable f
      · apply le_of_tendsto hh.hasSum.tendsto_sum_nat
        filter_upwards with N
        let g (n : ℕ) := 0.3 / (n + 1 : ℝ)
        calc
          _ ≤ ∑ n ∈ Finset.range N, (g n - g (n + 1)) := by
            apply Finset.sum_le_sum
            intro n _
            simpa only [g, f, Nat.cast_add_one] using
              gamma_summand_zero hu hu' (m := n + 1) (by simp)
          _ ≤ 0.3 := by
            rw [Finset.sum_range_sub']
            unfold g
            norm_num
            positivity
      · rw [tsum_eq_zero_of_not_summable hh]
        norm_num
    change -0.561 / 2 * (log π + eulerMascheroniConstant) + ∑' n, f n ≤ 0
    linarith only [hs, hπ, log_two_gt_d9, one_half_lt_eulerMascheroniConstant]
  have hs : 0 < -0.92 * u + shift u := by unfold shift; linarith
  have hraw : shape (-0.92) / u ≤ 0.5142 / u :=
    div_le_div_of_nonneg_right (by norm_num [shape]) hu.le
  rw [transform, raw_real_scaled hu, poisson_zero hs]
  linarith only [hraw, hg, one_div_pos.mpr hs]

private lemma gamma_transform_lower {u x t Y : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (hx : 2 ≤ x) (ht : |t| ≤ Y) :
    (0.561 * x - 0.28) / (x ^ 2 + Y ^ 2) ≤ transform u x t := by
  have hd : 0 < x ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have he := (abs_le.mp (raw_error_re hu hu' (x := x) (y := t) (by linarith)
    (by nlinarith [sq_nonneg t]))).1
  have hs : 0 ≤ shift u := by unfold shift; linarith
  have hs' : x + shift u ≤ x + 0.62 := by unfold shift; linarith
  have hq : poisson (x + shift u) t ≤ (x + 0.62) / (x ^ 2 + t ^ 2) := by
    unfold poisson
    have hx' : 0 < x := by linarith
    gcongr
    linarith
  have hle : t ^ 2 ≤ Y ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  refine (div_le_div_of_nonneg_left (by linarith : 0 ≤ 0.561 * x - 0.28) hd
    (add_le_add le_rfl hle)).trans ?_
  unfold transform
  unfold poisson at he
  have hr : (0.561 * x - 0.28) / (x ^ 2 + t ^ 2) ≤ x / (x ^ 2 + t ^ 2) -
      0.003 / (x ^ 2 + t ^ 2) - 0.439 * ((x + 0.62) / (x ^ 2 + t ^ 2)) := by
    rw [← sub_div, ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  linarith only [hr, he, hq]

private def gammaMajor (u Y m : ℝ) :=
  1 / (m + 16) + 0.561 / 4 * log ((1 - 0.92 * u + 2 * m) ^ 2 + Y ^ 2)

private lemma gamma_telescope {u t Y m : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (hY : 70 ≤ Y) (ht : |t| ≤ Y) (hm : 1 ≤ m) :
    -transform u (1 - 0.92 * u + 2 * m) t ≤ gammaMajor u Y m - gammaMajor u Y (m + 1) := by
  let x := 1 - 0.92 * u + 2 * m
  have hx : 2 * m ≤ x := by unfold x; linarith
  have hx' : 2 ≤ x := by linarith
  have hd : 0 < x ^ 2 + Y ^ 2 := by nlinarith [sq_nonneg x]
  have hd' : 0 < (x + 2) ^ 2 + Y ^ 2 := by nlinarith [sq_nonneg (x + 2)]
  have hl := log_le_sub_one_of_pos (div_pos hd' hd)
  rw [log_div hd'.ne' hd.ne', div_sub_one hd.ne',
    show (x + 2) ^ 2 + Y ^ 2 - (x ^ 2 + Y ^ 2) = 4 * x + 4 by ring] at hl
  have ht' := gamma_transform_lower hu hu' hx' ht
  have hs : 0.841 / (x ^ 2 + Y ^ 2) ≤ 1 / (m + 16) - 1 / (m + 1 + 16) := by
    have hm0 : 0 < m := by linarith
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hd (by positivity)]
    nlinarith [sq_nonneg (m - 16)]
  have he : 0.841 / (x ^ 2 + Y ^ 2) = 0.561 / 4 * ((4 * x + 4) / (x ^ 2 + Y ^ 2)) -
      (0.561 * x - 0.28) / (x ^ 2 + Y ^ 2) := by ring
  unfold gammaMajor
  rw [show 1 - 0.92 * u + 2 * (m + 1) = x + 2 by unfold x; ring]
  change -transform u x t ≤ 1 / (m + 16) + 0.561 / 4 * log (x ^ 2 + Y ^ 2) - _
  linarith only [hs, he, ht', hl]

private lemma gamma_major_bound {u L : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102) (hL : 17 ≤ L)
    (N : ℕ) :
    0.561 / 2 * (harmonic N : ℝ) + gammaMajor u (4 * exp L) 1 -
      gammaMajor u (4 * exp L) (N + 1) ≤
      0.561 / 2 * (log π + eulerMascheroniConstant) + 0.2805 * L := by
  have hY : 18 ≤ exp L := by linarith [add_one_le_exp L]
  have h1 := log_le_log (show 0 < (1 - 0.92 * u + 2 * 1) ^ 2 + (4 * exp L) ^ 2 by positivity)
    (show (1 - 0.92 * u + 2 * 1) ^ 2 + (4 * exp L) ^ 2 ≤ (4 * exp L) ^ 2 * 1.01 by
      nlinarith [show 0 ≤ 1 - 0.92 * u + 2 * 1 by linarith])
  rw [log_mul (by positivity) (by norm_num), log_pow, log_mul (by norm_num) (by positivity),
    log_exp, show log 4 = 2 * log 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num] at h1
  have h2 := log_le_log (show 0 < (2 * ((N : ℝ) + 1)) ^ 2 by positivity)
    (show (2 * ((N : ℝ) + 1)) ^ 2 ≤ (1 - 0.92 * u + 2 * (N + 1)) ^ 2 + (4 * exp L) ^ 2 by
      have hn : 0 ≤ (N : ℝ) := by positivity
      nlinarith [mul_nonneg (show 0 ≤ 1 - 0.92 * u by linarith) hn, sq_nonneg (4 * exp L)])
  rw [log_pow, log_mul (by norm_num) (by positivity)] at h2
  have h3 := eulerMascheroniSeq_lt_eulerMascheroniConstant N
  unfold eulerMascheroniSeq at h3
  push_cast at h1 h2 h3
  unfold gammaMajor
  linarith only [h1, h2, h3, log_le_sub_one_of_pos (show (0 : ℝ) < 1.01 by norm_num),
    log_two_lt_d9, log_three_gt_d9, log_le_log (by norm_num) pi_gt_three.le,
    show 0 ≤ 1 / ((N : ℝ) + 1 + 16) by positivity]

private lemma gamma_pole_high {u t L : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (ht : 2 < |t|) (hL : 17 ≤ L) (ht' : |t| ≤ 4 * exp L) :
    transform u (-0.92 * u) t + gammaTerm u t ≤ 0.281 * L := by
  let f (n : ℕ) := 0.561 / (2 * (n + 1 : ℝ)) - transform u (1 - 0.92 * u + 2 * (n + 1)) t
  have hs : ∑' n, f n ≤ 0.561 / 2 * (log π + eulerMascheroniConstant) + 0.2805 * L := by
    by_cases hh : Summable f
    · apply le_of_tendsto hh.hasSum.tendsto_sum_nat
      filter_upwards with N
      let g (n : ℕ) := gammaMajor u (4 * exp L) (n + 1)
      refine le_trans ?_ (gamma_major_bound hu hu' hL N)
      have hsum : ∑ n ∈ Finset.range N, (0.561 / 2 * ((n + 1 : ℝ)⁻¹) + (g n - g (n + 1))) =
          0.561 / 2 * (harmonic N : ℝ) + gammaMajor u (4 * exp L) 1 -
            gammaMajor u (4 * exp L) (N + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub', ← Finset.mul_sum, harmonic]
        push_cast
        simp [g, add_sub_assoc]
      rw [← hsum]
      refine Finset.sum_le_sum fun n _ => ?_
      have h := gamma_telescope hu hu' (by linarith [add_one_le_exp L]) ht' (m := n + 1) (by simp)
      unfold f g
      rw [Nat.cast_add_one, ← div_div, div_eq_mul_inv _ ((n : ℝ) + 1)]
      linarith only [h]
    · rw [tsum_eq_zero_of_not_summable hh]
      have := log_nonneg (show 1 ≤ π by linarith [pi_gt_three])
      have := one_half_lt_eulerMascheroniConstant
      linarith
  have hp : transform u (-0.92 * u) t ≤ 0.001 := by
    have ht2 : 4 ≤ t ^ 2 := by nlinarith [sq_abs t]
    have hd : 4 ≤ (-0.92 * u) ^ 2 + t ^ 2 := by nlinarith
    have he := (abs_le.mp (raw_error_re hu hu' (x := -0.92 * u) le_rfl (y := t)
      (by linarith))).2
    have hp1 : poisson (-0.92 * u) t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hp2 : 0 ≤ poisson (-0.92 * u + shift u) t :=
      div_nonneg (by unfold shift; linarith) (by positivity)
    have hp3 : 0.003 / ((-0.92 * u) ^ 2 + t ^ 2) ≤ 0.001 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    unfold transform
    linarith only [hp1, hp2, hp3, he]
  change _ + (-0.561 / 2 * (log π + eulerMascheroniConstant) + ∑' n, f n) ≤ _
  linarith only [hs, hp, hL]

private lemma zero_mult_pos {z : ℂ} (hz : riemannZeta z = 0) :
    1 ≤ (analyticOrderNatAt riemannZeta z : ℝ) := by
  have h1 : z ≠ 1 := fun he => riemannZeta_one_ne_zero (he ▸ hz)
  have ha := (analyticOn_riemannZeta z h1).analyticOrderAt_ne_zero.mpr hz
  have hb : analyticOrderAt riemannZeta z ≠ ⊤ := by
    refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (x := 2) (by simp) h1 ?_
    rw [analyticOrderAt_eq_zero.mpr (.inr (riemannZeta_ne_zero_of_one_le_re (by norm_num)))]
    simp
  have : 1 ≤ analyticOrderNatAt riemannZeta z := by
    unfold analyticOrderNatAt
    generalize analyticOrderAt riemannZeta z = a at *
    cases a using ENat.recTopCoe <;> simp_all
    omega
  exact_mod_cast this

private lemma zeroTerm_nonneg {u t T : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 102)
    (hb : ∀ w : ℂ, riemannZeta w = 0 → |w.im| ≤ T + 32 → 0.92 * u ≤ 1 - w.re)
    (ht : |t| ≤ T) (w : rightZeros) : 0 ≤ zeroTerm u t w := by
  have hw := w.property.1
  have hr := w.property.2
  have hr' : w.val.re ≤ 1 := le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hw
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split <;> norm_num)) ?_
  rcases le_or_gt w.val.re (1 - 0.92 * u) with h | h
  · exact pair_near hu hu' hr h
  apply pair_far hu hu' (by linarith) hr'
  have hx : T + 32 < |w.val.im| := by
    by_contra! hle
    linarith only [hb _ hw hle, h]
  linarith [abs_sub_abs_le_abs_sub w.val.im t, abs_sub_comm t w.val.im]

private lemma worse_zero {z : ℂ} (hz : riemannZeta z = 0) (ht : 2 < |z.im|)
    (hbad : cutoff z.im * (1 - z.re) < 1 / 6) :
    ∃ w : ℂ, riemannZeta w = 0 ∧ |w.im| ≤ 4 * |z.im| + 32 ∧ 1 - w.re < 0.92 * (1 - z.re) := by
  by_contra! hall
  let u := 1 - z.re
  let L := cutoff z.im
  have hL : 17 ≤ L := le_max_left _ _
  have htL : |z.im| ≤ exp L := (log_le_iff_le_exp (by linarith)).mp (le_max_right _ _)
  have hu : 0 < u := sub_pos.mpr (lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  have hu' : u ≤ 1 / 102 := by
    change L * u < 1 / 6 at hbad
    nlinarith only [hbad, mul_le_mul_of_nonneg_right hL hu.le]
  have hr : 1 / 2 < z.re := by unfold u at hu'; linarith
  have hb (t : ℝ) (h : |t| ≤ 4 * |z.im|) := zeroTerm_nonneg hu hu' hall h
  have hsum (t : ℝ) (h : |t| ≤ 4 * |z.im|) :
      testSum u t ≤ transform u (-0.92 * u) t + gammaTerm u t := by
    rw [← sub_nonneg, ← (test_partial_fractions hu hu' t).tsum_eq]
    exact tsum_nonneg (hb t h)
  have hlarge (t : ℝ) (h : 2 < |t|) (h' : |t| ≤ 4 * |z.im|) :
      transform u (-0.92 * u) t + gammaTerm u t ≤ 0.281 * L :=
    gamma_pole_high hu hu' h hL (h'.trans (by gcongr))
  have h0 : testSum u 0 ≤ 0.5142 / u :=
    (hsum 0 (by rw [abs_zero]; positivity)).trans (gamma_pole_zero hu hu')
  have h1 : testSum u z.im ≤ 0.281 * L - 0.3916 / u := by
    let w : rightZeros := ⟨z, hz, hr.le⟩
    have ht' : |z.im| ≤ 4 * |z.im| := by linarith
    have hs := (test_partial_fractions hu hu' z.im).summable.le_tsum w
      (fun w _ => hb _ ht' w)
    rw [(test_partial_fractions hu hu' z.im).tsum_eq] at hs
    have hm : 0.3916 / u ≤ zeroTerm u z.im w := by
      simp only [zeroTerm, w, sub_self, ite_eq_right hr.ne', mul_one]
      have hh := pair_at_zero hu hu'
      rw [show 1 - u = z.re by unfold u; ring] at hh
      exact hh.trans (le_mul_of_one_le_left (le_trans (by positivity) hh) (zero_mult_pos hz))
    linarith only [hm, hs, hlarge _ ht ht']
  have hk (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ 4) : testSum u (k * z.im) ≤ 0.281 * L := by
    have h : |k * z.im| ≤ 4 * |z.im| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < k)]
      gcongr
    refine (hsum _ h).trans (hlarge _ ?_ h)
    rw [abs_mul, abs_of_pos (by linarith : 0 < k)]
    nlinarith
  have hs := four_harmonics (t := z.im) (testWeight_nonneg hu hu') (test_hasSum hu hu' _)
    (test_hasSum hu hu' _) (test_hasSum hu hu' _) (test_hasSum hu hu' _) (test_hasSum hu hu' _)
  have hl : L < (1 / 6) / u := (lt_div_iff₀ hu).mpr hbad
  have h2 := hk 2 (by norm_num) (by norm_num)
  have h3 := hk 3 (by norm_num) (by norm_num)
  have h4 := hk 4 (by norm_num) (by norm_num)
  simp only [div_eq_mul_inv] at hl h0 h1
  linarith only [hl, h0, h1, h2, h3, h4, hs, inv_pos.mpr hu]

private lemma bad_zero_descent
    (hlow : ∀ z : ℂ, riemannZeta z = 0 → |z.im| ≤ 2 → z.re < 99 / 100)
    {z : ℂ} (hz : riemannZeta z = 0) (ht : 2 < |z.im|)
    (hbad : cutoff z.im * (1 - z.re) < 1 / 6) :
    ∃ w : ℂ, riemannZeta w = 0 ∧ 2 < |w.im| ∧
      cutoff w.im * (1 - w.re) < 0.999 * (cutoff z.im * (1 - z.re)) := by
  obtain ⟨w, hw, hi, hr⟩ := worse_zero hz ht hbad
  have hz' : 0 < 1 - z.re := sub_pos.mpr
    (lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  have hw' : 0 < 1 - w.re := sub_pos.mpr
    (lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hw)
  have hc : 17 ≤ cutoff z.im := le_max_left _ _
  have ht' : 2 < |w.im| := by
    by_contra! he
    nlinarith only [hr, hlow w hw he, hbad, mul_le_mul_of_nonneg_right hc hz'.le]
  refine ⟨w, hw, ht', ?_⟩
  have hzexp : |z.im| ≤ exp (cutoff z.im) :=
    (log_le_iff_le_exp (by linarith)).mp (le_max_right _ _)
  have hc' : 2 ^ 10 ≤ exp (cutoff z.im) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    norm_num
    linarith only [log_two_lt_d9, hc]
  have hlog := log_le_log (by linarith : 0 < |w.im|)
    (show |w.im| ≤ (2 ^ 2 * 1.025) * exp (cutoff z.im) by linarith)
  rw [log_mul (by norm_num) (exp_pos _).ne', log_mul (by norm_num) (by norm_num), log_pow,
    log_exp] at hlog
  push_cast at hlog
  have hl : cutoff w.im ≤ cutoff z.im + 1.42 := by
    apply max_le (by linarith)
    linarith only [hlog, log_two_lt_d9, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.025)]
  calc
    _ ≤ (cutoff z.im + 1.42) * (1 - w.re) := mul_le_mul_of_nonneg_right hl hw'.le
    _ < (cutoff z.im + 1.42) * (0.92 * (1 - z.re)) := mul_lt_mul_of_pos_left hr (by linarith)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hc hz'.le, hz']

open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted

/-- If every zeta zero of ordinate at most two in absolute value has real part below `0.99`,
then any zeta zero of greater absolute ordinate `T` satisfies
`(1 - Re z) * max 17 (log T) ≥ 1 / 6`.

Source: [H. Kadiri, *Une région explicite sans zéros pour la fonction ζ de Riemann*
(§2.3, the trigonometric polynomial of degree four)][kadiri2005region]. -/
public theorem zero_free_capped
    (hlow : ∀ z : ℂ, riemannZeta z = 0 → |z.im| ≤ 2 → z.re < 99 / 100)
    {z : ℂ} (hz : riemannZeta z = 0) (ht : 2 < |z.im|) :
    1 / 6 ≤ max 17 (Real.log |z.im|) * (1 - z.re) := by
  by_contra! hbad
  obtain ⟨c, hc, hregion⟩ :=
    riemannZeta_ne_zero_of_classical_zero_free_region
  have hdesc (n : ℕ) : ∃ w : ℂ, riemannZeta w = 0 ∧ 2 < |w.im| ∧
      cutoff w.im * (1 - w.re) < 0.999 ^ n * (1 / 6) := by
    induction n with
    | zero => exact ⟨z, hz, ht, by rw [pow_zero, one_mul]; exact hbad⟩
    | succ n ih =>
      obtain ⟨w, hw, ht', hw'⟩ := ih
      have hpow := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 0.999) (by norm_num) (n := n)
      obtain ⟨v, hv, htv, hv'⟩ := bad_zero_descent hlow hw ht' (by linarith)
      exact ⟨v, hv, htv, by rw [pow_succ]; linarith⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 3 * c by positivity)
    (by norm_num : (0.999 : ℝ) < 1)
  obtain ⟨w, hw, ht', hw'⟩ := hdesc n
  have hw1 : w ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hw)
  have hwre : 0 < 1 - w.re := sub_pos.mpr
    (lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hw)
  have hpos : 0 < log (2 + |w.im|) := log_pos (by linarith)
  have hb : c ≤ (1 - w.re) * log (2 + |w.im|) := by
    rw [← div_le_iff₀ hpos]
    exact le_of_not_gt fun h => hregion w hw1 (by linarith) hw
  have hl : log (2 + |w.im|) ≤ 2 * cutoff w.im := by
    have h := log_le_log (by positivity : 0 < 2 + |w.im|)
      (show 2 + |w.im| ≤ 2 * |w.im| by linarith)
    rw [log_mul (by norm_num) (by linarith)] at h
    linarith only [h, log_two_lt_d9, show 17 ≤ cutoff w.im from le_max_left _ _,
      show log |w.im| ≤ cutoff w.im from le_max_right _ _]
  linarith only [hb, mul_le_mul_of_nonneg_left hl hwre.le, hw', hn]

end

end MetaMathlibExt
