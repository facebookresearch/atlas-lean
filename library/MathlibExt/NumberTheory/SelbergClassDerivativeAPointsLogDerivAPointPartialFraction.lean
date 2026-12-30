/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.Basic
public import MathlibExt.NumberTheory.SelbergClassFunction
public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsHasSumLogDerivZero

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Linearity
import MathlibExt.Analysis.Complex.PhragmenLindelofPolynomial
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.Analysis.SpecialFunctions.Gamma.StripUpperBound

/-!
# Local partial fractions at the a-points of a Selberg class derivative

`MetaMathlibExt.SelbergClassFunction.logDeriv_aPoint_partialFraction` estimates the logarithmic
derivative of $F^{(k)} - a$ high in a fixed vertical strip. Subtracting the pole terms for
a-points within one unit of the evaluation height leaves an error bounded by $C \log \Im s$.

## References

M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui,
*On the a-Points of the kth Derivative of an L-Function in the Selberg Class*,
INTEGERS 24 (2024), Article A11, Lemma 5.
-/

namespace MetaMathlibExt.SelbergClassFunction

open Complex Filter Metric Set Topology

-- Far to the right the first nonzero coefficient dominates the entire tail, uniformly in height.
private lemma exists_lseries_lower_bound (c : ℕ → ℂ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hlead : c ℓ ≠ 0) (hprev : ∀ n, 0 < n → n < ℓ → c n = 0)
    (hsum : LSeriesSummable c 2) :
    ∃ E : ℝ, 2 ≤ E ∧ ∀ s : ℂ, E ≤ s.re →
      ‖c ℓ‖ / (2 * (ℓ : ℝ) ^ s.re) ≤ ‖LSeries c s‖ := by
  let q : ℝ := (ℓ : ℝ) / ((ℓ : ℝ) + 1)
  let M : ℝ := (ℓ : ℝ) ^ (2 : ℝ) * ∑' n, ‖LSeries.term c 2 n‖
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hq₀ : 0 < q := div_pos hℓR (by positivity)
  have hq₁ : q < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hlim : Tendsto (fun x : ℝ ↦ q ^ (x - 2) * M) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using ((tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq₁).comp
      (tendsto_atTop_add_const_right atTop (-2) tendsto_id)).mul tendsto_const_nhds
  obtain ⟨E, hE⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (half_pos (norm_pos_iff.mpr hlead)))
  refine ⟨max 2 E, le_max_left _ _, fun s hs ↦ ?_⟩
  have hs₂ : 2 ≤ s.re := (le_max_left _ _).trans hs
  have hsumₛ : Summable (fun n ↦ ‖LSeries.term c s n‖) :=
    hsum.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
      LSeries.norm_term_le_of_re_le_re c (by simpa using hs₂) n)
  let tail : ℕ → ℂ := fun n ↦ if ℓ < n then LSeries.term c s n else 0
  have ht : Summable (fun n ↦ ‖tail n‖) :=
    hsumₛ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (by
      intro n
      by_cases h : ℓ < n <;> simp [tail, h])
  have hsplit : LSeries c s = LSeries.term c s ℓ + ∑' n, tail n := by
    rw [LSeries, hsumₛ.of_norm.tsum_eq_add_tsum_ite ℓ]
    congr 1
    apply tsum_congr
    intro n
    rcases lt_trichotomy n ℓ with hn | rfl | hn
    · obtain rfl | hpos := n.eq_zero_or_pos
      · simp [tail, hℓ.not_gt]
      · simp [tail, hn.ne, hn.not_gt, LSeries.term_of_ne_zero hpos.ne', hprev n hpos hn]
    · simp [tail]
    · simp [tail, hn, hn.ne']
  let P : ℝ := (ℓ : ℝ) ^ s.re
  have hP : 0 < P := Real.rpow_pos_of_pos hℓR _
  have hbound (n : ℕ) :
      P * ‖tail n‖ ≤ (q ^ (s.re - 2) * (ℓ : ℝ) ^ (2 : ℝ)) * ‖LSeries.term c 2 n‖ := by
    by_cases hn : ℓ < n
    · have hnR : (ℓ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have hn₀ : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := by positivity
      have hratio : (ℓ : ℝ) / n ≤ q := div_le_div_of_nonneg_left hℓR.le (by positivity) hnR
      have hpower := Real.rpow_le_rpow (by positivity) hratio (sub_nonneg.mpr hs₂)
      rw [Real.div_rpow hℓR.le hnpos.le] at hpower
      simp only [tail, hn, ite_true, LSeries.norm_term_eq, hn₀, ite_false, re_ofNat]
      dsimp [P]
      rw [← sub_add_cancel s.re 2, Real.rpow_add hℓR, Real.rpow_add hnpos,
        sub_add_cancel]
      calc
        (ℓ : ℝ) ^ (s.re - 2) * (ℓ : ℝ) ^ (2 : ℝ) *
            (‖c n‖ / ((n : ℝ) ^ (s.re - 2) * (n : ℝ) ^ (2 : ℝ))) =
          ((ℓ : ℝ) ^ (s.re - 2) / (n : ℝ) ^ (s.re - 2)) *
            ((ℓ : ℝ) ^ (2 : ℝ) * (‖c n‖ / (n : ℝ) ^ (2 : ℝ))) := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hpower (by positivity)
    · simp only [tail, hn, ite_false, norm_zero, mul_zero]
      positivity
  have htail : P * ‖∑' n, tail n‖ ≤ q ^ (s.re - 2) * M := by
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) hP.le).trans ?_
    rw [← tsum_mul_left]
    refine ((ht.mul_left P).tsum_le_tsum hbound (hsum.norm.mul_left _)).trans_eq ?_
    rw [tsum_mul_left, mul_assoc]
  have hleadnorm : ‖LSeries.term c s ℓ‖ = ‖c ℓ‖ / P := by
    simp [P, hℓ.ne', Complex.norm_natCast_cpow_of_pos hℓ]
  have htri : ‖c ℓ‖ / P ≤ ‖LSeries c s‖ + ‖∑' n, tail n‖ := by
    rw [← hleadnorm]
    have heq : LSeries.term c s ℓ = LSeries c s - ∑' n, tail n := by
      rw [hsplit, add_sub_cancel_right]
    rw [heq]
    exact norm_sub_le _ _
  have h := mul_le_mul_of_nonneg_left htri hP.le
  rw [mul_add, mul_comm P (_ / P), div_mul_cancel₀ _ hP.ne'] at h
  have hsmall := hE s.re ((le_max_right _ _).trans hs)
  change ‖c ℓ‖ / (2 * P) ≤ _
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma analyticOnNhd_aPointDifference (F : SelbergClassFunction) (k : ℕ) (a : ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ iteratedDeriv k F.toFun z - a) {1}ᶜ := by
  obtain ⟨m, g, hg, -, hF⟩ := F.analyticContinuation
  have ha : AnalyticOnNhd ℂ F.toFun {1}ᶜ := by
    intro z hz
    have hne : z ≠ 1 := hz
    have hEq : F.toFun =ᶠ[𝓝 z] (fun w ↦ g w / (w - 1) ^ m) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      have hw₁ : w ≠ 1 := hw
      rw [hF w hw₁, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw₁))]
    have hpow : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) ^ m) z := by fun_prop
    exact ((hg.analyticAt z).div hpow (pow_ne_zero _ (sub_ne_zero.mpr hne))).congr hEq.symm
  induction k generalizing a with
  | zero =>
    exact ha.sub analyticOnNhd_const
  | succ k ih =>
    have h : AnalyticOnNhd ℂ (iteratedDeriv k F.toFun) {1}ᶜ := by
      simpa using ih 0
    rw [iteratedDeriv_succ]
    exact h.deriv.sub analyticOnNhd_const

private lemma aPointDifference_eq_lseries (F : SelbergClassFunction) (k : ℕ) (a : ℂ) :
    ∃ c : ℕ → ℂ, ∀ s : ℂ, 1 < s.re → LSeriesSummable c s ∧
      iteratedDeriv k F.toFun s - a = LSeries c s := by
  let d := LSeries.logMul^[k] F.coeff
  refine ⟨((-1 : ℂ) ^ k) • d - a • LSeries.delta, fun s hs ↦ ?_⟩
  have habs : LSeries.abscissaOfAbsConv F.coeff ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun z hz ↦
      (F.lseries z (by simpa using hz)).1
  have hlt : LSeries.abscissaOfAbsConv F.coeff < s.re := habs.trans_lt (by exact_mod_cast hs)
  have hd : LSeriesSummable d s := LSeriesSummable_of_abscissaOfAbsConv_lt_re <| by
    simpa [d] using hlt
  have hδ : LSeriesSummable LSeries.delta s := by
    change Summable (fun n ↦ LSeries.term LSeries.delta s n)
    simpa only [LSeries.term_delta] using (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable
  have hEq : EqOn F.toFun (LSeries F.coeff) {z | 1 < z.re} :=
    fun z hz ↦ (F.lseries z hz).2.symm
  refine ⟨(hd.smul _).sub (hδ.smul _), ?_⟩
  rw [hEq.iteratedDeriv_of_isOpen (isOpen_lt continuous_const Complex.continuous_re) k hs,
    LSeries_iteratedDeriv k hlt, LSeries_sub (hd.smul _) (hδ.smul _), LSeries_smul, LSeries_smul,
    LSeries_delta]
  simp [d]

private lemma exists_aPointDifference_anchor (F : SelbergClassFunction) (k : ℕ) (a : ℂ)
    (B : ℝ) :
    (∀ z : ℂ, 0 < z.im → iteratedDeriv k F.toFun z = a) ∨
      ∃ E ε : ℝ, B ≤ E ∧ 2 ≤ E ∧ 0 < ε ∧
        (∀ z : ℂ, z.re = E → ε ≤ ‖iteratedDeriv k F.toFun z - a‖) ∧
        (∀ z : ℂ, E ≤ z.re → iteratedDeriv k F.toFun z - a ≠ 0) := by
  classical
  obtain ⟨c, hc⟩ := aPointDifference_eq_lseries F k a
  by_cases h : ∃ n : ℕ, 0 < n ∧ c n ≠ 0
  · let ℓ := Nat.find h
    have hℓ : 0 < ℓ ∧ c ℓ ≠ 0 := Nat.find_spec h
    obtain ⟨E, hE, hlower⟩ := exists_lseries_lower_bound c hℓ.1 hℓ.2
      (fun n hn hlt ↦ by
        by_contra hn₀
        exact Nat.find_min h hlt ⟨hn, hn₀⟩) (hc 2 (by norm_num)).1
    let e := max E B
    refine Or.inr ⟨e, ‖c ℓ‖ / (2 * (ℓ : ℝ) ^ e), le_max_right _ _, hE.trans (le_max_left _ _),
      ?_, ?_, ?_⟩
    · exact div_pos (norm_pos_iff.mpr hℓ.2)
        (mul_pos two_pos (Real.rpow_pos_of_pos (by exact_mod_cast hℓ.1) _))
    · intro z hz
      have hz₂ : E ≤ z.re := by rw [hz]; exact le_max_left _ _
      rw [(hc z (by linarith)).2, ← hz]
      exact hlower z hz₂
    · intro z hz
      have hzE := (le_max_left E B).trans hz
      rw [(hc z (by linarith)).2]
      exact norm_pos_iff.mp ((div_pos (norm_pos_iff.mpr hℓ.2)
        (mul_pos two_pos (Real.rpow_pos_of_pos (by exact_mod_cast hℓ.1) _))).trans_le
          (hlower z hzE))
  · left
    let U : Set ℂ := {z | 0 < z.im}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hsub : U ⊆ ({1}ᶜ : Set ℂ) := by
      intro z hz
      have hz' : 0 < z.im := hz
      rintro (rfl : z = 1)
      simp at hz'
    have ha := (analyticOnNhd_aPointDifference F k a).mono hsub
    have hz₀ : (2 + I : ℂ) ∈ U := by simp [U]
    have hzero : EqOn (fun z ↦ iteratedDeriv k F.toFun z - a) 0 {z | 1 < z.re} := by
      intro z hz
      change iteratedDeriv k F.toFun z - a = 0
      rw [(hc z hz).2, LSeries_congr (g := 0) (fun hn ↦ by
        by_contra hne
        exact h ⟨_, Nat.pos_of_ne_zero hn, hne⟩)]
      simp
    have hEq := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected hz₀ (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (s := {z : ℂ | 1 < z.re}) (x := 2 + I) (by simp)] with z hz
        exact hzero hz)
    exact fun z hz ↦ sub_eq_zero.mp (hEq hz)

private lemma norm_logDeriv_le_on_smallBall {g : ℂ → ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hg₀ : ∀ z ∈ ball 0 r, g z ≠ 0)
    (hbound : ∀ z ∈ ball 0 r, ‖g z‖ ≤ Real.exp M * ‖g 0‖)
    {s : ℂ} (hs : ‖s‖ ≤ r / 4) : ‖logDeriv g s‖ ≤ 8 * M / r := by
  have hz₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hq : DifferentiableOn ℂ (logDeriv g) (ball 0 r) :=
    (hg.deriv isOpen_ball).div hg hg₀
  obtain ⟨L, hL⟩ := hq.isExactOn_ball.with_val_at 0 0
  have hderiv (z : ℂ) (hz : z ∈ ball 0 r) :
      HasDerivAt (fun w ↦ g w * Complex.exp (-L w)) 0 z := by
    have hd := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    convert hd.mul ((hL.2 z hz).neg.cexp) using 1
    simp only [logDeriv_apply]
    field_simp [hg₀ z hz]
    ring
  have hconst : ∀ z ∈ ball 0 r, g z * Complex.exp (-L z) = g 0 := by
    intro z hz
    have he := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) r).isPreconnected
      (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hderiv w hw).deriv) hz hz₀
    simpa [hL.1] using he
  have hLdiff : DifferentiableOn ℂ L (ball 0 r) :=
    fun z hz ↦ (hL.2 z hz).differentiableAt.differentiableWithinAt
  have hre : MapsTo L (ball 0 r) {z | z.re ≤ M} := by
    intro z hz
    have h := congrArg norm (hconst z hz)
    rw [norm_mul, Complex.norm_exp, neg_re, Real.exp_neg, ← div_eq_mul_inv] at h
    have hh := (div_eq_iff (Real.exp_ne_zero _)).mp h
    have hle := hbound z hz
    rw [hh] at hle
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr (hg₀ 0 hz₀))).mp
      (by simpa [mul_comm] using hle))
  have hsub : closedBall s (r / 4) ⊆ ball (0 : ℂ) r := by
    intro z hz
    have hzd : ‖z - s‖ ≤ r / 4 := by simpa [dist_eq] using hz
    have htri : ‖z‖ ≤ ‖z - s‖ + ‖s‖ := by simpa using norm_add_le (z - s) s
    rw [mem_ball_zero_iff]
    linarith
  have hLbound (z : ℂ) (hz : z ∈ sphere s (r / 4)) : ‖L z‖ ≤ 2 * M := by
    have hz' : z ∈ ball 0 r := hsub (sphere_subset_closedBall hz)
    refine (Complex.borelCaratheodory_zero hM hLdiff hre hr hz' hL.1).trans ?_
    have hzd : ‖z - s‖ = r / 4 := by simpa [dist_eq] using hz
    have htri : ‖z‖ ≤ ‖z - s‖ + ‖s‖ := by simpa using norm_add_le (z - s) s
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hLdc : DiffContOnCl ℂ L (ball s (r / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hLdiff.mono hsub
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hLdc hLbound
  rw [(hL.2 s (hsub (mem_closedBall_self (by positivity)))).deriv] at hb
  exact hb.trans_eq (by ring)

-- Remove the divisor in the inner disk. Its factors on the outer circle are at least r in norm.
private lemma disk_partialFraction {f : ℂ → ℂ} {c : ℂ} {r A : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hf : AnalyticOnNhd ℂ f (closedBall c (2 * r)))
    (hf₀ : f c ≠ 0) (hbound : ∀ z ∈ sphere c (2 * r), ‖f z‖ ≤ A)
    {s : ℂ} (hs : ‖s - c‖ ≤ r / 4) (hfs : f s ≠ 0) :
    let D := MeromorphicOn.divisor f (closedBall c r)
    (∑ᶠ ρ, D ρ : ℤ) ≤ Real.log (A / ‖f c‖) / Real.log 2 ∧
      ‖logDeriv f s - ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)‖ ≤
        8 * (Real.log (A / ‖f c‖) + 1) / r := by
  classical
  let U := closedBall c (2 * r)
  let V := closedBall c r
  let D := MeromorphicOn.divisor f V
  have hVU : V ⊆ U := closedBall_subset_closedBall (by linarith)
  have hfV : AnalyticOnNhd ℂ f V := hf.mono hVU
  have hfOrder : ∀ z ∈ U, meromorphicOrderAt f z ≠ ⊤ := by
    apply (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
      ⟨⟨c, mem_closedBall_self (by positivity)⟩, (convex_closedBall c _).isPreconnected⟩).mp
    refine ⟨c, mem_closedBall_self (by positivity), ?_⟩
    have hc := (hf c (mem_closedBall_self (by positivity))).meromorphicNFAt
    rw [hc.meromorphicOrderAt_eq_zero_iff.mpr hf₀]
    exact WithTop.coe_ne_top
  have hD : ∀ z, 0 ≤ D z := fun z ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfV z
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  let P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ D u
  have hPN : AnalyticOnNhd ℂ P univ := fun z _ ↦ Function.FactorizedRational.analyticAt (hD z)
  have hP : ∀ z, meromorphicOrderAt P z = (D z : WithTop ℤ) :=
    fun _ ↦ Function.FactorizedRational.meromorphicOrderAt_eq _ hfin
  have hq : MeromorphicOn (f / P) U := hf.meromorphicOn.div (hPN.mono (subset_univ _)).meromorphicOn
  let g := toMeromorphicNFOn (f / P) U
  have hg : MeromorphicNFOn g U := meromorphicNFOn_toMeromorphicNFOn _ _
  have hgOrder (z : ℂ) (hz : z ∈ U) :
      meromorphicOrderAt g z = meromorphicOrderAt f z - (D z : WithTop ℤ) := by
    change meromorphicOrderAt (toMeromorphicNFOn (f / P) U) z = _
    rw [meromorphicOrderAt_toMeromorphicNFOn hq hz,
      meromorphicOrderAt_div (hf z hz).meromorphicAt (hPN z trivial).meromorphicAt, hP]
  have hgV (z : ℂ) (hz : z ∈ V) : meromorphicOrderAt g z = 0 := by
    rw [hgOrder z (hVU hz)]
    change _ - (MeromorphicOn.divisor f V z : WithTop ℤ) = _
    rw [hfV.meromorphicOn.divisor_apply hz]
    lift meromorphicOrderAt f z to ℤ using hfOrder z (hVU hz) with m hm
    simp
  have hgN : AnalyticOnNhd ℂ g U := by
    intro z hz
    apply (hg hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    by_cases hzV : z ∈ V
    · rw [hgV z hzV]
    · rw [hgOrder z hz, D.apply_eq_zero_of_notMem hzV, WithTop.coe_zero, sub_zero]
      exact (hf z hz).meromorphicOrderAt_nonneg
  have hg_ne (z : ℂ) (hz : z ∈ V) : g z ≠ 0 :=
    (hg (hVU hz)).meromorphicOrderAt_eq_zero_iff.mp (hgV z hz)
  have heq (z : ℂ) (hz : z ∈ U) (hp : P z ≠ 0) : g z = f z / P z := by
    change toMeromorphicNFOn (f / P) U z = _
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hq hz,
      toMeromorphicNFAt_eq_self.mpr ((hf z hz).div (hPN z trivial) hp).meromorphicNFAt]
    rfl
  have hProd (z : ℂ) : P z = ∏ u ∈ hfin.toFinset, (z - u) ^ (D u).toNat := by
    have hPfun : P = ∏ u ∈ hfin.toFinset, (· - u) ^ (D u) := by
      apply finprod_eq_prod_of_mulSupport_subset
      rw [Function.FactorizedRational.mulSupport]
      exact fun u hu ↦ (Set.Finite.mem_toFinset hfin).mpr hu
    rw [hPfun, Finset.prod_apply]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    change (z - u) ^ D u = _
    exact_mod_cast congrArg ((z - u) ^ ·) (Int.toNat_of_nonneg (hD u)).symm
  let N := ∑ u ∈ hfin.toFinset, (D u).toNat
  have hP₀ : ‖P c‖ ≤ r ^ N := by
    rw [hProd, norm_prod, show r ^ N = ∏ u ∈ hfin.toFinset, r ^ (D u).toNat from
      (Finset.prod_pow_eq_pow_sum _ _ _).symm]
    simp_rw [norm_pow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u hu ↦ by
      have hu' := D.supportWithinDomain ((Set.Finite.mem_toFinset hfin).mp hu)
      have hu'' : ‖c - u‖ ≤ r := by
        simpa [dist_comm c u, ← dist_eq_norm] using (mem_closedBall.mp hu')
      exact pow_le_pow_left₀ (norm_nonneg _) hu'' _
  have hPsphere (z : ℂ) (hz : z ∈ sphere c (2 * r)) : r ^ N ≤ ‖P z‖ := by
    rw [hProd, norm_prod, show r ^ N = ∏ u ∈ hfin.toFinset, r ^ (D u).toNat from
      (Finset.prod_pow_eq_pow_sum _ _ _).symm]
    simp_rw [norm_pow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u hu ↦ ?_
    have hu' := D.supportWithinDomain ((Set.Finite.mem_toFinset hfin).mp hu)
    have hn : ‖z - c‖ = 2 * r := by simpa [dist_eq] using hz
    have hnu : ‖u - c‖ ≤ r := by simpa [dist_eq] using (mem_closedBall.mp hu')
    have htri : ‖z - c‖ ≤ ‖z - u‖ + ‖u - c‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - u) (u - c)
    exact pow_le_pow_left₀ hr.le (by linarith) _
  have hMbound (z : ℂ) (hz : z ∈ U) : ‖f z‖ ≤ A := by
    have hdc : DiffContOnCl ℂ f (ball c (2 * r)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by positivity)]
      exact hf.differentiableOn
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
    · rwa [frontier_ball _ (by positivity)]
    · rwa [closure_ball _ (by positivity)]
  have hAdiv : 1 ≤ A / ‖f c‖ :=
    (one_le_div (norm_pos_iff.mpr hf₀)).mpr (hMbound _ (mem_closedBall_self (by positivity)))
  have hM : 0 < Real.log (A / ‖f c‖) + 1 := by linarith [Real.log_nonneg hAdiv]
  have hgsphere (z : ℂ) (hz : z ∈ sphere c (2 * r)) : ‖g z‖ ≤ A / r ^ N := by
    have hp := hPsphere z hz
    rw [heq z (sphere_subset_closedBall hz)
      (norm_pos_iff.mp ((pow_pos hr _).trans_le hp)), norm_div]
    exact div_le_div₀ (by linarith) (hbound z hz) (pow_pos hr _) hp
  have hgball (z : ℂ) (hz : z ∈ ball c r) :
      ‖g z‖ ≤ Real.exp (Real.log (A / ‖f c‖) + 1) * ‖g c‖ := by
    have hdc : DiffContOnCl ℂ g (ball c (2 * r)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by positivity)]
      exact hgN.differentiableOn
    have hh : ‖g z‖ ≤ A / r ^ N := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
      · rwa [frontier_ball _ (by positivity)]
      · rw [closure_ball _ (by positivity)]
        exact hVU (ball_subset_closedBall hz)
    have hp₀ : P c ≠ 0 := (hPN c trivial).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp (by
      rw [hP]
      change (MeromorphicOn.divisor f V c : WithTop ℤ) = 0
      rw [hfV.meromorphicOn.divisor_apply (mem_closedBall_self hr.le),
        (hfV c (mem_closedBall_self hr.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf₀]
      simp)
    have hge : A / r ^ N ≤ A / ‖f c‖ * ‖g c‖ := by
      rw [heq c (mem_closedBall_self (by positivity)) hp₀, norm_div]
      calc
        A / r ^ N ≤ A / ‖P c‖ := div_le_div_of_nonneg_left (by linarith)
          (norm_pos_iff.mpr hp₀) hP₀
        _ = _ := by field_simp
    refine hh.trans (hge.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    nth_rw 1 [← Real.exp_log (lt_of_lt_of_le zero_lt_one hAdiv)]
    apply Real.exp_le_exp.mpr
    linarith
  have hsV : s ∈ V := mem_closedBall.mpr (by rw [dist_eq]; linarith)
  have hsU : s ∈ ball c (2 * r) := mem_ball.mpr (by rw [dist_eq]; linarith)
  have hDs : D s = 0 := by
    rw [hfV.meromorphicOn.divisor_apply hsV,
      (hfV s hsV).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfs]
    simp
  have hPs := (hPN s trivial).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp (by simp [hP, hDs])
  have hloc : g =ᶠ[𝓝 s] f / P := by
    filter_upwards [isOpen_ball.mem_nhds hsU,
      (hPN s trivial).continuousAt.eventually_ne hPs] with z hz hp
    exact heq z (ball_subset_closedBall hz) hp
  have hlog : logDeriv g s = logDeriv f s - logDeriv P s := by
    rw [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds, ← logDeriv_apply,
      logDeriv_div s hfs hPs (hf s (hVU hsV)).differentiableAt (hPN s trivial).differentiableAt]
  have hlogP : logDeriv P s = ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) := by
    have hPf : P = ∏ u ∈ hfin.toFinset, (· - u) ^ (D u).toNat := by
      ext z
      rw [hProd, Finset.prod_apply]
      simp only [Pi.pow_apply]
    rw [hPf, logDeriv_prod, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      change logDeriv (fun z : ℂ ↦ (z - u) ^ (D u).toNat) s = _
      have hcast : ((D u).toNat : ℂ) = (D u : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (hD u)
      rw [logDeriv_fun_pow (by fun_prop), hcast]
      simp [logDeriv_apply, div_eq_mul_inv]
    · intro u hu
      apply (Set.Finite.mem_toFinset hfin).mpr
      by_contra h
      exact hu (by simp [Function.notMem_support.mp h])
    · intro u hu
      change (s - u) ^ (D u).toNat ≠ 0
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h ↦
        ((Set.Finite.mem_toFinset hfin).mp hu) (h ▸ hDs))
    · intro u _
      change DifferentiableAt ℂ (fun z ↦ (z - u) ^ (D u).toNat) s
      fun_prop
  refine ⟨?_, ?_⟩
  · have h₂r : 0 < 2 * r := by positivity
    have hratio : 2 * r / r = 2 := by field_simp
    have hb := AnalyticOnNhd.sum_divisor_le (r := r) (R := 2 * r)
      (by simpa [abs_of_pos hr] using hr)
      (by simpa [abs_of_pos hr, abs_of_pos h₂r] using (show r < 2 * r by linarith))
      hA (by simpa [abs_of_pos h₂r] using hf) hf₀
      (by simpa [abs_of_pos h₂r] using hbound)
    rw [abs_of_pos hr, hratio] at hb
    exact hb
  · rw [← hlogP, ← hlog]
    have hmap : MapsTo (c + ·) (ball 0 r) (ball c r) := by
      intro z hz
      simpa [mem_ball, dist_eq] using hz
    have hdiff : DifferentiableOn ℂ (fun z ↦ g (c + z)) (ball 0 r) :=
      (hgN.differentiableOn.mono (ball_subset_closedBall.trans hVU)).comp
        (by fun_prop) hmap
    have h := norm_logDeriv_le_on_smallBall hr hM hdiff
      (fun z hz ↦ hg_ne _ (ball_subset_closedBall (hmap hz)))
      (fun z hz ↦ by simpa using hgball _ (hmap hz)) hs
    simpa [logDeriv_apply, deriv_comp_const_add] using h

private lemma disk_partialFraction_window {f : ℂ → ℂ} {c s : ℂ} {r A : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hf : AnalyticOnNhd ℂ f (closedBall c (2 * r)))
    (hf₀ : f c ≠ 0) (hbound : ∀ z ∈ sphere c (2 * r), ‖f z‖ ≤ A)
    (hs : ‖s - c‖ ≤ r / 4) (hfs : f s ≠ 0)
    (hwindow : ∀ z, |z.im - s.im| ≤ 1 → f z = 0 → z ∈ closedBall c r) :
    ‖logDeriv f s - ∑ᶠ z ∈ {z | |z.im - s.im| ≤ 1 ∧ f z = 0},
        (analyticOrderNatAt f z : ℂ) / (s - z)‖ ≤
      8 * (Real.log (A / ‖f c‖) + 1) / r + Real.log (A / ‖f c‖) / Real.log 2 := by
  classical
  let V := closedBall c r
  let D := MeromorphicOn.divisor f V
  let W : Set ℂ := {z | |z.im - s.im| ≤ 1 ∧ f z = 0}
  have hfV : AnalyticOnNhd ℂ f V := hf.mono (closedBall_subset_closedBall (by linarith))
  have hD : ∀ z, 0 ≤ D z := fun z ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfV z
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have horder (z : ℂ) (hz : z ∈ V) : D z = (analyticOrderNatAt f z : ℤ) := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfV hz]
    unfold analyticOrderNatAt
    cases analyticOrderAt f z using ENat.recTopCoe <;> simp
  have hS (z : ℂ) (hz : z ∈ D.support) : f z = 0 := by
    have hzV := D.supportWithinDomain hz
    contrapose! hz
    rw [Function.mem_support, not_not, horder z hzV, analyticOrderNatAt,
      (hfV z hzV).analyticOrderAt_eq_zero.mpr hz]
    rfl
  let term : ℂ → ℂ := fun z ↦ (D z : ℂ) / (s - z)
  have hW : W.indicator (fun z ↦ (analyticOrderNatAt f z : ℂ) / (s - z)) =
      W.indicator term := by
    ext z
    by_cases hz : z ∈ W
    · have hzV := hwindow z hz.1 hz.2
      simp [Set.indicator_of_mem hz, term, horder z hzV]
    · simp [Set.indicator_of_notMem hz]
  have htsupp : Function.support term ⊆ D.support := by
    intro z hz
    by_contra h
    exact hz (by simp [term, Function.notMem_support.mp h])
  have hwsupp : Function.support (W.indicator term) ⊆ D.support :=
    by
    rw [Set.support_indicator]
    exact inter_subset_right.trans htsupp
  have hsumT : ∑ᶠ z, term z = ∑ z ∈ hfin.toFinset, term z :=
    finsum_eq_sum_of_support_subset _ (fun _ hz ↦ Set.Finite.mem_toFinset _ |>.mpr (htsupp hz))
  have hsumW : ∑ᶠ z, (W.indicator term) z = ∑ z ∈ hfin.toFinset, (W.indicator term) z :=
    finsum_eq_sum_of_support_subset _ (fun _ hz ↦ Set.Finite.mem_toFinset _ |>.mpr (hwsupp hz))
  -- Each omitted disk zero is at distance at least one, so its multiplicity bounds its term.
  have hnorm (z : ℂ) (hz : z ∈ hfin.toFinset) :
      ‖term z - (W.indicator term) z‖ ≤ (D z : ℝ) := by
    by_cases hzW : z ∈ W
    · have hDz : (0 : ℝ) ≤ D z := by exact_mod_cast hD z
      simpa [Set.indicator_of_mem hzW] using hDz
    have hz0 := hS z ((Set.Finite.mem_toFinset hfin).mp hz)
    have hdist : 1 ≤ ‖s - z‖ := by
      have h := Complex.abs_im_le_norm (s - z)
      rw [Complex.sub_im, abs_sub_comm] at h
      have hh : ¬ |z.im - s.im| ≤ 1 := fun h' ↦ hzW ⟨h', hz0⟩
      linarith
    rw [Set.indicator_of_notMem hzW, sub_zero]
    have hDz : (0 : ℝ) ≤ D z := by exact_mod_cast hD z
    simp only [term, norm_div, Complex.norm_intCast, abs_of_nonneg hDz]
    exact div_le_self hDz hdist
  have hcount : (∑ z ∈ hfin.toFinset, (D z : ℝ)) = ((∑ᶠ z, D z : ℤ) : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
      (fun _ hz ↦ (Set.Finite.mem_toFinset hfin).mpr hz)]
    push_cast
    rfl
  have hb := disk_partialFraction hr hA hf hf₀ hbound hs hfs
  change ((∑ᶠ z, D z : ℤ) : ℝ) ≤ _ ∧ ‖logDeriv f s - ∑ᶠ z, term z‖ ≤ _ at hb
  rw [finsum_mem_def]
  change ‖logDeriv f s - ∑ᶠ z, (W.indicator
    (fun z ↦ (analyticOrderNatAt f z : ℂ) / (s - z))) z‖ ≤ _
  rw [hW, hsumW]
  calc
    _ ≤ ‖logDeriv f s - ∑ᶠ z, term z‖ +
          ‖(∑ᶠ z, term z) - ∑ z ∈ hfin.toFinset, (W.indicator term) z‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (logDeriv f s - ∑ᶠ z, term z)
        ((∑ᶠ z, term z) - ∑ z ∈ hfin.toFinset, (W.indicator term) z)
    _ ≤ _ := add_le_add hb.2 <| calc
      _ = ‖∑ z ∈ hfin.toFinset, (term z - (W.indicator term) z)‖ := by
        rw [hsumT, Finset.sum_sub_distrib]
      _ ≤ ∑ z ∈ hfin.toFinset, ‖term z - (W.indicator term) z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ hfin.toFinset, (D z : ℝ) := Finset.sum_le_sum hnorm
      _ ≤ _ := hcount.le.trans hb.1

private lemma norm_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h := congrArg norm (Complex.two_sin z)
  rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one] at h
  rw [← mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num), h]
  calc
    _ ≤ ‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖ := norm_sub_le _ _
    _ = Real.exp z.im + Real.exp (-z.im) := by simp [Complex.norm_exp, Complex.mul_re]
    _ ≤ _ := by
      have h₁ := Real.exp_le_exp.mpr (le_abs_self z.im)
      have h₂ := Real.exp_le_exp.mpr (neg_le_abs z.im)
      linarith

private lemma gamma_ratio_le_on_line {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : y ≤ 1 / 2) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ z w : ℂ, z.re = x → w.re = y → z.im = w.im →
      1 ≤ |w.im| → ‖Complex.Gamma z‖ / ‖Complex.Gamma w‖ ≤ C * |w.im| ^ d := by
  obtain ⟨C₁, d₁, hC₁, hd₁, h₁⟩ := Complex.exists_norm_Gamma_le_mul_rpow_mul_exp x x hx
  obtain ⟨C₂, d₂, hC₂, hd₂, h₂⟩ := Complex.exists_norm_Gamma_le_mul_rpow_mul_exp
    (1 - y) (1 - y) (by linarith)
  refine ⟨C₁ * C₂ / Real.pi, d₁ + d₂, by positivity, by positivity, ?_⟩
  intro z w hz hw him hwi
  have hw₀ : w.im ≠ 0 := by intro h; norm_num [h] at hwi
  have hΓ : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero fun n h ↦
    hw₀ (by simpa using congrArg Complex.im h)
  have hreflect := congrArg norm (Complex.Gamma_mul_Gamma_one_sub w)
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hreflect
  have hΓ' : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr hΓ
  have hsin₀ : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ≠ 0 := by
    intro h
    rw [h, div_zero] at hreflect
    have hΓ₂ : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦
      hw₀ (by simpa using congrArg Complex.im hn)
    exact (mul_ne_zero hΓ'.ne' (norm_pos_iff.mpr hΓ₂).ne') hreflect
  have hratio :
      ‖Complex.Gamma z‖ / ‖Complex.Gamma w‖ =
        ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - w)‖ *
          ‖Complex.sin ((Real.pi : ℂ) * w)‖ / Real.pi := by
    rw [div_eq_div_iff hΓ'.ne' Real.pi_ne_zero]
    have hh := (eq_div_iff hsin₀).1 hreflect
    linear_combination -‖Complex.Gamma z‖ * hh
  rw [hratio]
  have hΓz := h₁ z hz.ge hz.le (by rwa [him])
  rw [him] at hΓz
  have hΓw := h₂ (1 - w) (by simp [hw]) (by simp [hw]) (by simpa using hwi)
  simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hΓw
  have hsin := norm_sin_le_exp_abs_im ((Real.pi : ℂ) * w)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    abs_mul, abs_of_pos Real.pi_pos] at hsin
  calc
    _ ≤ (C₁ * |w.im| ^ d₁ * Real.exp (-(Real.pi / 2) * |w.im|)) *
        (C₂ * |w.im| ^ d₂ * Real.exp (-(Real.pi / 2) * |w.im|)) *
          Real.exp (Real.pi * |w.im|) / Real.pi := by gcongr
    _ = _ := by
      rw [Real.rpow_add (by positivity)]
      have h : Real.exp (-(Real.pi / 2) * |w.im|) * Real.exp (-(Real.pi / 2) * |w.im|) *
          Real.exp (Real.pi * |w.im|) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
        simp
      calc
        _ = (C₁ * C₂ / Real.pi * (|w.im| ^ d₁ * |w.im| ^ d₂)) *
            (Real.exp (-(Real.pi / 2) * |w.im|) * Real.exp (-(Real.pi / 2) * |w.im|) *
              Real.exp (Real.pi * |w.im|)) := by ring
        _ = _ := by rw [h, mul_one]

private lemma norm_selberg_le_on_right (F : SelbergClassFunction) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 2 ≤ z.re → ‖F.toFun z‖ ≤ M := by
  let M := ∑' n, ‖LSeries.term F.coeff 2 n‖
  refine ⟨M, tsum_nonneg (fun _ ↦ norm_nonneg _), ?_⟩
  intro z hz
  obtain ⟨hs, he⟩ := F.lseries z (by linarith)
  rw [← he]
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun n ↦ LSeries.norm_term_le_of_re_le_re F.coeff (by simpa using hz) n)
      (F.lseries 2 (by norm_num)).1.norm)

private lemma norm_selberg_le_on_left_line (F : SelbergClassFunction) (B : ℝ) :
    ∃ x M d T : ℝ, x ≤ B ∧ x ≤ -1 ∧ 0 ≤ M ∧ 0 ≤ d ∧
      ∀ z : ℂ, z.re = x → T ≤ |z.im| → ‖F.toFun z‖ ≤ M * (1 + |z.im|) ^ d := by
  classical
  let cut (j : Fin F.r) : ℝ := min (1 - (1 / 2 - (F.mu j).re) / F.lam j)
    ((1 / 2 - (F.mu j).re) / F.lam j)
  obtain ⟨X, hX⟩ := (finite_range (fun j ↦ -cut j)).bddAbove
  let x := min (min B (-1)) (-X)
  have hxB : x ≤ B := (min_le_left _ _).trans (min_le_left _ _)
  have hx₁ : x ≤ -1 := (min_le_left _ _).trans (min_le_right _ _)
  have hcut (j : Fin F.r) : x ≤ cut j := by
    have hj := hX (mem_range_self j)
    exact (min_le_right _ _).trans (by linarith)
  let y (j : Fin F.r) : ℝ := F.lam j * x + (F.mu j).re
  let u (j : Fin F.r) : ℝ := F.lam j * (1 - x) + (F.mu j).re
  have hy (j : Fin F.r) : y j ≤ 1 / 2 := by
    have h := (hcut j).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (F.lam_pos j)).mp h
    dsimp [y]
    linarith
  have hu (j : Fin F.r) : 1 / 2 ≤ u j := by
    have h := (hcut j).trans (min_le_left _ _)
    have hh : (1 / 2 - (F.mu j).re) / F.lam j ≤ 1 - x := by linarith
    have hh' := (div_le_iff₀ (F.lam_pos j)).mp hh
    dsimp [u]
    linarith
  choose C d hC hd hg using fun j ↦ gamma_ratio_le_on_line (hu j) (hy j)
  obtain ⟨T₁, hT₁⟩ := (finite_range fun j : Fin F.r ↦
    (1 + |(F.mu j).im|) / F.lam j).bddAbove
  let T := max 1 T₁
  let K (j : Fin F.r) : ℝ := C j * (F.lam j + |(F.mu j).im|) ^ d j
  have hK (j : Fin F.r) : 0 ≤ K j :=
    mul_nonneg (hC j) (Real.rpow_nonneg (by linarith [F.lam_pos j, abs_nonneg (F.mu j).im]) _)
  obtain ⟨M, hM, hMbd⟩ := norm_selberg_le_on_right F
  refine ⟨x, F.Q ^ (1 - 2 * x) * M * (∏ j, K j), (∑ j, d j), T, hxB, hx₁,
    mul_nonneg (mul_nonneg (Real.rpow_nonneg F.Q_pos.le _) hM) (Finset.prod_nonneg fun j _ ↦ hK j),
    Finset.sum_nonneg fun j _ ↦ hd j, ?_⟩
  intro z hz hzi
  have hzi₁ : 1 ≤ |z.im| := (le_max_left _ _).trans hzi
  let w := 1 - (starRingEnd ℂ) z
  have hwre : w.re = 1 - x := by simp [w, hz]
  have hwim : w.im = z.im := by simp [w]
  let p (j : Fin F.r) := (F.lam j : ℂ) * z + F.mu j
  let q (j : Fin F.r) := (F.lam j : ℂ) * w + F.mu j
  have hpi (j : Fin F.r) : (p j).im = F.lam j * z.im + (F.mu j).im := by
    simp [p, Complex.mul_im]
  have hqi (j : Fin F.r) : (q j).im = (p j).im := by
    simp [q, Complex.mul_im, hwim, hpi]
  have habs (j : Fin F.r) : 1 ≤ |(p j).im| := by
    have h := (hT₁ (mem_range_self j)).trans ((le_max_right _ _).trans hzi)
    have hh := (div_le_iff₀ (F.lam_pos j)).mp h
    have ht := abs_sub (F.lam j * z.im + (F.mu j).im) (F.mu j).im
    rw [add_sub_cancel_right, abs_mul, abs_of_pos (F.lam_pos j)] at ht
    rw [hpi]
    linarith
  have habs_up (j : Fin F.r) : |(p j).im| ≤ (F.lam j + |(F.mu j).im|) * (1 + |z.im|) := by
    rw [hpi]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (F.lam_pos j)]
    nlinarith [F.lam_pos j, abs_nonneg (F.mu j).im, abs_nonneg z.im]
  have hpole (j : Fin F.r) (n : ℕ) : p j ≠ -(n : ℂ) ∧ q j ≠ -(n : ℂ) := by
    have hj : (p j).im ≠ 0 := by
      intro h
      have hh := habs j
      norm_num [h] at hh
    exact ⟨fun h ↦ hj (by simpa using congrArg Complex.im h), fun h ↦
      hj (by simpa [hqi] using congrArg Complex.im h)⟩
  have hprod : 0 < ∏ j, ‖Complex.Gamma (p j)‖ :=
    Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (Complex.Gamma_ne_zero fun n ↦ (hpole j n).1)
  have hn₀ : z ≠ 0 := by intro h; norm_num [h] at hzi₁
  have hn₁ : z ≠ 1 := by intro h; norm_num [h] at hzi₁
  have heq := congrArg norm (F.functionalEquation z hn₀ hn₁ hpole)
  change ‖F.toFun z * (F.Q : ℂ) ^ z * ∏ j, Complex.Gamma (p j)‖ =
    ‖F.omega * (starRingEnd ℂ) (F.toFun w * (F.Q : ℂ) ^ w * ∏ j, Complex.Gamma (q j))‖ at heq
  simp only [norm_mul, Complex.norm_conj, F.norm_omega, one_mul, norm_prod,
    Complex.norm_cpow_eq_rpow_re_of_pos F.Q_pos, hz, hwre] at heq
  have hnorm : ‖F.toFun z‖ = F.Q ^ (1 - 2 * x) * ‖F.toFun w‖ *
      ∏ j, (‖Complex.Gamma (q j)‖ / ‖Complex.Gamma (p j)‖) := by
    rw [Finset.prod_div_distrib, show 1 - 2 * x = (1 - x) - x by ring, Real.rpow_sub F.Q_pos]
    have hQx := Real.rpow_pos_of_pos F.Q_pos x
    field_simp [hQx.ne', hprod.ne']
    linear_combination heq
  rw [hnorm]
  have hquot (j : Fin F.r) : ‖Complex.Gamma (q j)‖ / ‖Complex.Gamma (p j)‖ ≤
      K j * (1 + |z.im|) ^ d j := by
    have h := hg j (q j) (p j) (by simp [q, u, Complex.mul_re, hwre])
      (by simp [p, y, Complex.mul_re, hz]) (hqi j) (habs j)
    refine h.trans ?_
    dsimp [K]
    rw [mul_assoc, ← Real.mul_rpow (by linarith [F.lam_pos j, abs_nonneg (F.mu j).im])
      (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (habs_up j) (hd j)) (hC j)
  have hwM : ‖F.toFun w‖ ≤ M := hMbd w (by linarith)
  calc
    _ ≤ F.Q ^ (1 - 2 * x) * M * ∏ j, (K j * (1 + |z.im|) ^ d j) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hwM (Real.rpow_nonneg F.Q_pos.le _))
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ hquot j))
        (Finset.prod_nonneg fun _ _ ↦ by positivity) (mul_nonneg (Real.rpow_nonneg F.Q_pos.le _) hM)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos (by positivity)]
      ring

-- Apply the strip estimate to the entire function obtained by clearing the pole at one.
private lemma norm_selberg_le_on_strip (F : SelbergClassFunction) (u v : ℝ) :
    ∃ M d : ℝ, 0 ≤ M ∧ 0 ≤ d ∧ ∀ z : ℂ, u ≤ z.re → z.re ≤ v → 1 ≤ |z.im| →
      ‖F.toFun z‖ ≤ M * (1 + |z.im|) ^ d := by
  obtain ⟨m, g, hg, ⟨ρ, A, hA⟩, heq⟩ := F.analyticContinuation
  obtain ⟨a, M₁, d₁, T, ha, ha₁, hM₁, hd₁, hleft⟩ := norm_selberg_le_on_left_line F u
  obtain ⟨M₂, hM₂, hright⟩ := norm_selberg_le_on_right F
  let b := max 2 v
  have hba : a < b := lt_of_le_of_lt ha₁ (lt_of_lt_of_le (by norm_num) (le_max_left 2 v))
  let d : ℝ := d₁ + m
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hshift (z : ℂ) (t : ℝ) (h : z.re = t) :
      ‖z - 1‖ ≤ (1 + |t - 1|) * (1 + |z.im|) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, h]
    nlinarith [abs_nonneg (t - 1), abs_nonneg z.im]
  have hleft' (z : ℂ) (hz : z.re = a) (hzi : T ≤ |z.im|) :
      ‖g z‖ ≤ ((1 + |a - 1|) ^ m * M₁) * (1 + |z.im|) ^ d := by
    have hz₁ : z ≠ 1 := by intro h; simp [h] at hz; linarith
    rw [heq z hz₁, norm_mul, norm_pow]
    calc
      _ ≤ ((1 + |a - 1|) * (1 + |z.im|)) ^ m * (M₁ * (1 + |z.im|) ^ d₁) := by
        gcongr
        · exact hshift z a hz
        · exact hleft z hz hzi
      _ = _ := by
        rw [mul_pow, Real.rpow_add (by positivity), Real.rpow_natCast]
        ring
  have hright' (z : ℂ) (hz : z.re = b) :
      ‖g z‖ ≤ ((1 + |b - 1|) ^ m * M₂) * (1 + |z.im|) ^ d := by
    have hzb : 2 ≤ z.re := by rw [hz]; exact le_max_left _ _
    have hz₁ : z ≠ 1 := by intro h; simp [h] at hzb
    rw [heq z hz₁, norm_mul, norm_pow]
    calc
      _ ≤ ((1 + |b - 1|) * (1 + |z.im|)) ^ m * M₂ := by
        gcongr
        · exact hshift z b hz
        · exact hright z hzb
      _ = ((1 + |b - 1|) ^ m * M₂) * (1 + |z.im|) ^ m := by rw [mul_pow]; ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast (1 + |z.im|)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im])
          (by dsimp [d]; linarith)
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall (0 : ℂ) (|a| + T)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let B : ℝ := max (max 0 M₃) (max ((1 + |a - 1|) ^ m * M₁) ((1 + |b - 1|) ^ m * M₂))
  have hB : 0 ≤ B := (le_max_left 0 M₃).trans (le_max_left _ _)
  have hleft'' (z : ℂ) (hz : z.re = a) : ‖g z‖ ≤ B * (1 + |z.im|) ^ d := by
    by_cases ht : T ≤ |z.im|
    · exact (hleft' z hz ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · have h := Complex.norm_le_abs_re_add_abs_im z
      rw [hz] at h
      have hz₀ : z ∈ closedBall (0 : ℂ) (|a| + T) := mem_closedBall_zero_iff.mpr (by linarith)
      exact (hM₃ z hz₀).trans (((le_max_right 0 M₃).trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hB (Real.one_le_rpow (by linarith [abs_nonneg z.im]) hd)))
  have hright'' (z : ℂ) (hz : z.re = b) : ‖g z‖ ≤ B * (1 + |z.im|) ^ d :=
    (hright' z hz).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity))
  have hgrowth : ∃ c : ℝ, c < Real.pi / (b - a) ∧ ∃ D : ℝ, ∀ z : ℂ, a < z.re → z.re < b →
      ‖g z‖ ≤ Real.exp (D * Real.exp (c * |z.im|)) := by
    let c := Real.pi / (2 * (b - a))
    have hc : 0 < c := div_pos Real.pi_pos (by linarith)
    have hcp : c < Real.pi / (b - a) := by
      dsimp [c]
      exact div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
    let K : ℝ := |a| + |b| + 1
    let p : ℝ := max 0 ρ
    have hlim := (isLittleO_rpow_exp_pos_mul_atTop p hc).def (by norm_num : (0 : ℝ) < 1)
    obtain ⟨U, hU⟩ := eventually_atTop.mp hlim
    let S : ℝ := max 1 U
    obtain ⟨H, hH⟩ := (isCompact_closedBall (0 : ℂ) (K + S)).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    let D : ℝ := max (max H 0) (max A 0 + (2 * K) ^ p)
    have hD : 0 ≤ D := le_max_right H 0 |>.trans (le_max_left _ _)
    refine ⟨c, hcp, D, fun z hza hzb ↦ ?_⟩
    have hzr : |z.re| ≤ |a| + |b| := by
      rw [abs_le]
      constructor <;> linarith [neg_le_abs a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    have hzn : ‖z‖ ≤ K + |z.im| := by linarith [Complex.norm_le_abs_re_add_abs_im z]
    have hce : 1 ≤ Real.exp (c * |z.im|) := Real.one_le_exp (by positivity)
    by_cases hzS : S ≤ |z.im|
    · have hz₁ : 1 ≤ |z.im| := (le_max_left _ _).trans hzS
      have hn₁ : 1 ≤ ‖z‖ := hz₁.trans (Complex.abs_im_le_norm z)
      have hn₂ : ‖z‖ ≤ (2 * K) * |z.im| := by
        have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg a, abs_nonneg b]
        nlinarith [mul_le_mul_of_nonneg_left hz₁ (by linarith : 0 ≤ K),
          le_mul_of_one_le_left (abs_nonneg z.im) hK]
      have hp : ‖z‖ ^ ρ ≤ (2 * K) ^ p * |z.im| ^ p := by
        rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
        exact (Real.rpow_le_rpow_of_exponent_le hn₁ (le_max_right _ _)).trans
          (Real.rpow_le_rpow (by positivity) hn₂ (le_max_left _ _))
      have hu := hU |z.im| ((le_max_right _ _).trans hzS)
      have hu' : |z.im| ^ p ≤ Real.exp (c * |z.im|) := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_pos (Real.exp_pos _), one_mul] using hu
      have hAexp : A ≤ Real.exp (max A 0) := by
        linarith [Real.add_one_le_exp (max A 0), le_max_left A 0]
      calc
        ‖g z‖ ≤ A * Real.exp (‖z‖ ^ ρ) := hA z
        _ ≤ Real.exp (max A 0 + ‖z‖ ^ ρ) := by
          rw [Real.exp_add]
          gcongr
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          calc
            _ ≤ max A 0 * Real.exp (c * |z.im|) + (2 * K) ^ p * Real.exp (c * |z.im|) :=
              add_le_add (le_mul_of_one_le_right (le_max_right _ _) hce)
                (hp.trans (mul_le_mul_of_nonneg_left hu' (by positivity)))
            _ ≤ _ := by rw [← add_mul]; gcongr; exact le_max_right _ _
    · have hzcl : z ∈ closedBall (0 : ℂ) (K + S) :=
        mem_closedBall_zero_iff.mpr (by linarith)
      have hHD : H ≤ D := (le_max_left _ _).trans (le_max_left _ _)
      exact (hH z hzcl).trans (hHD.trans ((le_mul_of_one_le_right hD hce).trans
        (by linarith [Real.add_one_le_exp (D * Real.exp (c * |z.im|))])))
  obtain ⟨C, hC, hPL⟩ :=
    PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip a b d hba hd
  have hgdc : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo a b) := hg.differentiableOn.diffContOnCl
  refine ⟨C * B, d, mul_nonneg hC.le hB, hd, fun z hzu hzv hzi ↦ ?_⟩
  have hz₁ : z ≠ 1 := by intro h; norm_num [h] at hzi
  have hnorm : 1 ≤ ‖z - 1‖ := hzi.trans (by simpa using Complex.abs_im_le_norm (z - 1))
  have hzg : ‖F.toFun z‖ ≤ ‖g z‖ := by
    rw [heq z hz₁, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hnorm)
  exact hzg.trans (hPL g B hB hgdc hgrowth hleft'' hright'' z (ha.trans hzu)
    (hzv.trans (le_max_right _ _)))

private lemma norm_aPointDifference_le_on_strip (F : SelbergClassFunction)
    (k : ℕ) (a : ℂ) (u v : ℝ) :
    ∃ M d T : ℝ, 1 ≤ M ∧ 0 ≤ d ∧ ∀ z : ℂ, u ≤ z.re → z.re ≤ v → T ≤ z.im →
      ‖iteratedDeriv k F.toFun z - a‖ ≤ M * (1 + z.im) ^ d := by
  obtain ⟨B, d, hB, hd, hbd⟩ := norm_selberg_le_on_strip F (u - 1) (v + 1)
  let C := (k.factorial : ℝ) * (B * (2 : ℝ) ^ d)
  have hC : 0 ≤ C := by positivity
  refine ⟨max 1 (C + ‖a‖), d, 2, le_max_left _ _, hd, fun z hz₁ hz₂ hzi ↦ ?_⟩
  have hp (w : ℂ) (hw : w ∈ closedBall z 1) :
      u - 1 ≤ w.re ∧ w.re ≤ v + 1 ∧ 1 ≤ w.im ∧ 1 + w.im ≤ 2 * (1 + z.im) := by
    have hn : ‖w - z‖ ≤ 1 := by simpa [dist_eq] using hw
    have hR := (Complex.abs_re_le_norm _).trans hn
    have hI := (Complex.abs_im_le_norm _).trans hn
    rw [Complex.sub_re, abs_le] at hR
    rw [Complex.sub_im, abs_le] at hI
    exact ⟨by linarith [hR.1], by linarith [hR.2], by linarith [hI.1], by linarith [hI.2]⟩
  have han : AnalyticOnNhd ℂ F.toFun (closedBall z 1) := by
    have hb : closedBall z 1 ⊆ ({1}ᶜ : Set ℂ) := by
      intro w hw
      have hw₁ := (hp w hw).2.2.1
      rintro (rfl : w = 1)
      norm_num at hw₁
    simpa using (analyticOnNhd_aPointDifference F 0 0).mono hb
  have hdc : DiffContOnCl ℂ F.toFun (ball z 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    exact han.differentiableOn
  have hs (w : ℂ) (hw : w ∈ sphere z 1) : ‖F.toFun w‖ ≤ B * (2 : ℝ) ^ d * (1 + z.im) ^ d := by
    obtain ⟨hr₁, hr₂, hi, h⟩ := hp w (sphere_subset_closedBall hw)
    have hpos : 0 ≤ w.im := by linarith
    calc
      _ ≤ B * (1 + w.im) ^ d := by
        simpa [abs_of_nonneg hpos] using hbd w hr₁ hr₂ (hi.trans (le_abs_self _))
      _ ≤ B * (2 * (1 + z.im)) ^ d := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hcauchy : ‖iteratedDeriv k F.toFun z‖ ≤ C * (1 + z.im) ^ d := by
    simpa [C, mul_assoc] using
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hdc hs
  calc
    _ ≤ ‖iteratedDeriv k F.toFun z‖ + ‖a‖ := norm_sub_le _ _
    _ ≤ (C + ‖a‖) * (1 + z.im) ^ d := by
      rw [add_mul]
      exact add_le_add hcauchy (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow (by linarith) hd))
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

-- Split the digamma series at the integer part of the norm and compare with a harmonic sum.
private lemma norm_digamma_sub_log_norm_le {z : ℂ} (hz : 1 < z.re) :
    ‖Complex.digamma z - (Real.log ‖z‖ : ℂ)‖ ≤ 5 + |Real.eulerMascheroniConstant| := by
  let N := ⌊‖z‖⌋₊
  have hN : 1 ≤ (N : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr (le_of_lt (hz.trans_le (Complex.re_le_norm z)))
  have hNle : (N : ℝ) ≤ ‖z‖ := Nat.floor_le (norm_nonneg _)
  have hnN : ‖z‖ + 1 ≤ 3 * N := by
    have := Nat.lt_floor_add_one ‖z‖
    linarith
  have hI (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + z‖ := by
    have h := Complex.re_le_norm ((n : ℂ) + z)
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  have hG (n : ℕ) : ‖z‖ ≤ ‖(n : ℂ) + z‖ := by
    have h : ‖z‖ ^ 2 ≤ ‖(n : ℂ) + z‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.natCast_re, Complex.natCast_im, zero_add]
      nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (show 0 ≤ z.re by linarith)]
    nlinarith [norm_nonneg z, norm_nonneg ((n : ℂ) + z)]
  have hzn : 0 < ‖z‖ := by linarith
  have hhead : ‖∑ j ∈ Finset.range N, 1 / ((j : ℂ) + z)‖ ≤ 1 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ‖1 / ((j : ℂ) + z)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, 1 / ‖z‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_div, norm_one]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (hG j)
      _ = (N : ℝ) / ‖z‖ := by simp [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).2 hNle
  have htail (m : ℕ) : ‖∑ j ∈ Finset.range m, Complex.digammaSeriesTerm (N + j) z‖ ≤ 3 := by
    have hpoint (j : ℕ) : ‖Complex.digammaSeriesTerm (N + j) z‖ ≤
        (‖z‖ + 1) * ((1 / ((N : ℝ) + j)) - (1 / ((N : ℝ) + (j + 1 : ℕ)))) := by
      let n := N + j
      have hn : (0 : ℝ) < n := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hne : (n : ℂ) + z ≠ 0 := norm_pos_iff.mp (by linarith [hI n])
      have hs : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      have he : Complex.digammaSeriesTerm n z =
          (z - 1) / (((n : ℂ) + 1) * ((n : ℂ) + z)) := by
        rw [Complex.digammaSeriesTerm]
        field_simp
        ring
      change ‖Complex.digammaSeriesTerm n z‖ ≤ _
      rw [he, norm_div, norm_mul]
      have hnc : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
      rw [hnc]
      calc
        _ ≤ (‖z‖ + 1) / (((n : ℝ) + 1) * n) := by
          refine div_le_div₀ (by positivity) (by simpa using norm_sub_le z 1)
            (by positivity) ?_
          exact mul_le_mul_of_nonneg_left ((by linarith : (n : ℝ) ≤ n + 1).trans (hI n))
            (by positivity)
        _ = _ := by
          have heq : ((N : ℝ) + (j + 1 : ℕ)) = (n : ℝ) + 1 := by simp [n, add_assoc]
          rw [heq]
          change _ = (‖z‖ + 1) * (1 / (N + (j : ℝ)) - 1 / ((n : ℝ) + 1))
          have heq₂ : (N : ℝ) + j = n := by simp [n]
          rw [heq₂]
          field_simp
          ring
    calc
      _ ≤ ∑ j ∈ Finset.range m, ‖Complex.digammaSeriesTerm (N + j) z‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ ↦ hpoint j)
      _ = (‖z‖ + 1) * (1 / (N : ℝ) - 1 / ((N : ℝ) + m)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((N : ℝ) + n))]
        simp
      _ ≤ (‖z‖ + 1) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ 3 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; exact hnN
  have hharm : (harmonic N : ℂ) = ∑ j ∈ Finset.range N, 1 / ((j : ℂ) + 1) := by
    simp [harmonic, one_div]
  have hsum (m : ℕ) : N ≤ m →
      ‖(∑ j ∈ Finset.range m, Complex.digammaSeriesTerm j z) - (harmonic N : ℂ)‖ ≤ 4 := by
    intro hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Finset.sum_range_add, hharm]
    rw [show (∑ j ∈ Finset.range N, Complex.digammaSeriesTerm j z) =
        (∑ j ∈ Finset.range N, 1 / ((j : ℂ) + 1)) -
          (∑ j ∈ Finset.range N, 1 / ((j : ℂ) + z)) by
      simp only [Complex.digammaSeriesTerm, Finset.sum_sub_distrib]]
    have he : (∑ j ∈ Finset.range N, 1 / ((j : ℂ) + 1)) -
        (∑ j ∈ Finset.range N, 1 / ((j : ℂ) + z)) +
        (∑ j ∈ Finset.range k, Complex.digammaSeriesTerm (N + j) z) -
        (∑ j ∈ Finset.range N, 1 / ((j : ℂ) + 1)) =
        -(∑ j ∈ Finset.range N, 1 / ((j : ℂ) + z)) +
          ∑ j ∈ Finset.range k, Complex.digammaSeriesTerm (N + j) z := by
      simp only [Complex.digammaSeriesTerm]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith [hhead, htail k]
  have hψ := le_of_tendsto (((Complex.hasSum_digamma_series z hz).tendsto_sum_nat.sub
    tendsto_const_nhds).norm) (eventually_atTop.mpr ⟨N, hsum⟩)
  have ha : ‖((harmonic N : ℝ) : ℂ) - (Real.log ‖z‖ : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := log_le_harmonic_floor ‖z‖ (norm_nonneg _)
    have h₂ := harmonic_floor_le_one_add_log ‖z‖ (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  calc
    _ = ‖(Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ)) +
        ((((harmonic N : ℝ) : ℂ) - (Real.log ‖z‖ : ℂ)) -
          (Real.eulerMascheroniConstant : ℂ))‖ := by
      push_cast
      abel_nf
    _ ≤ _ := (norm_add_le _ _).trans (by
      have ht := norm_sub_le (((harmonic N : ℝ) : ℂ) - (Real.log ‖z‖ : ℂ))
        (Real.eulerMascheroniConstant : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at ht
      linarith)

private lemma norm_cot_le_three {z : ℂ} (hz : 1 ≤ z.im) : ‖Complex.cot z‖ ≤ 3 := by
  rw [Complex.cot_eq_exp_ratio, norm_div, norm_mul, Complex.norm_I, one_mul]
  let q := Complex.exp (2 * I * z)
  have hq : ‖q‖ ≤ 1 / 2 := by
    dsimp [q]
    rw [Complex.norm_exp]
    have h : (2 * I * z).re = -2 * z.im := by simp [Complex.mul_re, Complex.mul_im]
    rw [h]
    refine (Real.exp_le_exp.mpr (by linarith : -2 * z.im ≤ -1)).trans ?_
    rw [Real.exp_neg]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1)
    simpa [one_div] using h
  have hb : 1 / 2 ≤ ‖1 - q‖ := by
    have hh := norm_sub_le (1 : ℂ) q
    have hc : ‖(1 : ℂ)‖ ≤ ‖1 - q‖ + ‖q‖ := by
      simpa using norm_add_le ((1 : ℂ) - q) q
    rw [norm_one] at hc
    linarith
  rw [div_le_iff₀ (by linarith)]
  calc
    ‖q + 1‖ ≤ ‖q‖ + 1 := by simpa using norm_add_le q 1
    _ ≤ 3 * ‖1 - q‖ := by linarith

private noncomputable def completed (F : SelbergClassFunction) (z : ℂ) : ℂ :=
  F.toFun z * (F.Q : ℂ) ^ z * ∏ j, Complex.Gamma ((F.lam j : ℂ) * z + F.mu j)

private lemma logDeriv_completed (F : SelbergClassFunction) {z : ℂ}
    (hz : z ≠ 1) (hn : F.toFun z ≠ 0)
    (hp : ∀ j (n : ℕ), (F.lam j : ℂ) * z + F.mu j ≠ -(n : ℂ)) :
    logDeriv (completed F) z = logDeriv F.toFun z + (Real.log F.Q : ℂ) +
      ∑ j, (F.lam j : ℂ) * Complex.digamma ((F.lam j : ℂ) * z + F.mu j) := by
  let p (j : Fin F.r) : ℂ → ℂ := fun w ↦ (F.lam j : ℂ) * w + F.mu j
  let Q : ℂ → ℂ := fun w ↦ (F.Q : ℂ) ^ w
  have hpd (j : Fin F.r) : HasDerivAt (p j) (F.lam j : ℂ) z := by
    simpa [p] using ((hasDerivAt_id z).const_mul (F.lam j : ℂ)).add_const (F.mu j)
  have hΓ (j : Fin F.r) : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (p j w)) z :=
    (Complex.analyticAt_Gamma _ (hp j)).differentiableAt.comp z (hpd j).differentiableAt
  have hΓ₀ (j : Fin F.r) : Complex.Gamma (p j z) ≠ 0 := Complex.Gamma_ne_zero (hp j)
  have hF : DifferentiableAt ℂ F.toFun z := by
    have hz' : z ∈ ({1}ᶜ : Set ℂ) := hz
    simpa using ((analyticOnNhd_aPointDifference F 0 0) z hz').differentiableAt
  have hQ (w : ℂ) : Q w = Complex.exp ((Real.log F.Q : ℂ) * w) := by
    change (F.Q : ℂ) ^ w = _
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr F.Q_pos.ne'),
      ← Complex.ofReal_log F.Q_pos.le, mul_comm]
  have hQ₀ : Q z ≠ 0 := by rw [hQ]; exact Complex.exp_ne_zero _
  have hQd : HasDerivAt Q ((Real.log F.Q : ℂ) * Q z) z := by
    have heq : Q = fun w ↦ Complex.exp ((Real.log F.Q : ℂ) * w) := funext hQ
    rw [heq]
    simpa only [id_eq, mul_one, mul_comm (Complex.exp _) _] using
      ((hasDerivAt_id z).const_mul (Real.log F.Q : ℂ)).cexp
  have hlogQ : logDeriv Q z = (Real.log F.Q : ℂ) := by
    rw [logDeriv_apply, hQd.deriv, mul_div_cancel_right₀ _ hQ₀]
  have hGprod : DifferentiableAt ℂ (∏ j, fun w ↦ Complex.Gamma (p j w)) z := by
    exact .finsetProd fun j _ ↦ hΓ j
  have heq : completed F = (F.toFun * Q) * ∏ j, (fun w ↦ Complex.Gamma (p j w)) := by
    ext w
    simp [completed, Q, p, Finset.prod_apply]
  rw [heq]
  rw [logDeriv_mul (f := F.toFun * Q) (g := ∏ j, (fun w ↦ Complex.Gamma (p j w))) z
    (mul_ne_zero hn hQ₀)
    (by rw [Finset.prod_apply]; exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hΓ₀ j))
    (hF.mul hQd.differentiableAt) hGprod,
    logDeriv_mul z hn hQ₀ hF hQd.differentiableAt, hlogQ,
    logDeriv_prod (fun j _ ↦ hΓ₀ j) (fun j _ ↦ hΓ j)]
  simp_rw [fun j ↦ (hpd j).logDeriv_Gamma (hp j)]
  rfl

private lemma right_nonzero_and_logDeriv_le (F : SelbergClassFunction) :
    ∃ E C : ℝ, 2 ≤ E ∧ 0 ≤ C ∧ ∀ z : ℂ, E ≤ z.re →
      1 / 2 ≤ ‖F.toFun z‖ ∧ ‖logDeriv F.toFun z‖ ≤ C := by
  obtain ⟨E, hE, hlower⟩ := exists_lseries_lower_bound F.coeff (ℓ := 1) one_pos
    (by simp [F.coeff_one]) (fun n hn hlt ↦ by omega) (F.lseries 2 (by norm_num)).1
  obtain ⟨c, hc⟩ := aPointDifference_eq_lseries F 1 0
  let M := ∑' n, ‖LSeries.term c 2 n‖
  refine ⟨E, 2 * M, hE, by positivity, fun z hz ↦ ?_⟩
  have hz₂ : 2 ≤ z.re := hE.trans hz
  have hlow : 1 / 2 ≤ ‖F.toFun z‖ := by
    rw [← (F.lseries z (by linarith)).2]
    simpa [F.coeff_one] using hlower z hz
  have hder : deriv F.toFun z = LSeries c z := by
    simpa [iteratedDeriv_one] using (hc z (by linarith)).2
  have hs := (hc z (by linarith)).1.norm
  have hD : ‖LSeries c z‖ ≤ M :=
    (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n ↦
      LSeries.norm_term_le_of_re_le_re c (by simpa using hz₂) n) (hc 2 (by norm_num)).1.norm)
  refine ⟨hlow, ?_⟩
  rw [logDeriv_apply, hder, norm_div]
  calc
    _ ≤ M / (1 / 2) := div_le_div₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hD (by norm_num) hlow
    _ = _ := by ring

private lemma logDeriv_completed_reflect (F : SelbergClassFunction) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ z : ℂ, T < z.im → ∀ j : Fin F.r, 0 < F.lam j * z.im + (F.mu j).im)
    {z : ℂ} (hz : T < z.im) :
    completed F z = F.omega * (starRingEnd ℂ) (completed F (1 - (starRingEnd ℂ) z)) ∧
      logDeriv (completed F) z =
        -(starRingEnd ℂ) (logDeriv (completed F) (1 - (starRingEnd ℂ) z)) := by
  let H := completed F ∘ (1 - ·)
  have hEq : EqOn (completed F) (fun w ↦ F.omega * (starRingEnd ℂ) (H ((starRingEnd ℂ) w)))
      {w | T < w.im} := by
    intro w hw
    have hw' : T < w.im := hw
    have hw₀ : w ≠ 0 := by intro h; simp [h] at hw'; linarith
    have hw₁ : w ≠ 1 := by intro h; simp [h] at hw'; linarith
    apply F.functionalEquation w hw₀ hw₁
    intro j n
    have hj := hp w hw' j
    exact ⟨fun h ↦ by
      have h' := congrArg Complex.im h
      simp [Complex.mul_im] at h'
      linarith, fun h ↦ by
      have h' := congrArg Complex.im h
      simp [Complex.mul_im] at h'
      linarith⟩
  refine ⟨hEq hz, ?_⟩
  have hev := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (s := {w : ℂ | T < w.im}) hz
  have hω : F.omega ≠ 0 := by
    intro h
    simpa [h] using F.norm_omega
  rw [(logDeriv_congr_nhds (eventually_of_mem hev hEq)).eq_of_nhds, logDeriv_const_mul z _ hω]
  change logDeriv (star ∘ H ∘ (starRingEnd ℂ)) z = _
  rw [logDeriv_apply, deriv_star_conj]
  simp [Function.comp_def, H, deriv_comp_const_sub, logDeriv_apply, neg_div]

private lemma exists_abs_log_norm_affine_sub_le (a b : ℂ) (ha : a ≠ 0) :
    ∃ T C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, T ≤ ‖z‖ →
      |Real.log ‖a * z + b‖ - Real.log ‖z‖| ≤ C := by
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨max 1 (2 * ‖b‖ / ‖a‖),
    |Real.log (‖a‖ / 2)| + |Real.log (‖a‖ + ‖b‖)|, by positivity, fun z hz ↦ ?_⟩
  have h₁ : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have h₂ : 2 * ‖b‖ ≤ ‖a‖ * ‖z‖ := by
    have := (div_le_iff₀ ha₀).mp ((le_max_right _ _).trans hz)
    simpa [mul_comm] using this
  have hlow : (‖a‖ / 2) * ‖z‖ ≤ ‖a * z + b‖ := by
    have h := norm_sub_le (a * z + b) b
    simp only [add_sub_cancel_right, norm_mul] at h
    linarith
  have hhigh : ‖a * z + b‖ ≤ (‖a‖ + ‖b‖) * ‖z‖ := by
    have h := norm_add_le (a * z) b
    rw [norm_mul] at h
    nlinarith [norm_nonneg b]
  have hl := Real.log_le_log (by positivity) hlow
  have hu := Real.log_le_log (lt_of_lt_of_le (by positivity) hlow) hhigh
  rw [Real.log_mul (by positivity) (by positivity)] at hl hu
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (Real.log (‖a‖ / 2)), abs_nonneg (Real.log (‖a‖ + ‖b‖))]
  · linarith [le_abs_self (Real.log (‖a‖ + ‖b‖)), abs_nonneg (Real.log (‖a‖ / 2))]

private lemma gamma_logDeriv_pair_bounds {lam : ℝ} (hl : 0 < lam) (mu : ℂ) :
    ∃ L T C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ L → T ≤ z.im →
      let p := (lam : ℂ) * z + mu
      let q := (lam : ℂ) * (1 - (starRingEnd ℂ) z) + mu
      1 ≤ p.im ∧ ‖Complex.digamma p - (Real.log ‖z‖ : ℂ)‖ ≤ C ∧
        ‖Complex.digamma q - (Real.log ‖z‖ : ℂ)‖ ≤ C := by
  let d := 5 + |Real.eulerMascheroniConstant|
  obtain ⟨T₁, C₁, hC₁, h₁⟩ := exists_abs_log_norm_affine_sub_le (-(lam : ℂ)) (1 - mu)
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hl.ne'))
  obtain ⟨T₂, C₂, hC₂, h₂⟩ := exists_abs_log_norm_affine_sub_le (-(lam : ℂ)) ((lam : ℂ) + mu)
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hl.ne'))
  let L := min (-(mu.re + 1) / lam) (1 - (2 - mu.re) / lam)
  let T := max (max T₁ T₂) ((1 - mu.im) / lam)
  refine ⟨L, T, d + C₁ + C₂ + Real.pi * 3, by dsimp [d]; positivity, ?_⟩
  intro z hz ht
  dsimp only
  let p := (lam : ℂ) * z + mu
  let q := (lam : ℂ) * (1 - (starRingEnd ℂ) z) + mu
  have hpi : p.im = lam * z.im + mu.im := by simp [p, Complex.mul_im]
  have hpr : p.re = lam * z.re + mu.re := by simp [p, Complex.mul_re]
  have hqr : q.re = lam * (1 - z.re) + mu.re := by simp [q, Complex.mul_re]
  have hp₁ : 1 ≤ p.im := by
    have h := (div_le_iff₀ hl).mp ((le_max_right _ _).trans ht)
    rw [hpi]
    linarith
  have hp₂ : 1 < (1 - p).re := by
    have h := (le_div_iff₀ hl).mp (hz.trans (min_le_left _ _))
    simp only [Complex.sub_re, Complex.one_re, hpr]
    linarith
  have hq₂ : 1 < q.re := by
    have h : (2 - mu.re) / lam ≤ 1 - z.re := by
      linarith [hz.trans (min_le_right _ _)]
    have hh := (div_le_iff₀ hl).mp h
    rw [hqr]
    linarith
  have hh₁ := h₁ z (((le_max_left _ _).trans ((le_max_left _ _).trans ht)).trans
    (Complex.im_le_norm _))
  have hh₂ := h₂ ((starRingEnd ℂ) z)
    (((le_max_right _ _).trans ((le_max_left _ _).trans ht)).trans
      (by simpa using Complex.im_le_norm z))
  have hP : -(lam : ℂ) * z + (1 - mu) = 1 - p := by dsimp [p]; ring
  have hQ : -(lam : ℂ) * (starRingEnd ℂ) z + ((lam : ℂ) + mu) = q := by dsimp [q]; ring
  rw [hP] at hh₁
  rw [hQ, Complex.norm_conj] at hh₂
  have hd₁ := norm_digamma_sub_log_norm_le hp₂
  have hd₂ := norm_digamma_sub_log_norm_le hq₂
  have hc := norm_cot_le_three (z := (Real.pi : ℂ) * p) (by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    nlinarith [Real.pi_gt_three])
  have he := Complex.digamma_one_sub (s := p) (fun n hn ↦ by
    have := congrArg Complex.im hn
    simp at this
    linarith)
  have h₃ : ‖Complex.digamma (1 - p) - Complex.digamma p‖ ≤ Real.pi * 3 := by
    rw [he, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left hc Real.pi_pos.le
  have hlo₁ : ‖(Real.log ‖1 - p‖ : ℂ) - (Real.log ‖z‖ : ℂ)‖ ≤ C₁ := by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hlo₂ : ‖(Real.log ‖q‖ : ℂ) - (Real.log ‖z‖ : ℂ)‖ ≤ C₂ := by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨hp₁, ?_, ?_⟩
  · calc
      _ ≤ ‖Complex.digamma p - Complex.digamma (1 - p)‖ +
            ‖Complex.digamma (1 - p) - (Real.log ‖1 - p‖ : ℂ)‖ +
            ‖(Real.log ‖1 - p‖ : ℂ) - (Real.log ‖z‖ : ℂ)‖ := by
        simpa only [sub_add_sub_cancel] using (norm_add_le _
          ((Real.log ‖1 - p‖ : ℂ) - (Real.log ‖z‖ : ℂ))).trans
          (add_le_add_left (norm_add_le (Complex.digamma p - Complex.digamma (1 - p))
            (Complex.digamma (1 - p) - (Real.log ‖1 - p‖ : ℂ))) _)
      _ ≤ _ := by rw [norm_sub_rev]; linarith
  · calc
      _ ≤ ‖Complex.digamma q - (Real.log ‖q‖ : ℂ)‖ +
            ‖(Real.log ‖q‖ : ℂ) - (Real.log ‖z‖ : ℂ)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (Complex.digamma q - (Real.log ‖q‖ : ℂ)) ((Real.log ‖q‖ : ℂ) - (Real.log ‖z‖ : ℂ))
      _ ≤ _ := by linarith [Real.pi_pos]

private lemma logDeriv_selberg_left_estimate (F : SelbergClassFunction) :
    ∃ L T C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ L → T ≤ z.im →
      F.toFun z ≠ 0 ∧
        ‖logDeriv F.toFun z + (((2 * ∑ j, F.lam j) * Real.log ‖z‖ : ℝ) : ℂ)‖ ≤ C := by
  classical
  obtain ⟨E, M, -, hM, hright⟩ := right_nonzero_and_logDeriv_le F
  choose L T C hC hpair using fun j : Fin F.r ↦ gamma_logDeriv_pair_bounds (F.lam_pos j) (F.mu j)
  obtain ⟨L₀, hL₀⟩ := (finite_range fun j ↦ -L j).bddAbove
  obtain ⟨T₀, hT₀⟩ := (finite_range T).bddAbove
  let T₁ := max 1 T₀
  let L₁ := min (1 - E) (-L₀)
  let K : ℝ := ∑ j, F.lam j * C j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ mul_nonneg (F.lam_pos j).le (hC j)
  refine ⟨L₁, T₁ + 1, M + 2 * |Real.log F.Q| + 2 * K, by positivity, ?_⟩
  intro z hz hzi
  let w := 1 - (starRingEnd ℂ) z
  have he : E ≤ w.re := by
    have h := hz.trans (min_le_left (1 - E) (-L₀))
    simpa [w] using (show E ≤ 1 - z.re by linarith)
  have hwim : w.im = z.im := by simp [w]
  have hT : 0 ≤ T₁ := zero_le_one.trans (le_max_left _ _)
  have ht₁ : T₁ < z.im := by linarith
  let p (j : Fin F.r) (u : ℂ) := (F.lam j : ℂ) * u + F.mu j
  have hp (u : ℂ) (hu : T₁ < u.im) (j : Fin F.r) :
      0 < F.lam j * u.im + (F.mu j).im := by
    let y : ℂ := ⟨L j, u.im⟩
    have hty : T j ≤ y.im := (hT₀ (mem_range_self j)).trans ((le_max_right _ _).trans hu.le)
    have hy := (hpair j y le_rfl hty).1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] at hy
    exact zero_lt_one.trans_le hy
  obtain ⟨heq, hlog⟩ := logDeriv_completed_reflect F hT hp ht₁
  have hzp (j : Fin F.r) (n : ℕ) : p j z ≠ -(n : ℂ) := by
    intro h
    have hh := congrArg Complex.im h
    simp [p, Complex.mul_im] at hh
    linarith [hp z ht₁ j]
  have hwp (j : Fin F.r) (n : ℕ) : p j w ≠ -(n : ℂ) := by
    intro h
    have hh := congrArg Complex.im h
    simp [p, Complex.mul_im, hwim] at hh
    linarith [hp z ht₁ j]
  have hz₁ : z ≠ 1 := by intro h; simp [h] at ht₁; linarith
  have hw₁ : w ≠ 1 := by intro h; simp [h] at hwim; linarith
  have hfw : F.toFun w ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (hright _ he).1)
  have hfw' : completed F w ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hfw (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr F.Q_pos.ne')))) ?_
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero (hwp j)
  have hfz : F.toFun z ≠ 0 := by
    intro h
    have hω : F.omega ≠ 0 := norm_pos_iff.mp (by rw [F.norm_omega]; norm_num)
    have hbad : completed F z = 0 := by simp [completed, h]
    exact mul_ne_zero hω ((map_ne_zero (starRingEnd ℂ)).2 hfw') (heq.symm.trans hbad)
  rw [logDeriv_completed F hz₁ hfz hzp, logDeriv_completed F hw₁ hfw hwp] at hlog
  let l : ℝ := Real.log ‖z‖
  let D : ℝ := ∑ j, F.lam j
  let G (u : ℂ) : ℂ := ∑ j, (F.lam j : ℂ) * Complex.digamma (p j u)
  have hpbd (j : Fin F.r) : ‖Complex.digamma (p j z) - (l : ℂ)‖ ≤ C j ∧
      ‖Complex.digamma (p j w) - (l : ℂ)‖ ≤ C j := by
    have hL : z.re ≤ L j := (hz.trans (min_le_right _ _)).trans
      (by have := hL₀ (mem_range_self j); linarith)
    exact (hpair j z hL ((hT₀ (mem_range_self j)).trans ((le_max_right _ _).trans ht₁.le))).2
  have hG (u : ℂ) (hu : u = z ∨ u = w) : ‖G u - ((D * l : ℝ) : ℂ)‖ ≤ K := by
    have h : G u - ((D * l : ℝ) : ℂ) =
        ∑ j, (F.lam j : ℂ) * (Complex.digamma (p j u) - (l : ℂ)) := by
      simp only [G, D, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, mul_sub,
        Finset.sum_sub_distrib]
    rw [h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (F.lam_pos j).le]
    exact mul_le_mul_of_nonneg_left (hu.elim (fun h ↦ h ▸ (hpbd j).1)
      (fun h ↦ h ▸ (hpbd j).2)) (F.lam_pos j).le
  change logDeriv F.toFun z + (Real.log F.Q : ℂ) + G z =
    -(starRingEnd ℂ) (logDeriv F.toFun w + (Real.log F.Q : ℂ) + G w) at hlog
  have hdecomp : logDeriv F.toFun z + (((2 * D) * l : ℝ) : ℂ) =
      -(starRingEnd ℂ) (logDeriv F.toFun w) - ((2 * Real.log F.Q : ℝ) : ℂ) -
        (G z - ((D * l : ℝ) : ℂ)) - (starRingEnd ℂ) (G w - ((D * l : ℝ) : ℂ)) := by
    simp only [map_add, map_sub, Complex.conj_ofReal] at hlog ⊢
    push_cast
    linear_combination hlog
  refine ⟨hfz, ?_⟩
  change ‖logDeriv F.toFun z + (((2 * D) * l : ℝ) : ℂ)‖ ≤ _
  rw [hdecomp]
  calc
    _ ≤ ‖-(starRingEnd ℂ) (logDeriv F.toFun w) - ((2 * Real.log F.Q : ℝ) : ℂ) -
          (G z - ((D * l : ℝ) : ℂ))‖ + ‖(starRingEnd ℂ) (G w - ((D * l : ℝ) : ℂ))‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      have h₁ := norm_sub_le
        (-(starRingEnd ℂ) (logDeriv F.toFun w) - ((2 * Real.log F.Q : ℝ) : ℂ))
        (G z - ((D * l : ℝ) : ℂ))
      have h₂ := norm_sub_le (-(starRingEnd ℂ) (logDeriv F.toFun w))
        ((2 * Real.log F.Q : ℝ) : ℂ)
      simp only [norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at h₂ ⊢
      linarith [hG z (.inl rfl), hG w (.inr rfl), (hright _ he).2]

private lemma log_norm_le_two_mul_of_dist_le_one {w z : ℂ}
    (hz : 1 ≤ Real.log ‖z‖) (hw : 1 ≤ Real.log ‖w‖) (hd : ‖w - z‖ ≤ 1) :
    Real.log ‖w‖ ≤ 2 * Real.log ‖z‖ := by
  have hzn : 1 ≤ ‖z‖ := by
    by_contra h
    linarith [Real.log_nonpos (norm_nonneg z) (le_of_not_ge h)]
  have hwn : 0 < ‖w‖ := by
    by_contra h
    have hn : ‖w‖ = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    norm_num [hn] at hw
  have hb : ‖w‖ ≤ 2 * ‖z‖ := by
    have := norm_add_le (w - z) z
    rw [sub_add_cancel] at this
    linarith
  have h := Real.log_le_log hwn hb
  rw [Real.log_mul (by norm_num) (by linarith)] at h
  have hlog₂ : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp 1])
  linarith

-- For R = F⁽ⁿ⁾/F, the next ratio is R′ + (F′/F) R. Cauchy's estimate controls R′.
private lemma left_iteratedDeriv_ratio (F : SelbergClassFunction) (k : ℕ) :
    ∃ L T C : ℝ, Real.exp 1 ≤ T ∧ 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ L → T ≤ z.im →
      F.toFun z ≠ 0 ∧
        ‖iteratedDeriv (k + 1) F.toFun z / F.toFun z -
          (((-(2 * ∑ j, F.lam j) * Real.log ‖z‖ : ℝ) : ℂ) ^ (k + 1))‖ ≤
            C * Real.log ‖z‖ ^ k := by
  let d : ℝ := 2 * ∑ j, F.lam j
  let A (z : ℂ) := ((-d * Real.log ‖z‖ : ℝ) : ℂ)
  have hd : 0 ≤ d := mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ (F.lam_pos j).le)
  obtain ⟨L₀, T₀, E, hE, hF⟩ := logDeriv_selberg_left_estimate F
  have hlogF (z : ℂ) (hl : z.re ≤ L₀) (ht : T₀ ≤ z.im) :
      ‖logDeriv F.toFun z - A z‖ ≤ E := by
    simpa [A, neg_mul, sub_neg_eq_add, d] using (hF z hl ht).2
  have hlog (z : ℂ) (hz : Real.exp 1 ≤ z.im) : 1 ≤ Real.log ‖z‖ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hz.trans (Complex.im_le_norm z))
  have hA (z : ℂ) (hz : Real.exp 1 ≤ z.im) : ‖A z‖ = d * Real.log ‖z‖ := by
    dsimp [A]
    rw [Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg hd (by linarith [hlog z hz]))]
  induction k with
  | zero =>
    refine ⟨L₀, max (Real.exp 1) T₀, E, le_max_left _ _, hE, fun z hz ht ↦
      ⟨(hF z hz ((le_max_right _ _).trans ht)).1, ?_⟩⟩
    simpa [d, A, iteratedDeriv_one, logDeriv_apply] using hlogF z hz ((le_max_right _ _).trans ht)
  | succ k ih =>
    obtain ⟨L, T, C, hT, hC, hbd⟩ := ih
    let R : ℂ → ℂ := fun z ↦ iteratedDeriv (k + 1) F.toFun z / F.toFun z
    let B : ℝ := C + d ^ (k + 1)
    have hB : 0 ≤ B := by positivity
    refine ⟨min L L₀ - 1, max T T₀ + 1,
      B * 2 ^ (k + 1) + E * B + d * C, by linarith [le_max_left T T₀], by positivity, ?_⟩
    intro z hzl hzi
    have hz₀ : Real.exp 1 ≤ z.im := by linarith [le_max_left T T₀]
    have hlz := hlog z hz₀
    have hzF := hF z (by linarith [min_le_right L L₀]) (by linarith [le_max_right T T₀])
    have hdisk (w : ℂ) (hw : w ∈ closedBall z 1) : w.re ≤ L ∧ T ≤ w.im ∧ ‖w - z‖ ≤ 1 := by
      have hn : ‖w - z‖ ≤ 1 := by simpa [dist_eq] using hw
      have h₁ := (Complex.abs_re_le_norm _).trans hn
      have h₂ := (Complex.abs_im_le_norm _).trans hn
      rw [Complex.sub_re, abs_le] at h₁
      rw [Complex.sub_im, abs_le] at h₂
      exact ⟨by linarith [h₁.2, min_le_left L L₀], by linarith [h₂.1, le_max_left T T₀], hn⟩
    have han (n : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv n F.toFun) (closedBall z 1) := by
      have hsub : closedBall z 1 ⊆ ({1}ᶜ : Set ℂ) := by
        intro w hw
        have h := hT.trans (hdisk w hw).2.1
        rintro (rfl : w = 1)
        norm_num at h
        linarith [Real.exp_pos 1]
      simpa using (analyticOnNhd_aPointDifference F n 0).mono hsub
    have hRa : AnalyticOnNhd ℂ R (closedBall z 1) := by
      intro w hw
      obtain ⟨hw₁, hw₂, -⟩ := hdisk w hw
      have hd₀ : AnalyticAt ℂ F.toFun w := by simpa using han 0 w hw
      exact (han (k + 1) w hw).div hd₀ (hbd w hw₁ hw₂).1
    have hRbd (w : ℂ) (hw : w ∈ closedBall z 1) : ‖R w‖ ≤ B * Real.log ‖w‖ ^ (k + 1) := by
      obtain ⟨hw₁, hw₂, -⟩ := hdisk w hw
      have hl := hlog w (hT.trans hw₂)
      have hh := (hbd w hw₁ hw₂).2
      change ‖R w - A w ^ (k + 1)‖ ≤ _ at hh
      have htri := norm_add_le (R w - A w ^ (k + 1)) (A w ^ (k + 1))
      rw [sub_add_cancel, norm_pow, hA w (hT.trans hw₂), mul_pow] at htri
      apply htri.trans
      rw [add_mul]
      apply add_le_add_left
      apply hh.trans
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hl) hC
    have hDC : DiffContOnCl ℂ R (ball z 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ one_ne_zero]
      exact hRa.differentiableOn
    have hCd (w : ℂ) (hw : w ∈ sphere z 1) :
        ‖R w‖ ≤ B * 2 ^ (k + 1) * Real.log ‖z‖ ^ (k + 1) := by
      have hw' := sphere_subset_closedBall hw
      have h := hdisk w hw'
      have hlw := hlog w (hT.trans h.2.1)
      refine (hRbd w hw').trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (log_norm_le_two_mul_of_dist_le_one hlz hlw h.2.2) _) hB
    have hdr : ‖deriv R z‖ ≤ B * 2 ^ (k + 1) * Real.log ‖z‖ ^ (k + 1) := by
      simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hDC hCd
    have hmem : z ∈ closedBall z 1 := mem_closedBall_self zero_le_one
    have hquot :
        iteratedDeriv (k + 1 + 1) F.toFun z / F.toFun z =
          deriv R z + logDeriv F.toFun z * R z := by
      have hf : DifferentiableAt ℂ F.toFun z := by
        simpa using (han 0 z hmem).differentiableAt
      have ha := (han (k + 1) z hmem).differentiableAt
      have hh := (ha.hasDerivAt.div hf.hasDerivAt hzF.1).deriv
      rw [iteratedDeriv_succ, logDeriv_apply]
      change _ = deriv (iteratedDeriv (k + 1) F.toFun / F.toFun) z + _
      rw [hh]
      dsimp [R]
      field_simp [hzF.1]
      ring
    have hrec :
        iteratedDeriv (k + 1 + 1) F.toFun z / F.toFun z - A z ^ (k + 1 + 1) =
          deriv R z + (logDeriv F.toFun z - A z) * R z +
            A z * (R z - A z ^ (k + 1)) := by rw [hquot, pow_succ]; ring
    have hEbd := hlogF z (by linarith [min_le_right L L₀]) (by linarith [le_max_right T T₀])
    have hh := (hbd z (hdisk z hmem).1 (hdisk z hmem).2.1).2
    change ‖R z - A z ^ (k + 1)‖ ≤ _ at hh
    refine ⟨hzF.1, ?_⟩
    change ‖iteratedDeriv (k + 1 + 1) F.toFun z / F.toFun z - A z ^ (k + 1 + 1)‖ ≤ _
    rw [hrec]
    calc
      _ ≤ ‖deriv R z‖ + ‖(logDeriv F.toFun z - A z) * R z‖ +
            ‖A z * (R z - A z ^ (k + 1))‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ B * 2 ^ (k + 1) * Real.log ‖z‖ ^ (k + 1) +
          E * (B * Real.log ‖z‖ ^ (k + 1)) + (d * Real.log ‖z‖) * (C * Real.log ‖z‖ ^ k) := by
        rw [norm_mul, norm_mul, hA z hz₀]
        exact add_le_add (add_le_add hdr (mul_le_mul hEbd (hRbd z hmem) (norm_nonneg _) hE))
          (mul_le_mul_of_nonneg_left hh (by positivity))
      _ = _ := by rw [pow_succ (Real.log ‖z‖) k]; ring

private lemma hasDerivAt_norm_sq_horizontal {f : ℂ → ℂ} {x : ℝ} {b : ℂ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + b)) (h₀ : f ((x : ℂ) + b) ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ ‖f ((y : ℂ) + b)‖ ^ 2)
      (2 * (logDeriv f ((x : ℂ) + b)).re * ‖f ((x : ℂ) + b)‖ ^ 2) x := by
  have hd := hf.hasDerivAt.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const b)
  have h := hd.comp_ofReal.norm_sq
  simp only [id_eq, mul_one, Complex.inner] at h
  convert h using 1
  · rfl
  rw [mul_assoc]
  congr 1
  have he : deriv f ((x : ℂ) + b) = logDeriv f ((x : ℂ) + b) * f ((x : ℂ) + b) := by
    rw [logDeriv_apply, div_mul_cancel₀ _ h₀]
  simp only [Function.comp_apply, he, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma le_norm_Gamma_of_re_le {p q : ℂ} (hi : p.im = q.im)
    (hpi : Real.exp (5 + |Real.eulerMascheroniConstant|) ≤ p.im)
    (hp : 2 ≤ p.re) (hpr : p.re ≤ q.re) : ‖Complex.Gamma p‖ ≤ ‖Complex.Gamma q‖ := by
  let y := p.im * I
  have hdata (x : ℝ) (hx : x ∈ Ici (2 : ℝ)) :
      DifferentiableAt ℂ Complex.Gamma ((x : ℂ) + y) ∧ Complex.Gamma ((x : ℂ) + y) ≠ 0 ∧
        0 ≤ (logDeriv Complex.Gamma ((x : ℂ) + y)).re := by
    let z := (x : ℂ) + y
    have hxr : z.re = x := by simp [z, y]
    have hxi : z.im = p.im := by simp [z, y]
    have hre : 1 < z.re := by rw [hxr]; exact one_lt_two.trans_le hx
    have hpole (n : ℕ) : z ≠ -(n : ℂ) := by
      intro h
      have ht := congrArg Complex.re h
      simp at ht
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨(Complex.analyticAt_Gamma _ hpole).differentiableAt, Complex.Gamma_ne_zero hpole, ?_⟩
    rw [← Complex.digamma_def]
    have hl := Real.log_le_log (Real.exp_pos (5 + |Real.eulerMascheroniConstant|))
      (hpi.trans (hxi ▸ Complex.im_le_norm z))
    rw [Real.log_exp] at hl
    have hh := norm_digamma_sub_log_norm_le hre
    have h := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hh)
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    linarith
  have hmono : MonotoneOn (fun r : ℝ ↦ ‖Complex.Gamma ((r : ℂ) + y)‖ ^ 2) (Ici 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
    · exact fun x hx ↦ (hasDerivAt_norm_sq_horizontal (hdata x hx).1
        (hdata x hx).2.1).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      exact (hasDerivAt_norm_sq_horizontal (hdata x hx').1
        (hdata x hx').2.1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hasDerivAt_norm_sq_horizontal (hdata x hx').1 (hdata x hx').2.1).deriv]
      exact mul_nonneg (mul_nonneg two_pos.le (hdata x hx').2.2) (sq_nonneg _)
  have hpq := hmono hp (hp.trans hpr) hpr
  have hp' : (p.re : ℂ) + y = p := by apply Complex.ext <;> simp [y]
  have hq' : (q.re : ℂ) + y = q := by apply Complex.ext <;> simp [y, hi]
  dsimp only at hpq
  rw [hp', hq'] at hpq
  nlinarith [norm_nonneg (Complex.Gamma p), norm_nonneg (Complex.Gamma q)]

private lemma gamma_ratio_ge_one {p q : ℂ} (hi : p.im = q.im) (hp : p.re ≤ 2)
    (hq : 3 ≤ q.re) (hpi : Real.exp (5 + |Real.eulerMascheroniConstant|) ≤ p.im) :
    ‖Complex.Gamma p‖ ≤ ‖Complex.Gamma q‖ := by
  let n := ⌈2 - p.re⌉₊
  have hre₁ : 2 ≤ (p + n).re := by
    have hn := Nat.le_ceil (2 - p.re)
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hre₂ : (p + n).re ≤ q.re := by
    have hn := Nat.ceil_lt_add_one (sub_nonneg.mpr hp)
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hpi₁ : 1 ≤ p.im := (Real.one_le_exp (by positivity)).trans hpi
  have hstep (j : ℕ) : ‖Complex.Gamma p‖ ≤ ‖Complex.Gamma (p + j)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : (p + j).im = p.im := by simp
      have hj₀ : p + j ≠ 0 := by
        intro h
        rw [h, Complex.zero_im] at hj
        linarith
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hj₀, norm_mul]
      refine ih.trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
      exact hpi₁.trans (by simpa [hj] using Complex.im_le_norm (p + j))
  exact (hstep n).trans
    (le_norm_Gamma_of_re_le (by simpa using hi) (by simpa using hpi) hre₁ hre₂)

private lemma exists_left_line_lower_bound (F : SelbergClassFunction) (L : ℝ) :
    ∃ x T B : ℝ, x ≤ L ∧ 0 < B ∧ ∀ z : ℂ, z.re = x → T ≤ z.im → B ≤ ‖F.toFun z‖ := by
  obtain ⟨E, _, _, _, hF⟩ := right_nonzero_and_logDeriv_le F
  let K := Real.exp (5 + |Real.eulerMascheroniConstant|)
  have hK : 0 < K := Real.exp_pos _
  let cut (j : Fin F.r) : ℝ := min ((2 - (F.mu j).re) / F.lam j)
    (1 - (3 - (F.mu j).re) / F.lam j)
  obtain ⟨X, hX⟩ := (finite_range fun j ↦ -cut j).bddAbove
  obtain ⟨U, hU⟩ := (finite_range fun j : Fin F.r ↦ (K - (F.mu j).im) / F.lam j).bddAbove
  let x := min (min L (1 - E)) (-X)
  let T := max 1 U
  refine ⟨x, T + 1, F.Q ^ (1 - 2 * x) / 2, (min_le_left _ _).trans (min_le_left _ _),
    div_pos (Real.rpow_pos_of_pos F.Q_pos _) two_pos, ?_⟩
  intro z hz hzi
  let w := 1 - (starRingEnd ℂ) z
  have hwe : E ≤ w.re := by
    have hx := (min_le_left (min L (1 - E)) (-X)).trans (min_le_right _ _)
    simp [w, hz]
    linarith
  have him (u : ℂ) (hu : T < u.im) (j : Fin F.r) : K ≤ F.lam j * u.im + (F.mu j).im := by
    have hh := (div_le_iff₀ (F.lam_pos j)).mp ((hU (mem_range_self j)).trans
      ((le_max_right _ _).trans hu.le))
    linarith
  have ht : T < z.im := by linarith
  have heq := (logDeriv_completed_reflect F (zero_le_one.trans (le_max_left _ _))
    (fun u hu j ↦ hK.trans_le (him u hu j)) ht).1
  let p (j : Fin F.r) := (F.lam j : ℂ) * z + F.mu j
  let q (j : Fin F.r) := (F.lam j : ℂ) * w + F.mu j
  have hpi (j : Fin F.r) : K ≤ (p j).im := by simpa [p, Complex.mul_im] using him z ht j
  have hqi (j : Fin F.r) : (p j).im = (q j).im := by simp [p, q, w, Complex.mul_im]
  have hΓ (j : Fin F.r) : ‖Complex.Gamma (p j)‖ ≤ ‖Complex.Gamma (q j)‖ := by
    have hx : x ≤ cut j := (min_le_right _ _).trans (by
      have hh := hX (mem_range_self j)
      linarith)
    have h₁ := (le_div_iff₀ (F.lam_pos j)).mp (hx.trans (min_le_left _ _))
    have h₂ := (div_le_iff₀ (F.lam_pos j)).mp
      (show (3 - (F.mu j).re) / F.lam j ≤ 1 - x by linarith [hx.trans (min_le_right _ _)])
    apply gamma_ratio_ge_one (hqi j) _ _ (hpi j)
    · dsimp [p]; simp [Complex.mul_re, hz]; linarith
    · dsimp [q, w]; simp [Complex.mul_re, hz]; linarith
  have hprod : 0 < ∏ j, ‖Complex.Gamma (p j)‖ :=
    Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (Complex.Gamma_ne_zero fun n hn ↦ by
      have h := hpi j
      simp [hn] at h
      linarith)
  have hh := congrArg norm heq
  change ‖F.toFun z * (F.Q : ℂ) ^ z * ∏ j, Complex.Gamma (p j)‖ =
    ‖F.omega * (starRingEnd ℂ) (F.toFun w * (F.Q : ℂ) ^ w * ∏ j, Complex.Gamma (q j))‖ at hh
  have hwr : w.re = 1 - x := by simp [w, hz]
  simp only [norm_mul, norm_prod, Complex.norm_conj, F.norm_omega, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos F.Q_pos, hz, hwr] at hh
  have hl := (hF w hwe).1
  have hprod' := Finset.prod_le_prod₀ (fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg _)
    (fun j _ ↦ hΓ j)
  have hQ₁ := Real.rpow_pos_of_pos F.Q_pos (1 - x)
  have hQ₂ := Real.rpow_pos_of_pos F.Q_pos x
  rw [show 1 - 2 * x = (1 - x) - x by ring, Real.rpow_sub F.Q_pos]
  rw [div_right_comm, div_le_iff₀ hQ₂]
  apply le_of_mul_le_mul_right _ hprod
  rw [hh]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right hl hQ₁.le]

-- At large heights the real part of F′/F is negative, so |F| increases towards the left.
private lemma exists_norm_selberg_ge_on_left (F : SelbergClassFunction)
    (hd : 0 < ∑ j, F.lam j) :
    ∃ L T B : ℝ, 0 < B ∧ ∀ z : ℂ, z.re ≤ L → T ≤ z.im → B ≤ ‖F.toFun z‖ := by
  obtain ⟨L, T, C, hC, hbd⟩ := logDeriv_selberg_left_estimate F
  let d : ℝ := 2 * ∑ j, F.lam j
  have hd₀ : 0 < d := by positivity
  obtain ⟨x, U, B, hx, hB, hline⟩ := exists_left_line_lower_bound F L
  refine ⟨x, max (max U T) (Real.exp ((C + 1) / d)), B, hB, ?_⟩
  intro z hz hzi
  let y := (z.im : ℂ) * I
  have him : 0 < z.im :=
    (Real.exp_pos _).trans_le ((le_max_right _ _).trans hzi)
  have hdata (u : ℝ) (hu : u ∈ Iic x) :
      DifferentiableAt ℂ F.toFun ((u : ℂ) + y) ∧ F.toFun ((u : ℂ) + y) ≠ 0 ∧
        (logDeriv F.toFun ((u : ℂ) + y)).re ≤ 0 := by
    let v := (u : ℂ) + y
    have hvᵣ : v.re = u := by simp [v, y]
    have hvᵢ : v.im = z.im := by simp [v, y]
    have hneq : v ∈ ({1}ᶜ : Set ℂ) := by
      intro heq
      rw [show v = 1 from heq, Complex.one_im] at hvᵢ
      linarith
    have hh := hbd v (hvᵣ ▸ hu.trans hx) (hvᵢ ▸ (le_max_right U T).trans
      ((le_max_left _ _).trans hzi))
    refine ⟨by simpa using ((analyticOnNhd_aPointDifference F 0 0) v hneq).differentiableAt,
      hh.1, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos ((C + 1) / d))
      (((le_max_right _ _).trans hzi).trans (hvᵢ ▸ Complex.im_le_norm v))
    rw [Real.log_exp, div_le_iff₀ hd₀] at hl
    have h := (Complex.re_le_norm _).trans hh.2
    simp only [Complex.add_re, Complex.ofReal_re] at h
    linarith
  have hm : AntitoneOn (fun u : ℝ ↦ ‖F.toFun ((u : ℂ) + y)‖ ^ 2) (Iic x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic x)
    · exact fun u hu ↦ (hasDerivAt_norm_sq_horizontal (hdata u hu).1
        (hdata u hu).2.1).continuousAt.continuousWithinAt
    · intro u hu
      have hu' := interior_subset hu
      exact (hasDerivAt_norm_sq_horizontal (hdata u hu').1
        (hdata u hu').2.1).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hasDerivAt_norm_sq_horizontal (hdata u hu').1 (hdata u hu').2.1).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos two_pos.le
        (hdata u hu').2.2) (sq_nonneg _)
  have he : (z.re : ℂ) + y = z := by apply Complex.ext <;> simp [y]
  have hh := hm hz le_rfl hz
  dsimp only at hh
  rw [he] at hh
  have hb : B ≤ ‖F.toFun ((x : ℂ) + y)‖ := hline _ (by simp [y])
    (by simpa [y] using (le_max_left U T).trans ((le_max_left _ _).trans hzi))
  nlinarith [norm_nonneg (F.toFun z), norm_nonneg (F.toFun ((x : ℂ) + y))]

private lemma left_bound_pos_degree (F : SelbergClassFunction) (n : ℕ) (a : ℂ)
    (hd : 0 < ∑ j, F.lam j) :
    ∃ L T : ℝ, ∀ z : ℂ, T ≤ z.im → iteratedDeriv (n + 1) F.toFun z = a → L ≤ z.re := by
  obtain ⟨x, U, B, hB, hbound⟩ := exists_norm_selberg_ge_on_left F hd
  obtain ⟨y, V, C, hV, hC, hratio⟩ := left_iteratedDeriv_ratio F n
  let d : ℝ := 2 * ∑ j, F.lam j
  let D := d ^ (n + 1)
  have hD : 0 < D := pow_pos (mul_pos two_pos hd) _
  let R := (C + ‖a‖ / B + 1) / D
  refine ⟨min x y, max (max U V) (Real.exp R), fun z ht ha ↦ ?_⟩
  by_contra! hz
  have hb := hbound z (hz.le.trans (min_le_left _ _))
    ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
  have hv := (le_max_right U V).trans ((le_max_left _ _).trans ht)
  have h := (hratio z (hz.le.trans (min_le_right _ _)) hv).2
  let l := Real.log ‖z‖
  have hl : 1 ≤ l := by
    simpa [l] using Real.log_le_log (Real.exp_pos 1)
      ((hV.trans hv).trans (Complex.im_le_norm z))
  have hRl : R ≤ l := by
    simpa [l] using Real.log_le_log (Real.exp_pos R)
      (((le_max_right _ _).trans ht).trans (Complex.im_le_norm z))
  have hDl := (div_le_iff₀ hD).mp hRl
  let A : ℂ := ((-d * l : ℝ) : ℂ) ^ (n + 1)
  have hA : ‖A‖ = D * l ^ (n + 1) := by
    simp [A, D, mul_pow, abs_of_nonneg (show 0 ≤ d from (mul_pos two_pos hd).le),
      abs_of_nonneg (show 0 ≤ l by linarith)]
  change ‖iteratedDeriv (n + 1) F.toFun z / F.toFun z - A‖ ≤ C * l ^ n at h
  rw [ha] at h
  have htri := norm_sub_le (a / F.toFun z) (a / F.toFun z - A)
  rw [sub_sub_cancel, hA, norm_div] at htri
  have hdiv := div_le_div_of_nonneg_left (norm_nonneg a) hB hb
  have hpow : 1 ≤ l ^ n := one_le_pow₀ hl
  have hm := mul_le_mul_of_nonneg_right hDl (zero_le_one.trans hpow)
  have haux := le_mul_of_one_le_right (by positivity : 0 ≤ ‖a‖ / B) hpow
  rw [pow_succ] at htri
  nlinarith

-- With no Gamma factors, differentiation preserves the reflected Dirichlet-series expansion.
private lemma reflected_lseries (F : SelbergClassFunction) [IsEmpty (Fin F.r)] (k : ℕ) :
    let d := -2 * Real.log F.Q
    ∃ c : ℕ → ℂ, c 1 = (d : ℂ) ^ k ∧
      (∀ w : ℂ, 1 < w.re → LSeriesSummable c w) ∧
      ∀ z : ℂ, z.re < 0 → iteratedDeriv k F.toFun z =
        F.omega * Complex.exp ((Real.log F.Q : ℂ) + (d : ℂ) * z) *
          (starRingEnd ℂ) (LSeries c (1 - (starRingEnd ℂ) z)) := by
  let l := Real.log F.Q
  let d : ℝ := -2 * l
  let P (z : ℂ) := F.omega * Complex.exp ((l : ℂ) + (d : ℂ) * z)
  change ∃ c : ℕ → ℂ, c 1 = (d : ℂ) ^ k ∧ _ ∧
    ∀ z : ℂ, z.re < 0 → iteratedDeriv k F.toFun z =
      P z * (starRingEnd ℂ) (LSeries c (1 - (starRingEnd ℂ) z))
  induction k with
  | zero =>
    refine ⟨F.coeff, by simp [F.coeff_one], fun w hw ↦ (F.lseries w hw).1, fun z hz ↦ ?_⟩
    let w := 1 - (starRingEnd ℂ) z
    have hw : 1 < w.re := by simp [w]; linarith
    have h₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
    have h₁ : z ≠ 1 := fun h ↦ by norm_num [h] at hz
    have hh := F.functionalEquation z h₀ h₁ (fun j ↦ isEmptyElim j)
    have hQ (s : ℂ) : (F.Q : ℂ) ^ s = Complex.exp ((l : ℂ) * s) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr F.Q_pos.ne'),
        ← Complex.ofReal_log F.Q_pos.le]
    simp only [Finset.prod_of_isEmpty, mul_one, hQ, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, map_sub, map_one, RingHomCompTriple.comp_apply,
      RingHom.id_apply] at hh
    rw [← (F.lseries w hw).2] at hh
    rw [iteratedDeriv_zero]
    apply mul_right_cancel₀ (Complex.exp_ne_zero ((l : ℂ) * z))
    rw [hh]
    dsimp only [P]
    rw [mul_right_comm _ _ (Complex.exp _), mul_assoc F.omega, ← Complex.exp_add]
    push_cast [d]
    dsimp only [w]
    ring_nf
  | succ k ih =>
    obtain ⟨c, hc, hs, he⟩ := ih
    have hlt {w : ℂ} (hw : 1 < w.re) : LSeries.abscissaOfAbsConv c < w.re :=
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
        (fun t ht ↦ hs t (by simpa using ht)) : LSeries.abscissaOfAbsConv c ≤ (1 : ℝ)).trans_lt
        (by exact_mod_cast hw)
    let b := (d : ℂ) • c + LSeries.logMul c
    refine ⟨b, by simp [b, LSeries.logMul, hc, pow_succ'], fun w hw ↦
      ((hs w hw).smul _).add (LSeriesSummable_logMul_of_lt_re (hlt hw)), fun z hz ↦ ?_⟩
    let w := 1 - (starRingEnd ℂ) z
    have hw : 1 < w.re := by simp [w]; linarith
    have hpd : HasDerivAt P (P z * (d : ℂ)) z := by
      simpa [P, mul_assoc] using
        ((((hasDerivAt_id z).const_mul (d : ℂ)).const_add (l : ℂ)).cexp.const_mul F.omega)
    have hd := (LSeries_hasDerivAt (hlt hw)).comp ((starRingEnd ℂ) z)
      ((hasDerivAt_id ((starRingEnd ℂ) z)).const_sub 1)
    have hD : HasDerivAt (fun u ↦ (starRingEnd ℂ) (LSeries c (1 - (starRingEnd ℂ) u)))
        ((starRingEnd ℂ) (LSeries (LSeries.logMul c) w)) z := by
      simpa [Function.comp_def, w] using hd.conj_conj
    have heq : iteratedDeriv k F.toFun =ᶠ[𝓝 z]
        fun u ↦ P u * (starRingEnd ℂ) (LSeries c (1 - (starRingEnd ℂ) u)) :=
      eventually_of_mem ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz) he
    rw [iteratedDeriv_succ, heq.deriv_eq, (hpd.fun_mul hD).deriv]
    change _ = P z * (starRingEnd ℂ) (LSeries b w)
    rw [LSeries_add ((hs w hw).smul _) (LSeriesSummable_logMul_of_lt_re (hlt hw)), LSeries_smul]
    simp only [map_add, map_mul, Complex.conj_ofReal]
    ring

private lemma constant_on_upper_of_constant_on_left (F : SelbergClassFunction) (k : ℕ) (a : ℂ)
    (h : ∀ z : ℂ, z.re < 0 → iteratedDeriv k F.toFun z = a) :
    ∀ z : ℂ, 0 < z.im → iteratedDeriv k F.toFun z = a := by
  let U : Set ℂ := {z | 0 < z.im}
  have hsub : U ⊆ ({1}ᶜ : Set ℂ) := by
    intro z hz
    change 0 < z.im at hz
    rintro (rfl : z = 1)
    simp at hz
  have ha := (analyticOnNhd_aPointDifference F k a).mono hsub
  have hz₀ : (-1 + I : ℂ) ∈ U := by simp [U]
  have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ (by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (s := {z : ℂ | z.re < 0}) (x := -1 + I) (by norm_num)] with z hz
      exact sub_eq_zero.mpr (h z hz))
  exact fun z hz ↦ sub_eq_zero.mp (he hz)

private lemma left_bound_empty_factors (F : SelbergClassFunction) [IsEmpty (Fin F.r)]
    (k : ℕ) (a : ℂ) :
    (∀ z : ℂ, 0 < z.im → iteratedDeriv k F.toFun z = a) ∨
      ∃ L T : ℝ, ∀ z : ℂ, T ≤ z.im → iteratedDeriv k F.toFun z = a → L ≤ z.re := by
  classical
  let l := Real.log F.Q
  let d := -2 * l
  obtain ⟨c, hc, hs, he⟩ := reflected_lseries F k
  have hω : F.omega ≠ 0 := norm_pos_iff.mp (by rw [F.norm_omega]; norm_num)
  -- A constant exponential factor lets us absorb the shift by a into the first coefficient.
  by_cases hd : d = 0
  · have hl : l = 0 := by dsimp [d] at hd; linarith
    let b := (starRingEnd ℂ) (a / F.omega)
    let e := c - b • LSeries.delta
    have hh (z : ℂ) (hz : z.re < 0) :
        iteratedDeriv k F.toFun z - a =
          F.omega * (starRingEnd ℂ) (LSeries e (1 - (starRingEnd ℂ) z)) := by
      let w := 1 - (starRingEnd ℂ) z
      have hw : 1 < w.re := by simp [w]; linarith
      have hδ : LSeriesSummable LSeries.delta w := by
        change Summable (fun n ↦ LSeries.term LSeries.delta w n)
        simpa only [LSeries.term_delta] using (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable
      rw [he z hz]
      change F.omega * Complex.exp ((l : ℂ) + (d : ℂ) * z) *
        (starRingEnd ℂ) (LSeries c w) - a = F.omega * (starRingEnd ℂ) (LSeries e w)
      rw [LSeries_sub (hs w hw) (hδ.smul _), LSeries_smul, LSeries_delta]
      simp [hd, hl, b, mul_sub]
      field_simp
    by_cases h : ∃ n : ℕ, 0 < n ∧ e n ≠ 0
    · let n := Nat.find h
      have hn : 0 < n ∧ e n ≠ 0 := Nat.find_spec h
      have hδ : LSeriesSummable LSeries.delta 2 := by
        change Summable (fun n ↦ LSeries.term LSeries.delta 2 n)
        simpa only [LSeries.term_delta] using (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable
      obtain ⟨E, hE, hb⟩ := exists_lseries_lower_bound e hn.1 hn.2 (fun j hj hjn ↦ by
        by_contra hbad
        exact Nat.find_min h hjn ⟨hj, hbad⟩) ((hs 2 (by norm_num)).sub (hδ.smul b))
      refine Or.inr ⟨1 - E, 0, fun z _ ha ↦ ?_⟩
      by_contra! hz
      let w := 1 - (starRingEnd ℂ) z
      have hw : E ≤ w.re := by simp [w]; linarith
      have hpos := (div_pos (norm_pos_iff.mpr hn.2)
        (mul_pos two_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn.1) w.re))).trans_le (hb w hw)
      exact (mul_ne_zero hω ((map_ne_zero (starRingEnd ℂ)).2 (norm_pos_iff.mp hpos)))
        ((hh z (by linarith)).symm.trans (sub_eq_zero.mpr ha))
    · apply Or.inl
      apply constant_on_upper_of_constant_on_left F k a
      intro z hz
      apply sub_eq_zero.mp
      rw [hh z hz, LSeries_congr (g := 0) (fun hn ↦ by
        by_contra hne
        exact h ⟨_, Nat.pos_of_ne_zero hn, hne⟩)]
      simp
  -- Otherwise the first coefficient survives, and the exponential factor grows or decays.
  have hc₀ : c 1 ≠ 0 := hc.trans_ne (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hd))
  obtain ⟨E, hE, hb⟩ := exists_lseries_lower_bound c (ℓ := 1) one_pos hc₀
    (fun j hj hj₁ ↦ by omega) (hs 2 (by norm_num))
  let m := ‖c 1‖ / 2
  let M := ∑' n, ‖LSeries.term c 2 n‖
  have hm : 0 < m := half_pos (norm_pos_iff.mpr hc₀)
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ norm_nonneg _
  have hnorm (z : ℂ) (hz : z.re ≤ 1 - E) :
      Real.exp (l + d * z.re) * m ≤ ‖iteratedDeriv k F.toFun z‖ ∧
        ‖iteratedDeriv k F.toFun z‖ ≤ Real.exp (l + d * z.re) * M := by
    let w := 1 - (starRingEnd ℂ) z
    have hw : E ≤ w.re := by simp [w]; linarith
    have hm' : m ≤ ‖LSeries c w‖ := by simpa [m] using hb w hw
    have hMw := (hs w (by linarith)).norm
    have hM' : ‖LSeries c w‖ ≤ M :=
      (norm_tsum_le_tsum_norm hMw).trans (hMw.tsum_le_tsum (fun j ↦
        LSeries.norm_term_le_of_re_le_re c (by simpa using hE.trans hw) j)
        (hs 2 (by norm_num)).norm)
    rw [he z (by linarith)]
    simp only [norm_mul, F.norm_omega, one_mul, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re, Complex.re_ofReal_mul, Complex.norm_conj]
    exact ⟨mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left hM' (Real.exp_pos _).le⟩
  right
  by_cases ha : a = 0
  · refine ⟨1 - E, 0, fun z _ heq ↦ ?_⟩
    by_contra! hz
    simpa [heq, ha] using (mul_pos (Real.exp_pos _) hm).trans_le (hnorm z hz.le).1
  rcases lt_or_gt_of_ne hd with hd' | hd'
  · let x := (Real.log (‖a‖ / m) - l) / d
    refine ⟨min (1 - E) x, 0, fun z _ heq ↦ ?_⟩
    by_contra! hz
    have hx := (lt_div_iff_of_neg hd').mp (hz.trans_le (min_le_right _ _))
    have hlog : Real.log (‖a‖ / m) < l + d * z.re := by linarith
    have h := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (div_pos (norm_pos_iff.mpr ha) hm), div_lt_iff₀ hm] at h
    have hh := (hnorm z (hz.le.trans (min_le_left _ _))).1
    linarith [show ‖iteratedDeriv k F.toFun z‖ = ‖a‖ by rw [heq]]
  · let x := (Real.log (‖a‖ / (M + 1)) - l) / d
    refine ⟨min (1 - E) x, 0, fun z _ heq ↦ ?_⟩
    by_contra! hz
    have hx := (lt_div_iff₀ hd').mp (hz.trans_le (min_le_right _ _))
    have hlog : l + d * z.re < Real.log (‖a‖ / (M + 1)) := by linarith
    have h := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (div_pos (norm_pos_iff.mpr ha) (by positivity)),
      lt_div_iff₀ (by positivity)] at h
    have hh := (hnorm z (hz.le.trans (min_le_left _ _))).2
    rw [heq] at hh
    nlinarith [Real.exp_pos (l + d * z.re)]

private theorem logDeriv_aPoint_partialFraction_of_leftBound
    (F : SelbergClassFunction) (k : ℕ) (a : ℂ) (σ₁ σ₂ : ℝ)
    (hleft : ∃ L τ : ℝ, ∀ z : ℂ, τ ≤ z.im → iteratedDeriv k F.toFun z = a → L ≤ z.re) :
    ∃ t₀ C : ℝ, ∀ s : ℂ, σ₁ < s.re → s.re < σ₂ → t₀ ≤ s.im →
      iteratedDeriv k F.toFun s ≠ a →
      ‖iteratedDeriv (k + 1) F.toFun s / (iteratedDeriv k F.toFun s - a) -
          ∑ᶠ ρ ∈ {ρ : ℂ | |ρ.im - s.im| ≤ 1 ∧ iteratedDeriv k F.toFun ρ = a},
            (analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - a) ρ : ℂ) / (s - ρ)‖ ≤
        C * Real.log s.im := by
  let f : ℂ → ℂ := fun z ↦ iteratedDeriv k F.toFun z - a
  obtain ⟨L, τ, hL⟩ := hleft
  obtain hzero | ⟨E, ε, hE, -, hε, hanchor, hright⟩ :=
    exists_aPointDifference_anchor F k a (max σ₂ L)
  · exact ⟨1, 0, fun s _ _ ht hs ↦ (hs (hzero s (by linarith))).elim⟩
  have hσ₂ := (le_max_left σ₂ L).trans hE
  have hLE := (le_max_right σ₂ L).trans hE
  let r : ℝ := 4 * (|E - σ₁| + |E - L| + 2)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨A, d, T, hA, hd, hbd⟩ :=
    norm_aPointDifference_le_on_strip F k a (E - 2 * r) (E + 2 * r)
  let B : ℝ := A * (2 : ℝ) ^ d
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow (by norm_num) hd)
  let K : ℝ := |Real.log (B / ε)| + d
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) hd
  refine ⟨max (Real.exp 1) (max (max T 1 + 2 * r + 1) (τ + 1)),
    8 * (K + 1) / r + K / Real.log 2, fun s hs₁ hs₂ ht hne ↦ ?_⟩
  let c : ℂ := ⟨E, s.im⟩
  have hcr : c.re = E := rfl
  have hci : c.im = s.im := rfl
  have htime : max T 1 + 2 * r + 1 ≤ s.im :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hτ : τ + 1 ≤ s.im := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hlog : 1 ≤ Real.log s.im := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans ht)
  have ht₁ : 1 ≤ s.im := by linarith [le_max_right T (1 : ℝ)]
  have hsub (z : ℂ) (hz : z ∈ closedBall c (2 * r)) :
      E - 2 * r ≤ z.re ∧ z.re ≤ E + 2 * r ∧ T ≤ z.im ∧ 0 < z.im ∧
        1 + z.im ≤ 2 * s.im := by
    have hz₀ : ‖z - c‖ ≤ 2 * r := by simpa [dist_eq] using hz
    have hzr : |z.re - E| ≤ 2 * r := by
      simpa only [Complex.sub_re, hcr] using (Complex.abs_re_le_norm _).trans hz₀
    have hzi : |z.im - s.im| ≤ 2 * r := by
      simpa only [Complex.sub_im, hci] using (Complex.abs_im_le_norm _).trans hz₀
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hzr
    obtain ⟨hi₁, hi₂⟩ := abs_le.mp hzi
    refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
    · linarith [le_max_left T (1 : ℝ)]
    · linarith [le_max_right T (1 : ℝ)]
    · linarith [le_max_right T (1 : ℝ)]
  have hf : AnalyticOnNhd ℂ f (closedBall c (2 * r)) :=
    (analyticOnNhd_aPointDifference F k a).mono fun z hz ↦ by
      have hp := (hsub z hz).2.2.2.1
      rintro (rfl : z = 1)
      simp at hp
  have hfc : ε ≤ ‖f c‖ := hanchor _ hcr
  have hb : ∀ z ∈ sphere c (2 * r), ‖f z‖ ≤ B * s.im ^ d := by
    intro z hz
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hsub z (sphere_subset_closedBall hz)
    calc
      ‖f z‖ ≤ A * (1 + z.im) ^ d := hbd z h₁ h₂ h₃
      _ ≤ A * (2 * s.im) ^ d := by gcongr
      _ = B * s.im ^ d := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hM : 1 ≤ B * s.im ^ d :=
    one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow ht₁ hd)
  have hsc : ‖s - c‖ ≤ r / 4 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, hcr, hci, sub_self, abs_zero, add_zero,
      abs_of_nonpos (by linarith)]
    dsimp [r]
    linarith [le_abs_self (E - σ₁), abs_nonneg (E - L)]
  have hw (z : ℂ) (hzi : |z.im - s.im| ≤ 1) (hzf : f z = 0) : z ∈ closedBall c r := by
    have hzl := hL z (by linarith [(abs_le.mp hzi).1]) (sub_eq_zero.mp hzf)
    have hzr : z.re ≤ E := le_of_not_ge fun hz ↦ (hright z hz) hzf
    rw [mem_closedBall, dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, hcr, hci, abs_of_nonpos (by linarith)]
    dsimp [r]
    linarith [le_abs_self (E - L), abs_nonneg (E - σ₁)]
  have hδ := disk_partialFraction_window hr hM hf (norm_pos_iff.mp (hε.trans_le hfc))
    hb hsc (sub_ne_zero.mpr hne) hw
  have hlogM : Real.log (B * s.im ^ d / ‖f c‖) ≤ K * Real.log s.im := by
    calc
      _ ≤ Real.log (B * s.im ^ d / ε) := by
        exact Real.log_le_log (div_pos (zero_lt_one.trans_le hM) (hε.trans_le hfc))
          (div_le_div_of_nonneg_left (by positivity) hε hfc)
      _ = Real.log (B / ε) + d * Real.log s.im := by
        rw [mul_div_right_comm, Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by positivity)]
      _ ≤ K * Real.log s.im := by
        dsimp [K]
        rw [add_mul]
        have hh := mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log (B / ε)))
        linarith [le_abs_self (Real.log (B / ε))]
  have hderiv : logDeriv f s =
      iteratedDeriv (k + 1) F.toFun s / (iteratedDeriv k F.toFun s - a) := by
    rw [logDeriv_apply, iteratedDeriv_succ]
    congr 1
    exact deriv_sub_const a
  rw [← hderiv]
  simp only [f, sub_eq_zero] at hδ
  refine hδ.trans ?_
  rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_right hlogM (Real.log_nonneg (by norm_num)))
  apply div_le_div_of_nonneg_right _ hr.le
  have hh : Real.log (B * s.im ^ d / ‖f c‖) + 1 ≤ (K + 1) * Real.log s.im := by
    rw [add_mul, one_mul]
    exact add_le_add hlogM hlog
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 8)

/-- **Local partial-fraction formula at the a-points of the k-th derivative (Lemma 5).** Let $F$
be a function in the Selberg class, let $k \ge 1$, write $F^{(k)}$ for the $k$-th derivative of
$F$, and let $a \in \mathbb{C}$ and let $\sigma_1$, $\sigma_2$ be real numbers. Then there are real
numbers $t_0$ and $C$ such that for every $s \in \mathbb{C}$ with
$\sigma_1 < \operatorname{Re} s < \sigma_2$, $\operatorname{Im} s \ge t_0$ and $F^{(k)}(s) \ne a$,

$$\left| \frac{F^{(k+1)}(s)}{F^{(k)}(s) - a} - \sum_{\rho} \frac{m(\rho)}{s - \rho} \right|
\le C \log \operatorname{Im} s,$$

where $\rho$ runs over the points with $F^{(k)}(\rho) = a$ and
$|\operatorname{Im} \rho - \operatorname{Im} s| \le 1$, and $m(\rho)$ is the order of the zero of
$F^{(k)} - a$ at $\rho$.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Lemma 5 (`integers-2024-A11-lem-5`). -/
public theorem logDeriv_aPoint_partialFraction
    (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (a : ℂ) (σ₁ σ₂ : ℝ) :
    ∃ t₀ C : ℝ, ∀ s : ℂ, σ₁ < s.re → s.re < σ₂ → t₀ ≤ s.im → iteratedDeriv k F.toFun s ≠ a →
      ‖iteratedDeriv (k + 1) F.toFun s / (iteratedDeriv k F.toFun s - a) -
          ∑ᶠ ρ ∈ {ρ : ℂ | |ρ.im - s.im| ≤ 1 ∧ iteratedDeriv k F.toFun ρ = a},
            (analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - a) ρ : ℂ) / (s - ρ)‖ ≤
        C * Real.log s.im := by
  by_cases hr : F.r = 0
  · let instEmptyFactors : IsEmpty (Fin F.r) := ⟨fun j ↦ by have := j.isLt; omega⟩
    obtain h | h := left_bound_empty_factors F k a
    · exact ⟨1, 0, fun s _ _ ht hs ↦ (hs (h s (by linarith))).elim⟩
    exact logDeriv_aPoint_partialFraction_of_leftBound F k a σ₁ σ₂ h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hd : 0 < ∑ j, F.lam j := Finset.sum_pos (fun j _ ↦ F.lam_pos j)
      ⟨⟨0, Nat.pos_of_ne_zero hr⟩, Finset.mem_univ _⟩
    exact logDeriv_aPoint_partialFraction_of_leftBound F _ a σ₁ σ₂
      (left_bound_pos_degree F n a hd)

end MetaMathlibExt.SelbergClassFunction
