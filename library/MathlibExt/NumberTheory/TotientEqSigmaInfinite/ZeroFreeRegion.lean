/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LocalZeros
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LFunctionBound

/-!
# A zero-free region with at most one exceptional prime modulus

The de la Vallée Poussin zero-free region with the Landau–Page exception is formalized here for
nontrivial characters modulo primes `r ≤ T`, for sufficiently large `T`.
-/

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Filter

open DirichletCharacter Finset Real
open scoped ComplexConjugate

private noncomputable def pt (σ t : ℝ) : ℂ := σ + Complex.I * t

private noncomputable def negLD {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (σ t : ℝ) : ℝ :=
  (-deriv χ.LFunction (pt σ t) / χ.LFunction (pt σ t)).re

private noncomputable def mixed {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ q) : DirichletCharacter ℂ (r * q) :=
  changeLevel (r.dvd_mul_right q) χ * changeLevel (q.dvd_mul_left r) ψ

@[simp] private lemma pt_re (σ t : ℝ) : (pt σ t).re = σ := by simp [pt]

@[simp] private lemma pt_im (σ t : ℝ) : (pt σ t).im = t := by simp [pt]

private theorem mixed_ne_one {r q : ℕ} [NeZero r] (h : r.Coprime q)
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) (ψ : DirichletCharacter ℂ q) : mixed χ ψ ≠ 1 := by
  intro he
  have hf := χ.factorsThrough_gcd ψ⁻¹ (by
    rw [map_inv]
    exact mul_eq_one_iff_eq_inv.mp he)
  rw [h.gcd_eq_one, factorsThrough_one_iff] at hf
  exact hχ hf

private theorem mixed_apply {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ q) (n : ℕ) : mixed χ ψ n = χ n * ψ n := by
  by_cases h : IsUnit (n : ZMod (r * q))
  · have hc {m : ℕ} (hm : m ∣ r * q) (η : DirichletCharacter ℂ m) :
        changeLevel hm η n = η n := by
      simpa only [h.unit_spec, ZMod.cast_natCast hm] using
        (changeLevel_eq_cast_of_dvd η hm h.unit)
    rw [mixed, MulChar.mul_apply, hc, hc]
  · rw [MulChar.map_nonunit _ h, eq_comm]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right] at h
    by_cases hr : IsUnit (n : ZMod r)
    · have hq : ¬IsUnit (n : ZMod q) := fun hq =>
        h ⟨(ZMod.isUnit_iff_coprime ..).mp hr, (ZMod.isUnit_iff_coprime ..).mp hq⟩
      rw [MulChar.map_nonunit _ hq, mul_zero]
    · rw [MulChar.map_nonunit _ hr, zero_mul]

private noncomputable def phase {r : ℕ} (χ : DirichletCharacter ℂ r) (n : ℕ) (t : ℝ) : ℂ :=
  χ n * Complex.exp (-(log n : ℂ) * (Complex.I * t))

private theorem phase_re_ge {r : ℕ} (χ : DirichletCharacter ℂ r) (n : ℕ) (t : ℝ) :
    0 ≤ 1 + (phase χ n t).re := by
  have hl : ‖phase χ n t‖ ≤ 1 := by
    unfold phase
    generalize Real.log (n : ℝ) = a
    simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using χ.norm_le_one n
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hl)).1]

private theorem phase_mul {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ q) (n : ℕ) (t u : ℝ) :
    phase (mixed χ ψ) n (t + u) = phase χ n t * phase ψ n u := by
  simp only [phase, mixed_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem phase_conj {r : ℕ} (χ : DirichletCharacter ℂ r) (n : ℕ) (t : ℝ) :
    phase χ⁻¹ n (-t) = conj (phase χ n t) := by
  rw [phase, phase, map_mul, ← Complex.exp_conj, starRingEnd_apply (χ n), MulChar.star_apply']
  generalize Real.log (n : ℝ) = a
  simp

open ArithmeticFunction in
private theorem hasSum_negLD {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun n : ℕ => (vonMangoldt n / (n : ℝ) ^ σ) * (phase χ n t).re) (negLD χ σ t) := by
  have hs : 1 < (pt σ t).re := by simpa
  have h := (χ.LSeriesSummable_twist_vonMangoldt hs).LSeriesHasSum
  rw [LSeries_twist_vonMangoldt_eq χ hs, ← χ.deriv_LFunction_eq_deriv_LSeries hs,
    ← χ.LFunction_eq_LSeries hs] at h
  unfold LSeriesHasSum at h
  refine (Complex.reCLM.hasSum h).congr_fun ?_
  intro n
  symm
  change (LSeries.term _ (pt σ t) n).re = _
  by_cases hn : n = 0
  · simp [hn, LSeries.term_def]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
  have he : (n : ℂ) ^ (Complex.I * t) = Complex.exp ((Real.log n : ℂ) * (Complex.I * t)) := by
    rw [Complex.cpow_def_of_ne_zero hn', Complex.ofReal_log (by positivity),
      Complex.ofReal_natCast]
  rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, pt, Complex.cpow_add _ _ hn', hp, he]
  rw [← Complex.re_ofReal_mul]
  congr 1
  rw [phase, Complex.ofReal_div, neg_mul, Complex.exp_neg]
  ring

private theorem pair_positive {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t u : ℝ) :
    0 ≤ 2 * (negLD (1 : DirichletCharacter ℂ 1) σ 0 + negLD χ σ t + negLD ψ σ u) +
      negLD (mixed χ ψ) σ (t + u) + negLD (mixed χ ψ⁻¹) σ (t - u) := by
  -- The nonnegative test (1 + Re z)(1 + Re w) couples the two ordinates.
  have h := (((((hasSum_negLD (1 : DirichletCharacter ℂ 1) hσ 0).add (hasSum_negLD χ hσ t)).add
    (hasSum_negLD ψ hσ u)).mul_left 2).add (hasSum_negLD (mixed χ ψ) hσ (t + u))).add
      (hasSum_negLD (mixed χ ψ⁻¹) hσ (t - u))
  apply HasSum.nonneg _ h
  intro n
  have h1 : phase (1 : DirichletCharacter ℂ 1) n 0 = 1 := by
    simp [phase, Subsingleton.eq_one (α := ZMod 1)]
  rw [h1, Complex.one_re, phase_mul, sub_eq_add_neg, phase_mul, phase_conj]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have he : 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hh := mul_nonneg he (mul_nonneg (phase_re_ge χ n t) (phase_re_ge ψ n u))
  linarith only [hh]

private theorem pole_bound : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
    negLD (1 : DirichletCharacter ℂ 1) (1 + d) 0 ≤ d⁻¹ + C := by
  obtain ⟨C, α, hα, hz⟩ := MetaMathlibExt.exists_norm_logDeriv_riemannZeta_le_inv_norm_add
  refine ⟨|C| + 1, α / 2, by positivity, by positivity, ?_⟩
  intro d hd hd'
  have h := hz d 0 hd (by linarith) (by norm_num)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
    Real.norm_of_nonneg hd.le, one_div] at h
  rw [negLD, LFunction_modOne_eq, pt, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_zero, mul_zero, add_zero, neg_div]
  exact (Complex.re_le_norm _).trans
    ((norm_neg _).trans_le (h.trans (by linarith [le_abs_self C])))

private theorem local_growth {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1)
    {K T t : ℝ} (hK : 1 ≤ K * ‖χ.LFunction (pt (9 / 8) t)‖) (hKT : 16 * K ≤ T)
    (hT : 2 ≤ T) (hr : (r : ℝ) ≤ T ^ 2) (ht : |t| ≤ 2 * T)
    (s : ℂ) (hs : s ∈ Metric.closedBall (pt (9 / 8) t) (1 / 2)) :
    ‖χ.LFunction s‖ ≤ T ^ 4 * ‖χ.LFunction (pt (9 / 8) t)‖ := by
  have hT0 : 0 < T := by linarith
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have hre := (Complex.abs_re_le_norm _).trans hs
  rw [Complex.sub_re, pt_re, abs_le] at hre
  have hσ : 1 / 2 ≤ s.re := by linarith
  have hnorm : ‖s‖ ≤ 4 * T := by
    have hc := Complex.norm_le_abs_re_add_abs_im (pt (9 / 8) t)
    rw [pt_re, pt_im, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)] at hc
    linarith [norm_le_norm_sub_add s (pt (9 / 8) t)]
  calc
    _ ≤ ‖s‖ * (2 * r) / s.re := by
      have hs' : 0 < s.re := by linarith
      rw [LFunction_eq_abelContinuation χ hχ hs']
      exact norm_abelContinuation_le _ (norm_abelPartialSum_le χ hχ) hs'
    _ ≤ 4 * T * (2 * T ^ 2) / (1 / 2) := by gcongr
    _ = 16 * T ^ 3 := by ring
    _ ≤ 16 * T ^ 3 * (K * ‖χ.LFunction (pt (9 / 8) t)‖) :=
      le_mul_of_one_le_right (by positivity) hK
    _ = (16 * K) * T ^ 3 * ‖χ.LFunction (pt (9 / 8) t)‖ := by ring
    _ ≤ T * T ^ 3 * ‖χ.LFunction (pt (9 / 8) t)‖ := by gcongr
    _ = _ := by ring

private noncomputable def localSum {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (d t : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ {ρ | ρ ∈ Metric.closedBall (pt (9 / 8) t) (1 / 2 / 2) ∧ χ.LFunction ρ = 0},
    ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) / (pt (1 + d) t - ρ)

-- Every local zero contributes a nonnegative real part. A zero with the same ordinate
-- as the evaluation point and real part at least 1 - d / 4 contributes at least 4 / (5d).
private theorem local_sum_re {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 8) (t : ℝ) :
    0 ≤ (localSum χ d t).re ∧ (∀ β : ℝ, 1 - d / 4 ≤ β → χ.LFunction (pt β t) = 0 →
      4 / (5 * d) ≤ (localSum χ d t).re) := by
  let a := pt (9 / 8) t
  let K := Metric.closedBall a (1 / 2 / 2)
  let Z := {ρ | ρ ∈ K ∧ χ.LFunction ρ = 0}
  have ha : a ∈ K := Metric.mem_closedBall_self (by norm_num)
  have hne : χ.LFunction a ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ)
    (by unfold a; rw [pt_re]; norm_num)
  have han : AnalyticOnNhd ℂ χ.LFunction K := fun z _ =>
    (differentiable_LFunction hχ).analyticAt z
  have hconn : IsPreconnected K := (convex_closedBall _ _).isPreconnected
  have hf : Z.Finite := zeros_closedBall_finite (R := 1 / 2) (by norm_num)
    (fun z _ => (differentiable_LFunction hχ).analyticAt z) hne
  let m (ρ : ℂ) := (analyticOrderAt χ.LFunction ρ).toNat
  let F (ρ : ℂ) := ((m ρ : ℂ) / (pt (1 + d) t - ρ)).re
  have hlt (ρ : ℂ) (hρ : χ.LFunction ρ = 0) : ρ.re < 1 :=
    lt_of_not_ge fun hg => χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hg hρ
  have hpos (ρ : ℂ) (hρ : ρ ∈ hf.toFinset) : 0 ≤ F ρ := by
    have hr := hlt ρ (hf.mem_toFinset.mp hρ).2
    simp only [F, Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div,
      add_zero, Complex.sub_re, pt_re]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Complex.normSq_nonneg _)
  rw [localSum, finsum_mem_eq_finite_toFinset_sum _ hf, Complex.re_sum]
  refine ⟨sum_nonneg hpos, ?_⟩
  intro β hβ hzero
  have hb : β < 1 := by simpa only [pt_re] using hlt _ hzero
  have hmem : pt β t ∈ K := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    unfold a pt
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith
  have hm : 0 < m (pt β t) := by
    apply ENat.toNat_pos (analyticOrderAt_ne_zero.mpr ⟨han _ hmem, hzero⟩)
    intro ht
    have ho := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hmem
      (analyticOrderAt_eq_top.mp ht)
    exact hne (ho ha)
  refine le_trans ?_ (single_le_sum hpos (hf.mem_toFinset.mpr ⟨hmem, hzero⟩))
  unfold F pt
  rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.div_ofReal_re, Complex.natCast_re]
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have hm' : (1 : ℝ) ≤ m (pt β t) := by exact_mod_cast hm
  change 4 * (1 + d - β) ≤ (m (pt β t) : ℝ) * (5 * d)
  nlinarith

private theorem uniform_log_deriv : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ (r : ℕ) [NeZero r], (r : ℝ) ≤ T ^ 2 → ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 →
    ∀ d t : ℝ, 0 < d → d ≤ 1 / 8 → |t| ≤ 2 * T →
      negLD χ (1 + d) t ≤ C * log T ∧
      (∀ β : ℝ, 1 - d / 4 ≤ β → χ.LFunction (pt β t) = 0 →
        negLD χ (1 + d) t ≤ C * log T - 4 / (5 * d)) := by
  obtain ⟨K, -, hc⟩ := centre_lower (show (1 : ℝ) < 9 / 8 by norm_num)
  obtain ⟨C, hC, hlandau⟩ := logDeriv_sub_sum_zeros_le
  refine ⟨8 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (16 * K)] with T hT hKT
  intro r _ hr χ hχ d t hd hd' ht
  let a := pt (9 / 8) t
  let s := pt (1 + d) t
  have ha : χ.LFunction a ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ)
    (by unfold a; rw [pt_re]; norm_num)
  have hs : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ)
    (by simpa only [s, pt_re] using le_add_of_nonneg_right hd.le)
  have hmem : s ∈ Metric.closedBall a (1 / 2 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    unfold s a pt
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith
  have h := hlandau χ.LFunction a (1 / 2) (T ^ 4) (by norm_num)
    (fun z _ => (differentiable_LFunction hχ).analyticAt z) ha
    (local_growth hχ (hc r χ a (pt_re _ _)) hKT hT hr ht) s hmem hs
  change ‖deriv χ.LFunction s / χ.LFunction s - localSum χ d t‖ ≤ _ at h
  have hle := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, abs_le, Real.log_pow] at hle
  have hneg : negLD χ (1 + d) t ≤ 8 * C * log T - (localSum χ d t).re := by
    unfold negLD
    rw [neg_div, Complex.neg_re]
    change -(deriv χ.LFunction s / χ.LFunction s).re ≤ _
    push_cast at hle
    linarith only [hle.1]
  obtain ⟨hn, hz⟩ := local_sum_re hχ hd hd' t
  exact ⟨hneg.trans (sub_le_self _ hn), fun β hβ he =>
    hneg.trans (sub_le_sub_left (hz β hβ he) _)⟩

/-- There is `c > 0` such that for every sufficiently large real `T` there is a natural number
`r₁` with the following property. For every prime `r ≤ T` other than `r₁` and every nontrivial
complex Dirichlet character `χ` modulo `r`, `L(s, χ) ≠ 0` whenever `|im s| ≤ T` and
`re s ≥ 1 - c / log T`. -/
public theorem zeroFreeRegionPrime :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ r₁ : ℕ, ∀ (r : ℕ) [NeZero r], r.Prime → (r : ℝ) ≤ T →
      r ≠ r₁ → ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ s : ℂ, |s.im| ≤ T →
        1 - c / Real.log T ≤ s.re → χ.LFunction s ≠ 0 := by
  obtain ⟨C, hC, hlocal⟩ := uniform_log_deriv
  obtain ⟨P, δ, hP, hδ, hpole⟩ := pole_bound
  let B := 10 * (C + P + 1)
  have hB : 10 ≤ B := by unfold B; linarith
  have hB0 : 0 < B := by linarith
  refine ⟨1 / (4 * B), by positivity, ?_⟩
  filter_upwards [hlocal, eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop δ⁻¹] with T hT hT2 hL hLδ
  have hT0 : 0 < T := by linarith
  have hl : 0 < log T := by linarith
  have hT' : T ≤ T ^ 2 := le_self_pow₀ (by linarith) (by decide)
  let d := (B * log T)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 / 8 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith : 8 ≤ B * log T)
  have hdδ : d ≤ δ := by
    have hh := hLδ.trans (le_mul_of_one_le_left hl.le (by linarith : 1 ≤ B))
    exact (inv_anti₀ (by positivity) hh).trans_eq (inv_inv δ)
  have hc : 1 / (4 * B) / log T = d / 4 := by unfold d; field_simp
  rw [hc]
  by_cases h : ∃ (r : ℕ) (_ : NeZero r), r.Prime ∧ (r : ℝ) ≤ T ∧
      ∃ χ : DirichletCharacter ℂ r, χ ≠ 1 ∧ ∃ z : ℂ, |z.im| ≤ T ∧ 1 - d / 4 ≤ z.re ∧
        χ.LFunction z = 0
  · obtain ⟨r, hr0, hr, hrT, χ, hχ, z, hz, hz', he⟩ := h
    refine ⟨r, ?_⟩
    intro q hq0 hq hqT hne ψ hψ w hw hw' hw0
    have hcop := (Nat.coprime_primes hr hq).mpr (Ne.symm hne)
    have hrt := (hT r (hrT.trans hT') χ hχ d z.im hd hd' (by linarith)).2 z.re hz'
      (by simpa only [pt, mul_comm Complex.I, Complex.re_add_im] using he)
    have hqt := (hT q (hqT.trans hT') ψ hψ d w.im hd hd' (by linarith)).2 w.re hw'
      (by simpa only [pt, mul_comm Complex.I, Complex.re_add_im] using hw0)
    have hprod : ((r * q : ℕ) : ℝ) ≤ T ^ 2 := by
      rw [Nat.cast_mul, sq]
      exact mul_le_mul hrT hqT (by positivity) hT0.le
    have hplus := (hT _ hprod _ (mixed_ne_one hcop hχ ψ) d (z.im + w.im) hd hd'
      ((abs_add_le ..).trans (by linarith))).1
    have hminus := (hT _ hprod _ (mixed_ne_one hcop hχ ψ⁻¹) d (z.im - w.im) hd hd'
      ((abs_sub ..).trans (by linarith))).1
    have hpos := pair_positive χ ψ (show 1 < 1 + d by linarith) z.im w.im
    have hp := hpole d hd hdδ
    have hdiv : 4 / (5 * d) = 4 / 5 * (B * log T) := by
      rw [div_eq_mul_inv, mul_inv, show d⁻¹ = B * log T by simp [d]]
      ring
    rw [hdiv] at hrt hqt
    rw [show d⁻¹ = B * log T by simp [d]] at hp
    unfold B at hrt hqt hp
    linarith only [hpos, hrt, hqt, hplus, hminus, hp, mul_pos hC hl, hl,
      le_mul_of_one_le_right hP.le hL, hP]
  · refine ⟨0, ?_⟩
    intro r hr0 hr hrT _ χ hχ z hz hz' he
    exact h ⟨r, hr0, hr, hrT, χ, hχ, z, hz, hz', he⟩

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
