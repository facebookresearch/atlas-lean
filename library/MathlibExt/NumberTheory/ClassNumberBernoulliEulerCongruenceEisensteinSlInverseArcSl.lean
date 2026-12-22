/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.RingTheory.Binomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassParametrizationHolomorphic
import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceWeierstrassPEisensteinLattice

/-!
# Inversion on the real Eisenstein segment

Let `ArcSl(t)` be the integral of `(1 - s³)^(-2/3)` from `0` to `t`, and let `ϖ = ArcSl(1)`.
For the lattice with periods `ϖ` and `ϖ * exp (2πi/3)`, `Sl` and `ArcSl` are inverse between
`[0, ϖ]` and `[0, 1]`, and the integrated binomial series sums to `ArcSl` throughout `[0, 1]`.

## References

* [Akihiro Goto, *Congruence Relations Connecting Tate–Shafarevich Groups with Bernoulli–Hurwitz
  Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case* (Lemma 6)][Goto2026Eisenstein]
-/

namespace MetaMathlibExt

open Set MeasureTheory

private noncomputable abbrev density (s : ℝ) := (1 - s ^ 3) ^ (-(2 / 3) : ℝ)

private noncomputable abbrev weight (n : ℕ) := Ring.choose ((2 / 3 : ℝ) + n - 1) n

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  rw [weight, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul]
  exact mul_nonneg (by positivity) (ascPochhammer_pos _ _ (by linarith)).le

private lemma weight_eq (n : ℕ) :
    (-1) ^ n * (Ring.choose (-2 / 3 : ℚ) n : ℝ) = weight n := by
  push_cast
  rw [neg_div, Ring.choose_neg]
  simp [weight, Units.smul_def, ← mul_assoc, ← mul_pow]

private lemma density_hasSum {s : ℝ} (hs : s ∈ Ico 0 1) :
    HasSum (fun n : ℕ => weight n * s ^ (3 * n)) (density s) := by
  have hc : s ^ 3 < 1 := pow_lt_one₀ hs.1 hs.2 (by decide)
  have hball : s ^ 3 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq,
      sub_zero, abs_of_nonneg (pow_nonneg hs.1 3)]
    exact hc
  simpa [weight, density, mul_comm, ← pow_mul,
    Real.rpow_neg (sub_nonneg.mpr hc.le), one_div] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2 / 3)).hasSum hball

private lemma integral_density_hasSum {t : ℝ} (ht : t ∈ Icc 0 1)
    (hi : IntervalIntegrable density volume 0 t) :
    HasSum (fun n : ℕ => (-1) ^ n * (Ring.choose (-2 / 3 : ℚ) n : ℝ) *
      t ^ (3 * n + 1) / (3 * n + 1)) (∫ s in 0..t, density s) := by
  let F (n : ℕ) (s : ℝ) := weight n * s ^ (3 * n)
  -- The binomial series is needed only almost everywhere; the integrated series includes `t = 1`.
  have hs : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ uIoc 0 t → HasSum (F · s) (density s) := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with s hne hs
    rw [uIoc_of_le ht.1] at hs
    exact density_hasSum ⟨hs.1.le, lt_of_le_of_ne (hs.2.trans ht.2) hne⟩
  have hi' : IntervalIntegrable (fun s => ∑' n, F n s) volume 0 t := by
    apply hi.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    exact hs.mono fun s h hst => (h hst).tsum_eq.symm
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) F
    (fun n => (show Continuous (F n) from
      continuous_const.mul (continuous_id.pow _)).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact (Real.norm_of_nonneg (mul_nonneg (weight_nonneg n) (pow_nonneg hs.1.le _))).le)
    (hs.mono fun s h hst => (h hst).summable) hi' hs
  simp_rw [weight_eq]
  simpa [F, intervalIntegral.integral_const_mul, mul_div_assoc] using h

private lemma inside_period_notMem (L : PeriodPair) {p x : ℝ} (h₁ : L.ω₁ = p)
    (hx : x ∈ Ioo 0 p) : (x : ℂ) ∉ L.lattice := by
  intro hxL
  obtain ⟨m, hm⟩ := L.mem_lattice_iff_repr.mp hxL 0
  have hp := hx.1.trans hx.2
  have hscale : (x / p) • L.basis 0 = (x : ℂ) := by
    rw [L.basis_zero, h₁, Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hp.ne']
  rw [← hscale, map_smul, L.basis.repr_self] at hm
  have he : x / p = (m : ℝ) := by simpa using hm
  have h₀ : 0 < m := by exact_mod_cast he ▸ div_pos hx.1 hp
  have h₁' : m < 1 := by exact_mod_cast he ▸ (div_lt_one hp).2 hx.2
  omega

private lemma zero_g₂_of_values (L : PeriodPair) {a b : ℂ} (ha : a ∉ L.lattice)
    (hb : b ∉ L.lattice) (hₐ : L.weierstrassP a = 3) (hᵦ : L.weierstrassP b = 0)
    (hsq : ∀ z ∉ L.lattice, L.derivWeierstrassP z ^ 2 = 4 * L.weierstrassP z ^ 3 - 27) :
    L.g₂ = 0 := by
  have H (z : ℂ) (hz : z ∉ L.lattice) : L.g₂ * L.weierstrassP z + L.g₃ = 27 := by
    linear_combination L.derivWeierstrassP_sq z hz - hsq z hz
  have A := H a ha
  have B := H b hb
  rw [hₐ] at A
  rw [hᵦ] at B
  linear_combination (A - B) / 3

private noncomputable abbrev realSl (f d : ℝ → ℝ) (x : ℝ) := 6 * f x / (9 - d x)

private noncomputable abbrev realCl (d : ℝ → ℝ) (x : ℝ) := (-9 - d x) / (9 - d x)

private lemma realSl_deriv {f d : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f (d x) x)
    (hd : HasDerivAt d (6 * f x ^ 2) x) (hsq : d x ^ 2 = 4 * f x ^ 3 - 27)
    (hne : 9 - d x ≠ 0) : HasDerivAt (realSl f d) (3 * realCl d x ^ 2) x := by
  convert (hf.const_mul 6).div ((hasDerivAt_const x 9).sub hd) hne using 1
  dsimp [realCl]
  rw [div_pow, ← mul_div_assoc, div_left_inj₀ (pow_ne_zero _ hne)]
  linear_combination 9 * hsq

private lemma realSl_cube {f d : ℝ → ℝ} {x : ℝ} (hsq : d x ^ 2 = 4 * f x ^ 3 - 27)
    (hne : 9 - d x ≠ 0) : 1 - realSl f d x ^ 3 = realCl d x ^ 3 := by
  dsimp [realSl, realCl]
  rw [div_pow, div_pow, sub_div' (pow_ne_zero 3 hne), div_left_inj₀ (pow_ne_zero _ hne)]
  linear_combination 54 * hsq

private lemma density_mul_realSl_deriv {f d : ℝ → ℝ} {x : ℝ} (hsq : d x ^ 2 = 4 * f x ^ 3 - 27)
    (hd : d x < -9) : density (realSl f d x) * (3 * realCl d x ^ 2) = 3 := by
  have hpos : 0 < realCl d x := div_pos (by linarith) (by linarith)
  rw [density, realSl_cube hsq (by linarith), ← Real.rpow_natCast (realCl d x) 3,
    ← Real.rpow_mul hpos.le, show ((3 : ℕ) : ℝ) * -(2 / 3) = -2 by norm_num,
    Real.rpow_neg hpos.le, Real.rpow_two, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'),
    mul_one]

private lemma tail_substitution {b a : ℝ} {f d : ℝ → ℝ} (hba : b ≤ a)
    (hS : ∀ x ∈ Icc b a, HasDerivAt (realSl f d) (3 * realCl d x ^ 2) x)
    (hsq : ∀ x ∈ Ioo b a, d x ^ 2 = 4 * f x ^ 3 - 27)
    (hd : ∀ x ∈ Ioo b a, d x < -9) (hSa : realSl f d a = 1) :
    (∫ s in realSl f d b..1, density s) = 3 * (a - b) := by
  -- Integrate toward the known third-period value, without differentiating through the pole.
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := b) (b := a) (g := density) (f := realSl f d) (f' := fun x => 3 * realCl d x ^ 2)
    (by rw [uIcc_of_le hba]; exact fun x hx => (hS x hx).continuousAt.continuousWithinAt)
    (by rw [min_eq_left hba, max_eq_right hba]; exact fun x hx => hS x (Ioo_subset_Icc_self hx))
    (fun _ _ => by positivity)
  simp only [Function.comp_apply] at hsub
  rw [hSa, intervalIntegral.integral_congr_Ioo_of_le hba (g := fun _ => (3 : ℝ))
    (fun x hx => density_mul_realSl_deriv (hsq x hx) (hd x hx))] at hsub
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hsub.symm

private lemma realSl_on_segment {b a : ℝ} {f d : ℝ → ℝ} (hba : b ≤ a)
    (hf : ∀ x ∈ Icc b a, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc b a, HasDerivAt d (6 * f x ^ 2) x)
    (hsq : ∀ x ∈ Icc b a, d x ^ 2 = 4 * f x ^ 3 - 27) (hfa : f a = 3) (hda : d a = -9) :
    realSl f d b ∈ Icc 0 1 ∧ (∫ s in realSl f d b..1, density s) = 3 * (a - b) := by
  have hpos (x : ℝ) (hx : x ∈ Icc b a) : 0 < f x := by
    apply (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
    simpa using (show 0 < f x ^ 3 by nlinarith [hsq x hx, sq_nonneg (d x)])
  have hinc : StrictMonoOn d (Icc b a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc b a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
    exact mul_pos (by norm_num) (pow_pos (hpos x (Ioo_subset_Icc_self hx)) 2)
  have hle (x : ℝ) (hx : x ∈ Icc b a) : d x ≤ -9 :=
    hda ▸ hinc.monotoneOn hx (right_mem_Icc.mpr hba) hx.2
  have hSb := left_mem_Icc.mpr hba
  have hb' := hle b hSb
  constructor
  · refine ⟨div_nonneg (by linarith [hpos b hSb]) (by linarith), ?_⟩
    have hq : 0 ≤ realCl d b := div_nonneg (by linarith) (by linarith)
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) zero_le_one
    linarith [realSl_cube (hsq b hSb) (by linarith), pow_nonneg hq 3, (one_pow 3 : (1 : ℝ) ^ 3 = 1)]
  · exact tail_substitution hba
      (fun x hx => realSl_deriv (hf x hx) (hd x hx) (hsq x hx) (by linarith [hle x hx]))
      (fun x hx => hsq x (Ioo_subset_Icc_self hx))
      (fun x hx => hda ▸ hinc (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hba) hx.2)
      (by norm_num [realSl, hfa, hda])

private lemma real_period_tail (L : PeriodPair) {p b : ℝ}
    (hp : p = ∫ s in (0 : ℝ)..1, density s) (h₁ : L.ω₁ = p)
    (h₂ : L.ω₂ = p * Complex.exp (2 * Real.pi * Complex.I / 3)) (hb : b ∈ Ioc 0 (p / 3)) :
    ∃ s ∈ Icc (0 : ℝ) 1, 6 * L.weierstrassP (-(b : ℂ)) / (9 + L.derivWeierstrassP (-(b : ℂ))) = s ∧
      (∫ u in s..1, density u) = 3 * (p / 3 - b) := by
  obtain ⟨H, hP, hP₀, hD, hD₀⟩ := weierstrassP_eisenstein_lattice L p hp h₁ h₂
  let a := p / 3
  let f (x : ℝ) := (L.weierstrassP x).re
  let d (x : ℝ) := (L.derivWeierstrassP x).re
  have hba : b ≤ a := hb.2
  have hL (x : ℝ) (hx : x ∈ Icc b a) : (x : ℂ) ∉ L.lattice :=
    inside_period_notMem L h₁ ⟨hb.1.trans_le hx.1, by dsimp [a] at hx; linarith [hx.2, hb.1, hb.2]⟩
  have hre (x : ℝ) (hx : x ∈ Icc b a) : (f x : ℂ) = L.weierstrassP x ∧
      (d x : ℂ) = L.derivWeierstrassP x := by
    obtain ⟨_, _, _, _, h, h', _⟩ := H x (hL x hx)
    exact ⟨Complex.conj_eq_iff_re.mp (by simpa using h.symm),
      Complex.conj_eq_iff_re.mp (by simpa using h'.symm)⟩
  have ha : (a : ℂ) = (p : ℂ) / 3 := by simp [a]
  have hA : (p : ℂ) / 3 ∉ L.lattice := ha ▸ hL a (right_mem_Icc.mpr hba)
  have hg₂ : L.g₂ = 0 := by
    refine zero_g₂_of_values L hA ?_ hP hP₀ (fun z hz => (H z hz).2.2.2.2.2.2)
    intro hz
    have he := L.derivWeierstrassP_coe ⟨_, hz⟩
    change L.derivWeierstrassP _ = 0 at he
    rw [hD₀] at he
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity)))
      Complex.I_ne_zero) he
  have hF (x : ℝ) (hx : x ∈ Icc b a) : HasDerivAt f (d x) x :=
    (L.hasDerivAt_weierstrassP (hL x hx)).real_of_complex
  have hD' (x : ℝ) (hx : x ∈ Icc b a) : HasDerivAt d (6 * f x ^ 2) x := by
    have h := (L.analyticOnNhd_derivWeierstrassP _ (hL x hx)).differentiableAt.hasDerivAt
    rw [L.deriv_derivWeierstrassP (hL x hx), hg₂, zero_div, sub_zero, ← (hre x hx).1] at h
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.ofReal_re] using h.real_of_complex
  have hsq (x : ℝ) (hx : x ∈ Icc b a) : d x ^ 2 = 4 * f x ^ 3 - 27 := by
    have h := (H x (hL x hx)).2.2.2.2.2.2
    rw [← (hre x hx).1, ← (hre x hx).2] at h
    exact_mod_cast h
  have hfa : f a = 3 := by simp [f, ha, hP]
  have hda : d a = -9 := by simp [d, ha, hD]
  obtain ⟨hm, hint⟩ := realSl_on_segment hba hF hD' hsq hfa hda
  refine ⟨realSl f d b, hm, ?_, hint⟩
  rw [L.weierstrassP_neg, L.derivWeierstrassP_neg, ← (hre b (left_mem_Icc.mpr hba)).1,
    ← (hre b (left_mem_Icc.mpr hba)).2]
  simp [realSl, sub_eq_add_neg]

private lemma integrable_segment (hi : IntervalIntegrable density volume 0 1) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : IntervalIntegrable density volume a b := by
  apply hi.mono_set
  rw [uIcc_of_le zero_le_one]
  exact Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)

private lemma integral_density_strictMono (hi : IntervalIntegrable density volume 0 1) :
    StrictMonoOn (fun t : ℝ => ∫ s in 0..t, density s) (Icc 0 1) := by
  intro a ha b hb hab
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h := intervalIntegral.integral_add_adjacent_intervals (integrable_segment hi h₀ ha)
    (integrable_segment hi ha hb)
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (integrable_segment hi ha hb)
    (fun x hx => Real.rpow_pos_of_pos (sub_pos.mpr (pow_lt_one₀ (ha.1.trans hx.1.le)
      (hx.2.trans_le hb.2) (by decide : 3 ≠ 0))) _) hab
  dsimp only
  linarith

/-- **$\mathrm{Sl}$ and $\mathrm{ArcSl}$ are inverse on the real segment.** Let
$\rho = e^{2\pi i/3}$, let $\varpi_1 = \int_0^1 (1 - t^3)^{-2/3}\,dt$, let $\wp$ be the
Weierstrass function of the lattice spanned by $\varpi_1$ and $\varpi_1\rho$, and put
$\varphi(u) = 6\wp(\varpi_1 u)/(9 + \wp'(\varpi_1 u))$. For real $x$ put
$\mathrm{Sl}(x) = \varphi(x/(-3\varpi_1))$, and for real $t$ put
$\mathrm{ArcSl}(t) = \int_0^t (1 - s^3)^{-2/3}\,ds$, so that $\varpi_1 = \mathrm{ArcSl}(1)$. Then:
for every $t \in [0, 1]$ the series $\sum_{n \ge 0} (-1)^n \binom{-2/3}{n} t^{3n+1}/(3n+1)$ has
sum $\mathrm{ArcSl}(t)$, where $\binom{-2/3}{n}$ is the generalized binomial coefficient; for
every $x \in [0, \varpi_1]$, $\mathrm{Sl}(x)$ is a real number $s \in [0, 1]$ with
$\mathrm{ArcSl}(s) = x$; and for every $t \in [0, 1]$, $\mathrm{ArcSl}(t) \in [0, \varpi_1]$ and
$\mathrm{Sl}(\mathrm{ArcSl}(t)) = t$.

At $x = 0$, where $\wp$ has a pole, the values $\wp(0)$ and $\wp'(0)$ are taken to be $0$, so
$\mathrm{Sl}(0) = 0$.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 6 (`integers-2026-A112-lem-6`). -/
public theorem eisensteinSl_inverse_arcSl (L : PeriodPair) (ϖ : ℝ)
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * Complex.exp (2 * Real.pi * Complex.I / 3)) :
    let arcSl : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (1 - s ^ 3) ^ (-(2 / 3) : ℝ)
    let sl : ℝ → ℂ := fun x =>
      6 * L.weierstrassP (ϖ * (x / (-3 * ϖ))) / (9 + L.derivWeierstrassP (ϖ * (x / (-3 * ϖ))))
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n : ℕ =>
      (-1) ^ n * (Ring.choose (-2 / 3 : ℚ) n : ℝ) * t ^ (3 * n + 1) / (3 * n + 1)) (arcSl t)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) ϖ, ∃ s ∈ Set.Icc (0 : ℝ) 1, sl x = s ∧ arcSl s = x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, arcSl t ∈ Set.Icc (0 : ℝ) ϖ ∧ sl (arcSl t) = t) := by
  intro arcSl sl
  have hp : 0 < ϖ := by
    rw [hϖ, eisensteinRealPeriod_eq_beta_gamma.2.1]
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    positivity
  have hi : IntervalIntegrable density volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (hϖ ▸ hp.ne')
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have leftInv (x : ℝ) (hx : x ∈ Icc 0 ϖ) : ∃ s ∈ Icc (0 : ℝ) 1, sl x = s ∧ arcSl s = x := by
    rcases hx.1.eq_or_lt with h | h
    · subst x
      exact ⟨0, h₀, by simp [sl], by simp [arcSl]⟩
    obtain ⟨s, hs, he, hint⟩ := real_period_tail L hϖ hω₁ hω₂ (b := x / 3)
      ⟨by positivity, by linarith [hx.2]⟩
    refine ⟨s, hs, ?_, ?_⟩
    · have hp' : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      have hz : (ϖ : ℂ) * (x / (-3 * (ϖ : ℂ))) = -((x / 3 : ℝ) : ℂ) := by
        push_cast
        field_simp
      simpa only [sl, hz] using he
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
          (integrable_segment hi h₀ hs) (integrable_segment hi hs h₁)
      change (∫ u in 0..s, density u) = x
      change ϖ = ∫ u in 0..1, density u at hϖ
      linarith
  refine ⟨fun t ht => integral_density_hasSum ht (integrable_segment hi h₀ ht), leftInv, ?_⟩
  intro t ht
  have hm : StrictMonoOn arcSl (Icc 0 1) := integral_density_strictMono hi
  have ht' : arcSl t ∈ Icc 0 ϖ := by
    have lo := hm.monotoneOn h₀ ht ht.1
    have up := hm.monotoneOn ht h₁ ht.2
    exact ⟨by simpa [arcSl] using lo, hϖ ▸ up⟩
  obtain ⟨s, hs, he, he'⟩ := leftInv (arcSl t) ht'
  exact ⟨ht', he.trans (congrArg Complex.ofReal (hm.injOn hs ht he'))⟩

end MetaMathlibExt
