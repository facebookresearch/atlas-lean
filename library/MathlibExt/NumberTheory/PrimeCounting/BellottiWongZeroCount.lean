/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.Analysis.Calculus.EulerMaclaurinFormula
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import MathlibExt.NumberTheory.LSeries.RiemannXi

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

/-!
## Bellotti–Wong zero-counting bound

`N(T)`, the number of nontrivial zeta zeros `ρ = β + iγ` with
`0 < γ ≤ T` counted with multiplicity, satisfies the first explicit
upper bound of Theorem 1.1. The count sums
`meromorphicOrderAt` over the finite zero set in the strip box;
only an upper bound is filed since the ladders need `N(T)` from above.

Source: Lorenzo Bellotti and Kyle Wong, *Improved estimates for the
argument and zero-counting function of the Riemann zeta-function*
(with appendix by Andrew Fiori), arXiv:2412.15470v2 (accepted by
Math. Comp.), Theorem 1.1, <https://arxiv.org/html/2412.15470v2>.
-/

/-- **Zero-counting function of the Riemann zeta function.** For a real number $T$, $N(T)$ is
the number of zeros $\rho = \beta + i\gamma$ of the Riemann zeta function with $0 < \beta < 1$
and $0 < \gamma \le T$, each counted with its multiplicity as a zero. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  have hfin : (riemannZetaZeros ∩ {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T}).Finite := by
    have hsub : (riemannZetaZeros ∩ {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T})
        ⊆ Metric.closedBall 0 (|T| + 2) ∩ riemannZetaZeros := by
      intro ρ h
      obtain ⟨hmem, hre0, hre1, him0, himT⟩ := h
      refine ⟨?_, hmem⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre : |ρ.re| < 1 := abs_lt.mpr ⟨by linarith, hre1⟩
      have him : |ρ.im| ≤ |T| :=
        abs_le.mpr ⟨by linarith [abs_nonneg T], le_trans himT (le_abs_self T)⟩
      have h1 : ρ.re ^ 2 ≤ 1 := by nlinarith [hre0, hre1]
      have h2 : ρ.im ^ 2 ≤ T ^ 2 := sq_le_sq.mpr him
      have hnorm : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have h3 : ‖ρ‖ ^ 2 ≤ (|T| + 2) ^ 2 := by
        rw [hnorm]
        nlinarith [h1, h2, sq_abs T, abs_nonneg T]
      have h4 := sq_le_sq.mp h3
      rwa [abs_of_nonneg (norm_nonneg ρ), abs_of_nonneg (by positivity : (0 : ℝ) ≤ |T| + 2)] at h4
    exact (isCompact_closedBall 0 _).inter_riemannZetaZeros_finite.subset hsub
  Finset.sum hfin.toFinset
    (fun ρ => (WithTop.untopD 0 (meromorphicOrderAt riemannZeta ρ)).toNat)

open Complex Set Filter Topology ComplexConjugate MeasureTheory
open scoped Real

/-! ### The zero count and contour integrals -/

/-- Integral of `F` along the path from `2` to `2 + iT`, then to `1/2 + iT`. -/
private noncomputable def pathIntegral (F : ℂ → ℂ) (T : ℝ) : ℂ :=
  I * (∫ t in (0 : ℝ)..T, F (2 + t * I)) - ∫ σ in (1 / 2 : ℝ)..2, F (σ + T * I)

/-- Counterclockwise integral of `F` over the boundary of the rectangle with corners `z`, `w`. -/
private noncomputable def rectIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  ((∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I))) +
    (I * (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) - I * ∫ y : ℝ in z.im..w.im, F (z.re + y * I))

/-- No zero of `ζ` in the open critical strip has imaginary part `T`. -/
private def NotOrdinate (T : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T

/-- The right-hand side of the first Bellotti–Wong bound. -/
private noncomputable def bwBound (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))
    + 0.10076 * Real.log T + 0.24460 * Real.log (Real.log T) + 8.08344

/-! #### Helpers -/

/-- For `0 < re s < 1`, `ξ(s) = 0` exactly when `ζ(s) = 0`. -/
private theorem riemannXi_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    RiemannXi.riemannXi s = 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
  rw [RiemannXi.riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0,
    mul_eq_zero, div_eq_zero_iff]
  simp [hs0, sub_ne_zero.mpr hs1, hG]

/-- The zeros counted by `N(T)` form a finite set. -/
private theorem zetaZeroSet_finite (T : ℝ) :
    (riemannZetaZeros ∩ {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T}).Finite :=
  ((isCompact_Icc.reProdIm isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc 0 T)).inter_riemannZetaZeros_finite).subset
    fun _ ⟨hρ, h0, h1, hpos, hle⟩ => ⟨⟨⟨h0.le, h1.le⟩, ⟨hpos.le, hle⟩⟩, hρ⟩

/-- `N(T)` as a finite sum over its zero set. -/
private theorem zetaZeroCount_eq_finsum (T : ℝ) :
    zetaZeroCount T =
      ∑ᶠ ρ ∈ riemannZetaZeros ∩ {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T},
        (WithTop.untopD 0 (meromorphicOrderAt riemannZeta ρ)).toNat := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (zetaZeroSet_finite T)]
  rfl

/-- `ζ` is analytic away from its pole. -/
private theorem analyticAt_riemannZeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  Complex.analyticAt_iff_eventually_differentiableAt.2 <|
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hs)
      fun _ hx => differentiableAt_riemannZeta hx

/-- `Γℝ` is analytic on the right half-plane. -/
private theorem analyticAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv.analyticAt s).inv
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have heq : (fun s ↦ (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ := by
    ext x
    simp
  rwa [heq] at h

/-- On the open critical strip, `ξ` and `ζ` vanish to the same order. -/
private theorem analyticOrderAt_riemannXi {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt RiemannXi.riemannXi ρ = analyticOrderAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
  have hev : RiemannXi.riemannXi =ᶠ[𝓝 ρ]
      (fun s : ℂ => s * (s - 1) / 2 * Gammaℝ s) * riemannZeta := by
    have hU : {s : ℂ | 0 < s.re ∧ s.re < 1} ∈ 𝓝 ρ :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨h0, h1⟩
    filter_upwards [hU] with s hs
    obtain ⟨hs0', hs1'⟩ := hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs0'
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs1'
    have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0'
    simp only [Pi.mul_apply]
    rw [RiemannXi.riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0]
    field_simp
  have hha : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) / 2 * Gammaℝ s) ρ := by
    have : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) / 2) ρ := by fun_prop
    exact this.mul (analyticAt_Gammaℝ h0)
  have hh0 : (fun s : ℂ => s * (s - 1) / 2 * Gammaℝ s) ρ ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) two_ne_zero)
      (Gammaℝ_ne_zero_of_re_pos h0)
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hha (analyticAt_riemannZeta hρ1),
    (analyticOrderAt_eq_zero (f := fun s : ℂ => s * (s - 1) / 2 * Gammaℝ s) (z₀ := ρ)).mpr
      (Or.inr hh0), zero_add]

/-- The multiplicity used by `N(T)` is the analytic order of `ζ`. -/
private theorem untopD_meromorphicOrderAt_riemannZeta {ρ : ℂ} (hρ : ρ ≠ 1) :
    (WithTop.untopD 0 (meromorphicOrderAt riemannZeta ρ)).toNat =
      (analyticOrderAt riemannZeta ρ).toNat := by
  rw [(analyticAt_riemannZeta hρ).meromorphicOrderAt_eq]
  induction analyticOrderAt riemannZeta ρ using ENat.recTopCoe with
  | top => simp
  | coe n => rw [ENat.map_natCast, WithTop.untopD_coe]; simp

/-- Conjugating the variable and the value preserves analyticity. -/
private theorem analyticAt_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => conj (g (conj w))) (conj z) := by
  have htend : Tendsto (starRingEnd ℂ) (𝓝 (conj z)) (𝓝 z) := by
    simpa using Complex.continuous_conj.tendsto (conj z)
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  filter_upwards [htend.eventually hg] with w hw
  exact differentiableAt_conj_conj_iff.2 hw

/-- A function with `f (conj s) = conj (f s)` has the same order at `z` and at `conj z`. -/
private theorem analyticOrderAt_conj {f : ℂ → ℂ} (hsym : ∀ s, f (conj s) = conj (f s)) {z : ℂ}
    (hz : AnalyticAt ℂ f z) : analyticOrderAt f (conj z) = analyticOrderAt f z := by
  have htend : Tendsto (starRingEnd ℂ) (𝓝 (conj z)) (𝓝 z) := by
    simpa using Complex.continuous_conj.tendsto (conj z)
  have hfw : ∀ w, f w = conj (f (conj w)) := fun w => by rw [← hsym (conj w), conj_conj]
  have hz' : AnalyticAt ℂ f (conj z) := by
    have h := analyticAt_conj_comp hz
    have heq : (fun w => conj (f (conj w))) = f := funext fun w => (hfw w).symm
    rwa [heq] at h
  induction h : analyticOrderAt f z using ENat.recTopCoe with
  | top =>
    rw [analyticOrderAt_eq_top] at h ⊢
    filter_upwards [htend.eventually h] with w hw
    rw [hfw w, hw, map_zero]
  | coe n =>
    obtain ⟨g, hg, hg0, hfg⟩ := hz.analyticOrderAt_eq_natCast.1 h
    refine hz'.analyticOrderAt_eq_natCast.2 ⟨fun w => conj (g (conj w)), analyticAt_conj_comp hg,
      by simpa using hg0, ?_⟩
    filter_upwards [htend.eventually hfg] with w hw
    rw [hfw w, hw]
    simp [map_sub, map_pow]

/-- Complex conjugation commutes with interval integrals. -/
private theorem intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) :=
  Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm f

/-- `ξ` commutes with complex conjugation. -/
private theorem riemannXi_conj (s : ℂ) :
    RiemannXi.riemannXi (conj s) = conj (RiemannXi.riemannXi s) := by
  by_cases h0 : s = 0
  · subst h0
    simp [RiemannXi.riemannXi, map_ofNat]
  by_cases h1 : s = 1
  · subst h1
    simp [RiemannXi.riemannXi, map_ofNat]
  have h0' : conj s ≠ 0 := by simpa using h0
  have h1' : conj s ≠ 1 := by
    intro h
    apply h1
    simpa using congrArg conj h
  rw [RiemannXi.riemannXi_eq_mul_completedRiemannZeta h0' h1',
    RiemannXi.riemannXi_eq_mul_completedRiemannZeta h0 h1, completedRiemannZeta_conj]
  simp [map_mul, map_sub, map_div₀, map_ofNat]

/-- `ξ'/ξ` is odd about `1/2`. -/
private theorem logDeriv_riemannXi_one_sub (s : ℂ) :
    logDeriv RiemannXi.riemannXi (1 - s) = -logDeriv RiemannXi.riemannXi s := by
  have hfun : (fun x => RiemannXi.riemannXi (1 - x)) = RiemannXi.riemannXi :=
    funext RiemannXi.riemannXi_one_sub
  have hd : deriv RiemannXi.riemannXi s = -deriv RiemannXi.riemannXi (1 - s) := by
    rw [← deriv_comp_const_sub, hfun]
  rw [logDeriv_apply, logDeriv_apply, RiemannXi.riemannXi_one_sub, hd, neg_div, neg_neg]

/-- `ξ'/ξ` commutes with complex conjugation. -/
private theorem logDeriv_riemannXi_conj (s : ℂ) :
    logDeriv RiemannXi.riemannXi (conj s) = conj (logDeriv RiemannXi.riemannXi s) := by
  have hfun : (conj ∘ RiemannXi.riemannXi ∘ conj) = RiemannXi.riemannXi := by
    funext x
    simp [Function.comp, riemannXi_conj]
  have hd : deriv RiemannXi.riemannXi (conj s) = conj (deriv RiemannXi.riemannXi s) := by
    have h := congrFun (deriv_conj_conj (f := RiemannXi.riemannXi)) (conj s)
    rw [hfun] at h
    simpa using h
  rw [logDeriv_apply, logDeriv_apply, hd, riemannXi_conj, map_div₀]

/-- `ξ'/ξ` is continuous wherever `ξ` does not vanish. -/
private theorem continuousAt_logDeriv_riemannXi {s : ℂ} (hs : RiemannXi.riemannXi s ≠ 0) :
    ContinuousAt (logDeriv RiemannXi.riemannXi) s := by
  have h : logDeriv RiemannXi.riemannXi =
      fun x => deriv RiemannXi.riemannXi x / RiemannXi.riemannXi x :=
    funext fun x => logDeriv_apply _ _
  rw [h]
  exact (RiemannXi.differentiable_riemannXi.deriv.continuous.continuousAt).div
    RiemannXi.differentiable_riemannXi.continuous.continuousAt hs

/-- `ξ'/ξ` is integrable along a continuous path avoiding the zeros of `ξ`. -/
private theorem intervalIntegrable_logDeriv_riemannXi {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ}
    (hne : ∀ t ∈ uIcc a b, RiemannXi.riemannXi (γ t) ≠ 0) :
    IntervalIntegrable (fun t => logDeriv RiemannXi.riemannXi (γ t)) volume a b :=
  ContinuousOn.intervalIntegrable fun t ht =>
    ((continuousAt_logDeriv_riemannXi (hne t ht)).comp hγ.continuousAt).continuousWithinAt

/-- `ξ` does not vanish off the open critical strip. -/
private theorem riemannXi_ne_zero_of_re {s : ℂ} (hs : s.re ≤ 0 ∨ 1 ≤ s.re) :
    RiemannXi.riemannXi s ≠ 0 := by
  intro hξ
  obtain ⟨h0, h1⟩ := RiemannXi.riemannXi_mem_strip hξ
  rcases hs with h | h <;> linarith

/-- `ξ` does not vanish at height `±T` when `T` is not an ordinate. -/
private theorem riemannXi_ne_zero_of_im {T : ℝ} (hT' : NotOrdinate T) {s : ℂ}
    (hs : s.im = T ∨ s.im = -T) : RiemannXi.riemannXi s ≠ 0 := by
  intro hξ
  obtain ⟨h0, h1⟩ := RiemannXi.riemannXi_mem_strip hξ
  have hζ : riemannZeta s = 0 := (riemannXi_eq_zero_iff h0 h1).mp hξ
  rcases hs with h | h
  · exact hT' s hζ h0 h1 h
  · refine hT' (conj s) (by rw [riemannZeta_conj, hζ, map_zero]) (by simpa using h0)
      (by simpa using h1) ?_
    simp [h]

/-- A logarithmic derivative is continuous where the function is analytic and nonzero. -/
private theorem continuousAt_logDeriv {g : ℂ → ℂ} {s : ℂ} (hg : AnalyticAt ℂ g s)
    (hgs : g s ≠ 0) : ContinuousAt (logDeriv g) s := by
  have h : logDeriv g = fun x => deriv g x / g x := funext fun x => logDeriv_apply _ _
  rw [h]
  exact hg.deriv.continuousAt.div hg.continuousAt hgs

/-- `F` is integrable along both segments of the path. -/
private def PathIntegrable (F : ℂ → ℂ) (T : ℝ) : Prop :=
  IntervalIntegrable (fun t : ℝ => F (2 + t * I)) volume 0 T ∧
    IntervalIntegrable (fun σ : ℝ => F (σ + T * I)) volume (1 / 2) 2

private theorem pathIntegrable_of_continuousAt {F : ℂ → ℂ} {T : ℝ}
    (h1 : ∀ t ∈ uIcc (0 : ℝ) T, ContinuousAt F (2 + t * I))
    (h2 : ∀ σ ∈ uIcc (1 / 2 : ℝ) 2, ContinuousAt F (σ + T * I)) : PathIntegrable F T :=
  ⟨ContinuousOn.intervalIntegrable fun t ht =>
      ((h1 t ht).comp (f := fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) (x := t)
        (by fun_prop : Continuous fun t : ℝ => (2 : ℂ) + (t : ℂ) * I).continuousAt
        ).continuousWithinAt,
    ContinuousOn.intervalIntegrable fun σ hσ =>
      ((h2 σ hσ).comp (f := fun σ : ℝ => (σ : ℂ) + T * I) (x := σ)
        (by fun_prop : Continuous fun σ : ℝ => (σ : ℂ) + T * I).continuousAt
        ).continuousWithinAt⟩

private theorem PathIntegrable.add {F G : ℂ → ℂ} {T : ℝ} (hF : PathIntegrable F T)
    (hG : PathIntegrable G T) : PathIntegrable (fun s => F s + G s) T :=
  ⟨hF.1.add hG.1, hF.2.add hG.2⟩

private theorem pathIntegral_add {F G : ℂ → ℂ} {T : ℝ} (hF : PathIntegrable F T)
    (hG : PathIntegrable G T) :
    pathIntegral (fun s => F s + G s) T = pathIntegral F T + pathIntegral G T := by
  unfold pathIntegral
  rw [intervalIntegral.integral_add hF.1 hG.1, intervalIntegral.integral_add hF.2 hG.2]
  ring

private theorem pathIntegral_congr {F G : ℂ → ℂ} {T : ℝ}
    (h1 : ∀ t ∈ uIcc (0 : ℝ) T, F (2 + t * I) = G (2 + t * I))
    (h2 : ∀ σ ∈ uIcc (1 / 2 : ℝ) 2, F (σ + T * I) = G (σ + T * I)) :
    pathIntegral F T = pathIntegral G T := by
  unfold pathIntegral
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2]

/-- `ξ'/ξ = 1/s + 1/(s - 1) + Γℝ'/Γℝ + ζ'/ζ` where `0 < re s`, `s ≠ 1` and `ζ(s) ≠ 0`. -/
private theorem logDeriv_riemannXi_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv RiemannXi.riemannXi s =
      1 / s + 1 / (s - 1) + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  set p : ℂ → ℂ := fun x => x * (x - 1) / 2 with hp
  have hev : RiemannXi.riemannXi =ᶠ[𝓝 s] (p * Gammaℝ) * riemannZeta := by
    have hU : {x : ℂ | 0 < x.re ∧ x ≠ 1} ∈ 𝓝 s :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds ⟨hs, hs1⟩
    filter_upwards [hU] with x hx
    obtain ⟨hx0', hx1⟩ := hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx0'
    have hGx : Gammaℝ x ≠ 0 := Gammaℝ_ne_zero_of_re_pos hx0'
    simp only [Pi.mul_apply, hp]
    rw [RiemannXi.riemannXi_eq_mul_completedRiemannZeta hx0 hx1, riemannZeta_def_of_ne_zero hx0]
    field_simp
  have hp0 : p s ≠ 0 := div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) two_ne_zero
  have hpd : DifferentiableAt ℂ p s := by fun_prop
  have hGd : DifferentiableAt ℂ Gammaℝ s := (analyticAt_Gammaℝ hs).differentiableAt
  have hζd : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hlog : logDeriv RiemannXi.riemannXi s = logDeriv ((p * Gammaℝ) * riemannZeta) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hpl : logDeriv p s = 1 / s + 1 / (s - 1) := by
    have hd : HasDerivAt p ((1 * (s - 1) + s * 1) / 2) s :=
      ((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).div_const 2
    rw [logDeriv_apply, hd.deriv]
    simp only [hp]
    field_simp [sub_ne_zero.mpr hs1]
  have hpG : (p * Gammaℝ) s ≠ 0 := by
    rw [Pi.mul_apply]
    exact mul_ne_zero hp0 hG
  rw [hlog, logDeriv_mul s hpG hζ (hpd.mul hGd) hζd, logDeriv_mul s hp0 hG hpd hGd, hpl]

/-- `Im ∫ (1/s + 1/(s - 1)) ds = π` along the path. -/
private theorem im_pathIntegral_inv_add_inv {T : ℝ} (hT : 0 < T) :
    (pathIntegral (fun s => 1 / s + 1 / (s - 1)) T).im = π := by
  set L : ℂ → ℂ := fun s => log s + log (s - 1) with hL
  have hslit1 : ∀ t : ℝ, (2 + t * I : ℂ) ∈ slitPlane ∧ (2 + t * I - 1 : ℂ) ∈ slitPlane := by
    intro t
    refine ⟨mem_slitPlane_iff.2 (Or.inl (by simp)), mem_slitPlane_iff.2 (Or.inl ?_)⟩
    simp
  have hslit2 : ∀ σ : ℝ, (σ + T * I : ℂ) ∈ slitPlane ∧ (σ + T * I - 1 : ℂ) ∈ slitPlane := by
    intro σ
    refine ⟨mem_slitPlane_iff.2 (Or.inr ?_), mem_slitPlane_iff.2 (Or.inr ?_)⟩ <;> simp [hT.ne']
  have hv : ∫ t in (0 : ℝ)..T, I * (1 / (2 + t * I) + 1 / (2 + t * I - 1)) =
      L (2 + T * I) - L (2 + (0 : ℝ) * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => L (2 + t * I))
    · intro t _
      have hγ : HasDerivAt (fun t : ℝ => (2 + t * I : ℂ)) I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add 2
      have hγ' : HasDerivAt (fun t : ℝ => (2 + t * I - 1 : ℂ)) I t := hγ.sub_const 1
      have h := (hγ.clog_real (hslit1 t).1).add (hγ'.clog_real (hslit1 t).2)
      convert h using 1
      ring
    · apply ContinuousOn.intervalIntegrable
      intro t _
      have h0 : (2 + t * I : ℂ) ≠ 0 := slitPlane_ne_zero (hslit1 t).1
      have h1 : (2 + t * I - 1 : ℂ) ≠ 0 := slitPlane_ne_zero (hslit1 t).2
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := assumption)
  have hh : ∫ σ in (1 / 2 : ℝ)..2, (1 / (σ + T * I) + 1 / (σ + T * I - 1)) =
      L (((2 : ℝ) : ℂ) + T * I) - L (((1 / 2 : ℝ) : ℂ) + T * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun σ : ℝ => L (σ + T * I))
    · intro σ _
      have hγ : HasDerivAt (fun σ : ℝ => (σ + T * I : ℂ)) 1 σ := by
        simpa using (hasDerivAt_id σ).ofReal_comp.add_const ((T : ℂ) * I)
      have hγ' : HasDerivAt (fun σ : ℝ => (σ + T * I - 1 : ℂ)) 1 σ := hγ.sub_const 1
      have h := (hγ.clog_real (hslit2 σ).1).add (hγ'.clog_real (hslit2 σ).2)
      convert h using 1
    · apply ContinuousOn.intervalIntegrable
      intro σ _
      have h0 : (σ + T * I : ℂ) ≠ 0 := slitPlane_ne_zero (hslit2 σ).1
      have h1 : (σ + T * I - 1 : ℂ) ≠ 0 := slitPlane_ne_zero (hslit2 σ).2
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := assumption)
  have hpath : pathIntegral (fun s => 1 / s + 1 / (s - 1)) T =
      L (((1 / 2 : ℝ) : ℂ) + T * I) - L (2 + (0 : ℝ) * I) := by
    unfold pathIntegral
    rw [← intervalIntegral.integral_const_mul, hv, hh]
    norm_num
  rw [hpath]
  simp only [hL]
  have hz : (((1 / 2 : ℝ) : ℂ) + T * I - 1) = -conj (((1 / 2 : ℝ) : ℂ) + T * I) := by
    apply Complex.ext <;> simp; norm_num
  have harg : arg (((1 / 2 : ℝ) : ℂ) + T * I) ≠ π := by
    rw [Ne, arg_eq_pi_iff]
    simp [hT.ne']
  rw [hz]
  simp only [sub_im, add_im, log_im]
  rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp [hT]), arg_conj, ite_eq_right harg]
  norm_num

/-! #### Rectangle integrals -/

/-- `F` is integrable along the four sides of the rectangle with corners `z`, `w`. -/
private def RectIntegrable (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => F (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => F (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => F (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => F (z.re + y * I)) volume z.im w.im

/-- The four sides of the rectangle lie on its boundary. -/
private theorem rect_side_mem {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    (∀ x ∈ uIcc z.re w.re, ((x : ℂ) + z.im * I) ∈ Icc z.re w.re ×ℂ Icc z.im w.im ∧
      ((x : ℂ) + z.im * I) ∉ Ioo z.re w.re ×ℂ Ioo z.im w.im) ∧
    (∀ x ∈ uIcc z.re w.re, ((x : ℂ) + w.im * I) ∈ Icc z.re w.re ×ℂ Icc z.im w.im ∧
      ((x : ℂ) + w.im * I) ∉ Ioo z.re w.re ×ℂ Ioo z.im w.im) ∧
    (∀ y ∈ uIcc z.im w.im, ((w.re : ℂ) + y * I) ∈ Icc z.re w.re ×ℂ Icc z.im w.im ∧
      ((w.re : ℂ) + y * I) ∉ Ioo z.re w.re ×ℂ Ioo z.im w.im) ∧
    (∀ y ∈ uIcc z.im w.im, ((z.re : ℂ) + y * I) ∈ Icc z.re w.re ×ℂ Icc z.im w.im ∧
      ((z.re : ℂ) + y * I) ∉ Ioo z.re w.re ×ℂ Ioo z.im w.im) := by
  rw [uIcc_of_le hre, uIcc_of_le him]
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩,
    fun y hy => ⟨?_, ?_⟩⟩ <;>
    simp_all [mem_reProdIm]

private theorem rectIntegrable_of_continuousAt {F : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im)
    (h : ∀ s ∈ Icc z.re w.re ×ℂ Icc z.im w.im, s ∉ Ioo z.re w.re ×ℂ Ioo z.im w.im →
      ContinuousAt F s) : RectIntegrable F z w := by
  obtain ⟨h1, h2, h3, h4⟩ := rect_side_mem hre him
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.intervalIntegrable fun x hx =>
      ((h _ (h1 x hx).1 (h1 x hx).2).comp (f := fun x : ℝ => (x : ℂ) + z.im * I) (x := x)
        (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + z.im * I).continuousAt
        ).continuousWithinAt
  · exact ContinuousOn.intervalIntegrable fun x hx =>
      ((h _ (h2 x hx).1 (h2 x hx).2).comp (f := fun x : ℝ => (x : ℂ) + w.im * I) (x := x)
        (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + w.im * I).continuousAt
        ).continuousWithinAt
  · exact ContinuousOn.intervalIntegrable fun y hy =>
      ((h _ (h3 y hy).1 (h3 y hy).2).comp (f := fun y : ℝ => (w.re : ℂ) + y * I) (x := y)
        (by fun_prop : Continuous fun y : ℝ => (w.re : ℂ) + y * I).continuousAt
        ).continuousWithinAt
  · exact ContinuousOn.intervalIntegrable fun y hy =>
      ((h _ (h4 y hy).1 (h4 y hy).2).comp (f := fun y : ℝ => (z.re : ℂ) + y * I) (x := y)
        (by fun_prop : Continuous fun y : ℝ => (z.re : ℂ) + y * I).continuousAt
        ).continuousWithinAt

private theorem rectIntegral_congr {F G : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im)
    (h : ∀ s ∈ Icc z.re w.re ×ℂ Icc z.im w.im, s ∉ Ioo z.re w.re ×ℂ Ioo z.im w.im →
      F s = G s) :
    rectIntegral F z w = rectIntegral G z w := by
  obtain ⟨h1, h2, h3, h4⟩ := rect_side_mem hre him
  unfold rectIntegral
  rw [intervalIntegral.integral_congr (fun x hx => h _ (h1 x hx).1 (h1 x hx).2),
    intervalIntegral.integral_congr (fun x hx => h _ (h2 x hx).1 (h2 x hx).2),
    intervalIntegral.integral_congr (fun y hy => h _ (h3 y hy).1 (h3 y hy).2),
    intervalIntegral.integral_congr (fun y hy => h _ (h4 y hy).1 (h4 y hy).2)]

private theorem rectIntegral_add {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w)
    (hG : RectIntegrable G z w) :
    rectIntegral (fun s => F s + G s) z w = rectIntegral F z w + rectIntegral G z w := by
  unfold rectIntegral
  rw [intervalIntegral.integral_add hF.1 hG.1, intervalIntegral.integral_add hF.2.1 hG.2.1,
    intervalIntegral.integral_add hF.2.2.1 hG.2.2.1,
    intervalIntegral.integral_add hF.2.2.2 hG.2.2.2]
  ring

private theorem rectIntegral_finset_sum {ι : Type*} (S : Finset ι) {F : ι → ℂ → ℂ} {z w : ℂ}
    (hF : ∀ i ∈ S, RectIntegrable (F i) z w) :
    rectIntegral (fun s => ∑ i ∈ S, F i s) z w = ∑ i ∈ S, rectIntegral (F i) z w := by
  unfold rectIntegral
  rw [intervalIntegral.integral_finsetSum fun i hi => (hF i hi).1,
    intervalIntegral.integral_finsetSum fun i hi => (hF i hi).2.1,
    intervalIntegral.integral_finsetSum fun i hi => (hF i hi).2.2.1,
    intervalIntegral.integral_finsetSum fun i hi => (hF i hi).2.2.2,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum]

private theorem rectIntegral_const_mul (c : ℂ) (F : ℂ → ℂ) (z w : ℂ) :
    rectIntegral (fun s => c * F s) z w = c * rectIntegral F z w := by
  unfold rectIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- Cauchy–Goursat in the form of `rectIntegral`. -/
private theorem rectIntegral_eq_zero_of_differentiableOn {F : ℂ → ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hF : DifferentiableOn ℂ F (Icc z.re w.re ×ℂ Icc z.im w.im)) : rectIntegral F z w = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w
    (by rwa [uIcc_of_le hre, uIcc_of_le him])
  unfold rectIntegral
  simp only [smul_eq_mul] at h
  linear_combination h

private theorem log_sub_log_neg_of_im_pos {x : ℂ} (h : 0 < x.im) :
    log x - log (-x) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

private theorem log_sub_log_neg_of_im_neg {x : ℂ} (h : x.im < 0) :
    log x - log (-x) = -(π * I) := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

/-- The rectangle integral of `1 / (s - u)` is `2πi` for `u` inside the rectangle. -/
private theorem rectIntegral_inv_sub {z w u : ℂ} (hu : u ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    rectIntegral (fun s => 1 / (s - u)) z w = 2 * π * I := by
  obtain ⟨⟨hu1, hu2⟩, ⟨hu3, hu4⟩⟩ := hu
  have hb : ∫ x in z.re..w.re, 1 / ((x : ℂ) + z.im * I - u) =
      log ((w.re : ℂ) + z.im * I - u) - log ((z.re : ℂ) + z.im * I - u) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => log ((x : ℂ) + z.im * I - u))
    · intro x _
      have hγ : HasDerivAt (fun x : ℝ => (x : ℂ) + z.im * I - u) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.add_const ((z.im : ℂ) * I)).sub_const u
      have hslit : ((x : ℂ) + z.im * I - u) ∈ slitPlane :=
        mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
      simpa using hγ.clog_real hslit
    · apply ContinuousOn.intervalIntegrable
      intro x _
      have hne : ((x : ℂ) + z.im * I - u) ≠ 0 := fun h => by
        have := congrArg Complex.im h
        simp at this
        linarith
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := assumption)
  have ht : ∫ x in z.re..w.re, 1 / ((x : ℂ) + w.im * I - u) =
      log ((w.re : ℂ) + w.im * I - u) - log ((z.re : ℂ) + w.im * I - u) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => log ((x : ℂ) + w.im * I - u))
    · intro x _
      have hγ : HasDerivAt (fun x : ℝ => (x : ℂ) + w.im * I - u) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.add_const ((w.im : ℂ) * I)).sub_const u
      have hslit : ((x : ℂ) + w.im * I - u) ∈ slitPlane :=
        mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
      simpa using hγ.clog_real hslit
    · apply ContinuousOn.intervalIntegrable
      intro x _
      have hne : ((x : ℂ) + w.im * I - u) ≠ 0 := fun h => by
        have := congrArg Complex.im h
        simp at this
        linarith
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := assumption)
  have hr : I * ∫ y in z.im..w.im, 1 / ((w.re : ℂ) + y * I - u) =
      log ((w.re : ℂ) + w.im * I - u) - log ((w.re : ℂ) + z.im * I - u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log ((w.re : ℂ) + y * I - u))
    · intro y _
      have hγ : HasDerivAt (fun y : ℝ => (w.re : ℂ) + y * I - u) I y := by
        simpa using (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (w.re : ℂ)).sub_const u
      have hslit : ((w.re : ℂ) + y * I - u) ∈ slitPlane :=
        mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
      convert hγ.clog_real hslit using 1
      ring
    · apply ContinuousOn.intervalIntegrable
      intro y _
      have hne : ((w.re : ℂ) + y * I - u) ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := assumption)
  have hl : I * ∫ y in z.im..w.im, 1 / ((z.re : ℂ) + y * I - u) =
      log (u - ((z.re : ℂ) + w.im * I)) - log (u - ((z.re : ℂ) + z.im * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log (u - ((z.re : ℂ) + y * I)))
    · intro y _
      have hγ : HasDerivAt (fun y : ℝ => u - ((z.re : ℂ) + y * I)) (-I) y := by
        simpa using (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (z.re : ℂ)).const_sub u
      have hslit : (u - ((z.re : ℂ) + y * I)) ∈ slitPlane :=
        mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
      have hne : ((z.re : ℂ) + y * I - u) ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith
      have key : u - ((z.re : ℂ) + y * I) = -((z.re : ℂ) + y * I - u) := by ring
      convert hγ.clog_real hslit using 1
      rw [key, div_neg, neg_div, neg_neg, mul_one_div]
    · apply ContinuousOn.intervalIntegrable
      intro y _
      have hne : ((z.re : ℂ) + y * I - u) ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := assumption)
  have hC : 0 < ((z.re : ℂ) + w.im * I - u).im := by simp; linarith
  have hZ : ((z.re : ℂ) + z.im * I - u).im < 0 := by simp; linarith
  unfold rectIntegral
  simp only []
  rw [hb, ht, hr, hl]
  have e1 : u - ((z.re : ℂ) + w.im * I) = -((z.re : ℂ) + w.im * I - u) := by ring
  have e2 : u - ((z.re : ℂ) + z.im * I) = -((z.re : ℂ) + z.im * I - u) := by ring
  rw [e1, e2]
  linear_combination log_sub_log_neg_of_im_pos hC - log_sub_log_neg_of_im_neg hZ

/-! #### The digamma integral -/

/-- `ψ` is continuous on the right half-plane. -/
private theorem continuousAt_digamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt digamma z := by
  have hGa : AnalyticAt ℂ Gamma z := by
    apply DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re})
    · intro w hw
      apply (differentiableAt_Gamma w _).differentiableWithinAt
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      have hw' : 0 < w.re := hw
      linarith [(by positivity : (0 : ℝ) ≤ m)]
    · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  rw [digamma_def]
  exact continuousAt_logDeriv hGa (Gamma_ne_zero_of_re_pos hz)

/-- `Re (a + b i)⁻¹ = a / (a² + b²)`. -/
private theorem re_inv_ofReal_add_mul_I (a b : ℝ) :
    (((a : ℂ) + b * I)⁻¹).re = a / (a ^ 2 + b ^ 2) := by
  rw [inv_re]
  simp [normSq_apply, sq]

/-- `Re ψ(1/4 + it/2) = Re ψ(5/4 + it/2) - 4 / (1 + 4t²)`. -/
private theorem re_digamma_quarter (t : ℝ) :
    (digamma (1 / 4 + t / 2 * I)).re = (digamma (5 / 4 + t / 2 * I)).re - 4 / (1 + 4 * t ^ 2) := by
  have hs : ∀ m : ℕ, (1 / 4 + t / 2 * I : ℂ) ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [(by positivity : (0 : ℝ) ≤ m)]
  have h := digamma_apply_add_one (1 / 4 + t / 2 * I) hs
  have e : (1 / 4 + t / 2 * I : ℂ) + 1 = 5 / 4 + t / 2 * I := by ring
  rw [e] at h
  have e2 : (1 / 4 + t / 2 * I : ℂ) = (((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) := by
    push_cast
    ring
  have hinv : ((1 / 4 + t / 2 * I : ℂ)⁻¹).re = 4 / (1 + 4 * t ^ 2) := by
    rw [e2, re_inv_ofReal_add_mul_I]
    field_simp
    ring
  rw [h, add_re, hinv]
  ring

/-- The real part of the digamma series at `5/4 + it/2`. -/
private theorem hasSum_re_digamma (t : ℝ) :
    HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) -
      ((j : ℝ) + 5 / 4) / (((j : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4))
      ((digamma (5 / 4 + t / 2 * I)).re + Real.eulerMascheroniConstant) := by
  have h := Complex.hasSum_digamma_series (5 / 4 + t / 2 * I) (by simp; norm_num)
  have h2 := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply, add_re, ofReal_re] at h2
  convert h2 using 1
  funext j
  simp only [Complex.digammaSeriesTerm, sub_re]
  have e1 : ((j : ℂ) + 1) = (((j + 1 : ℝ)) : ℂ) := by push_cast; ring
  have e2 : ((j : ℂ) + (5 / 4 + t / 2 * I)) = (((j + 5 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) := by
    push_cast
    ring
  rw [e1, e2]
  simp only [one_div]
  rw [re_inv_ofReal_add_mul_I, ← ofReal_inv, ofReal_re]
  congr 2
  ring

/-- The `t`-integral of one term of the series. -/
private theorem integral_digamma_term (j : ℕ) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (1 / ((j : ℝ) + 1) -
      ((j : ℝ) + 5 / 4) / (((j : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4)) =
      T / ((j : ℝ) + 1) - 2 * Real.arctan (T / (2 * (j : ℝ) + 5 / 2)) := by
  have ha : (0 : ℝ) < (j : ℝ) + 5 / 4 := by positivity
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt
      (fun t : ℝ => t / ((j : ℝ) + 1) - 2 * Real.arctan (t / (2 * (j : ℝ) + 5 / 2)))
      (1 / ((j : ℝ) + 1) - ((j : ℝ) + 5 / 4) / (((j : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t / ((j : ℝ) + 1)) (1 / ((j : ℝ) + 1)) t := by
      simpa using (hasDerivAt_id t).div_const ((j : ℝ) + 1)
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / (2 * (j : ℝ) + 5 / 2)))
        (1 / (1 + (t / (2 * (j : ℝ) + 5 / 2)) ^ 2) * (1 / (2 * (j : ℝ) + 5 / 2))) t := by
      have := ((hasDerivAt_id t).div_const (2 * (j : ℝ) + 5 / 2)).arctan
      simpa using this
    convert h1.sub (h2.const_mul 2) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · apply Continuous.intervalIntegrable
    have : ∀ t : ℝ, ((j : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4 ≠ 0 := fun t => by positivity
    fun_prop (disch := exact this _)

/-- The `t`-integral of `4 / (1 + 4t²)`. -/
private theorem integral_four_div (T : ℝ) :
    ∫ t in (0 : ℝ)..T, 4 / (1 + 4 * t ^ 2) = 2 * Real.arctan (2 * T) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ => 2 * Real.arctan (2 * t))
      (4 / (1 + 4 * t ^ 2)) t := by
    intro t _
    have := (((hasDerivAt_id t).const_mul 2).arctan).const_mul 2
    simp only [id_eq] at this
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · apply Continuous.intervalIntegrable
    have : ∀ t : ℝ, 1 + 4 * t ^ 2 ≠ 0 := fun t => by positivity
    fun_prop (disch := exact this _)

/-- Termwise integration of the digamma series at `5/4 + it/2`. -/
private theorem hasSum_integral_re_digamma {T : ℝ} (hT : 0 ≤ T) :
    HasSum (fun j : ℕ => T / ((j : ℝ) + 1) - 2 * Real.arctan (T / (2 * (j : ℝ) + 5 / 2)))
      ((∫ t in (0 : ℝ)..T, (digamma (5 / 4 + t / 2 * I)).re) +
        Real.eulerMascheroniConstant * T) := by
  set F : ℕ → ℝ → ℝ := fun j t =>
    1 / ((j : ℝ) + 1) - ((j : ℝ) + 5 / 4) / (((j : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4) with hF
  have hFc : ∀ j, Continuous (F j) := by
    intro j
    have : ∀ t : ℝ, ((j : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4 ≠ 0 := fun t => by positivity
    simp only [hF]
    fun_prop (disch := exact this _)
  have hbound : ∀ j : ℕ, ∀ t : ℝ, |t| ≤ T → ‖F j t‖ ≤ (1 + T ^ 2) / ((j : ℝ) + 1) ^ 2 := by
    intro j t ht
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hden : (0 : ℝ) < ((j : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4 := by positivity
    have heq : F j t = (((j : ℝ) + 5 / 4) / 4 + t ^ 2 / 4) /
        (((j : ℝ) + 1) * (((j : ℝ) + 5 / 4) ^ 2 + t ^ 2 / 4)) := by
      simp only [hF]
      field_simp
      ring
    have hnn : 0 ≤ F j t := by rw [heq]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have ht2 : t ^ 2 ≤ T ^ 2 := by
      have := sq_abs t
      nlinarith [abs_nonneg t]
    have hj0 : (0 : ℝ) ≤ j := by positivity
    nlinarith [mul_nonneg hj0 hj0, mul_nonneg hj0 (sq_nonneg t), sq_nonneg t, ht2,
      mul_nonneg (mul_nonneg hj0 hj0) (sq_nonneg t), mul_nonneg hj0 (sq_nonneg T)]
  have hsumm : Summable (fun j : ℕ => (1 + T ^ 2) / ((j : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).comp_injective
      (Nat.succ_injective)
    have h' : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
      refine h.congr fun j => ?_
      simp [Function.comp]
    simpa [div_eq_mul_one_div (1 + T ^ 2)] using h'.mul_left (1 + T ^ 2)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := T) (F := F)
    (f := fun t => (digamma (5 / 4 + t / 2 * I)).re + Real.eulerMascheroniConstant)
    (fun j _ => (1 + T ^ 2) / ((j : ℝ) + 1) ^ 2)
    (fun j => (hFc j).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun t ht => hbound j t (by
      rw [uIoc_of_le hT] at ht
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]))
    (Eventually.of_forall fun _ _ => hsumm)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ => hasSum_re_digamma t)
  have hcont : IntervalIntegrable (fun t : ℝ => (digamma (5 / 4 + t / 2 * I)).re) volume 0 T :=
    ContinuousOn.intervalIntegrable fun t _ =>
      (Complex.continuous_re.continuousAt.comp
        ((continuousAt_digamma_of_re_pos (by simp)).comp
        (f := fun t : ℝ => (5 / 4 + t / 2 * I : ℂ)) (x := t)
        (by fun_prop : Continuous fun t : ℝ => (5 / 4 + t / 2 * I : ℂ)).continuousAt)
        ).continuousWithinAt
  rw [intervalIntegral.integral_add hcont intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h
  convert h using 1
  funext j
  exact (integral_digamma_term j T).symm

/-! #### Euler–Maclaurin for `2 arctan (T / (2x + 5/2))` -/

/-- `B₃(x) = x³ - 3x²/2 + x/2` is at most `1/20` in absolute value on `[0, 1]`. -/
private theorem abs_bernoulli_three_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x| ≤ 1 / 20 := by
  have key : x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x = (x - 1 / 2) * ((x - 1 / 2) ^ 2 - 1 / 4) := by
    ring
  rw [key, abs_mul]
  have hy : |x - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hy2 : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs (x - 1 / 2), abs_nonneg (x - 1 / 2)]
  have h2 : |(x - 1 / 2) ^ 2 - 1 / 4| = 1 / 4 - (x - 1 / 2) ^ 2 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [h2, ← sq_abs (x - 1 / 2)]
  have hu0 : 0 ≤ |x - 1 / 2| := abs_nonneg _
  nlinarith [mul_nonneg (sq_nonneg (|x - 1 / 2| - 29 / 100))
    (by linarith : (0 : ℝ) ≤ |x - 1 / 2| + 58 / 100)]

/-- The summand `g(x) = 2 arctan (T / (2x + 5/2))` and its first three derivatives. -/
private noncomputable def gT (T x : ℝ) : ℝ := 2 * Real.arctan (T / (2 * x + 5 / 2))

private noncomputable def gT1 (T x : ℝ) : ℝ := -(4 * T) / ((2 * x + 5 / 2) ^ 2 + T ^ 2)

private noncomputable def gT2 (T x : ℝ) : ℝ :=
  16 * T * (2 * x + 5 / 2) / ((2 * x + 5 / 2) ^ 2 + T ^ 2) ^ 2

private noncomputable def gT3 (T x : ℝ) : ℝ :=
  32 * T * (T ^ 2 - 3 * (2 * x + 5 / 2) ^ 2) / ((2 * x + 5 / 2) ^ 2 + T ^ 2) ^ 3

private theorem hasDerivAt_gT {T x : ℝ} (hT : 0 < T) (hx : 0 < 2 * x + 5 / 2) :
    HasDerivAt (gT T) (gT1 T x) x := by
  have hu : HasDerivAt (fun x : ℝ => 2 * x + 5 / 2) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const (5 / 2 : ℝ)
  have h := (((hasDerivAt_const x T).div hu hx.ne').arctan).const_mul 2
  simp only [Pi.div_apply] at h
  unfold gT gT1
  convert h using 1
  set u := 2 * x + 5 / 2 with hu_def
  have h3 : u ≠ 0 := hx.ne'
  have h4 : u ^ 2 + T ^ 2 ≠ 0 := by positivity
  rw [div_pow, one_add_div (pow_ne_zero 2 h3), one_div_div, zero_mul, zero_sub]
  field_simp
  ring

private theorem hasDerivAt_gT1 {T : ℝ} (hT : 0 < T) (x : ℝ) : HasDerivAt (gT1 T) (gT2 T x) x := by
  have hu : HasDerivAt (fun x : ℝ => (2 * x + 5 / 2) ^ 2 + T ^ 2) (2 * (2 * x + 5 / 2) * 2) x := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x + 5 / 2) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const (5 / 2 : ℝ)
    simpa using (h1.pow 2).add_const (T ^ 2)
  have hne : (2 * x + 5 / 2) ^ 2 + T ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_const x (-(4 * T))).div hu hne
  unfold gT1 gT2
  convert h using 1
  field_simp
  ring

private theorem hasDerivAt_gT2 {T : ℝ} (hT : 0 < T) (x : ℝ) : HasDerivAt (gT2 T) (gT3 T x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x + 5 / 2) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const (5 / 2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (2 * x + 5 / 2) ^ 2 + T ^ 2) (2 * (2 * x + 5 / 2) * 2) x := by
    simpa using (h1.pow 2).add_const (T ^ 2)
  have hne : ((2 * x + 5 / 2) ^ 2 + T ^ 2) * ((2 * x + 5 / 2) ^ 2 + T ^ 2) ≠ 0 := by positivity
  have h := (h1.const_mul (16 * T)).div (h2.mul h2) hne
  simp only [Pi.mul_apply] at h
  have hfun : gT2 T = fun y : ℝ => 16 * T * (2 * y + 5 / 2) /
      (((2 * y + 5 / 2) ^ 2 + T ^ 2) * ((2 * y + 5 / 2) ^ 2 + T ^ 2)) := by
    funext y
    unfold gT2
    ring
  rw [hfun]
  unfold gT3
  convert h using 1
  have hne' : (2 * x + 5 / 2) ^ 2 + T ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem contDiffAt_gT {T x : ℝ} (hx : 0 < 2 * x + 5 / 2) : ContDiffAt ℝ 3 (gT T) x := by
  unfold gT
  have h1 : ContDiffAt ℝ 3 (fun x : ℝ => T / (2 * x + 5 / 2)) x :=
    contDiffAt_const.div (by fun_prop) hx.ne'
  exact contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp x h1)

private theorem iteratedDerivWithin_gT {T : ℝ} (hT : 0 < T) {N : ℝ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Icc 0 N) :
    iteratedDerivWithin 1 (gT T) (Icc 0 N) x = gT1 T x ∧
      iteratedDerivWithin 3 (gT T) (Icc 0 N) x = gT3 T x := by
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) N) := uniqueDiffOn_Icc hN
  have hpos : 0 < 2 * x + 5 / 2 := by linarith [hx.1]
  have hopen : ∀ᶠ y in 𝓝 x, 0 < 2 * y + 5 / 2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hpos
  have hd1 : deriv (gT T) =ᶠ[𝓝 x] gT1 T := hopen.mono fun y hy => (hasDerivAt_gT hT hy).deriv
  have hd2 : deriv (deriv (gT T)) =ᶠ[𝓝 x] gT2 T := by
    filter_upwards [hd1.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq, (hasDerivAt_gT1 hT y).deriv]
  constructor
  · rw [iteratedDerivWithin_eq_iteratedDeriv hU ((contDiffAt_gT hpos).of_le (by norm_num)) hx,
      iteratedDeriv_one, (hasDerivAt_gT hT hpos).deriv]
  · rw [iteratedDerivWithin_eq_iteratedDeriv hU (contDiffAt_gT hpos) hx,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hd2.deriv_eq, (hasDerivAt_gT2 hT x).deriv]

/-- `∫ |h'| ≤ 2M` when `h' ≥ 0` then `h' ≤ 0` and `0 ≤ h ≤ M`. -/
private theorem integral_abs_deriv_le {h h' : ℝ → ℝ} {a b c M : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x, HasDerivAt h (h' x) x) (hcont : Continuous h')
    (hpos : ∀ x ∈ Icc a b, x ≤ c → 0 ≤ h' x) (hneg : ∀ x ∈ Icc a b, c ≤ x → h' x ≤ 0)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ h x) (hM : ∀ x ∈ Icc a b, h x ≤ M) :
    ∫ x in a..b, |h' x| ≤ 2 * M := by
  set c' := max a (min c b) with hc'
  have hac' : a ≤ c' := le_max_left _ _
  have hc'b : c' ≤ b := max_le hab (min_le_right _ _)
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun x => |h' x|) volume u v :=
    fun u v => (hcont.abs).intervalIntegrable u v
  have hFTC : ∀ u v : ℝ, ∫ x in u..v, h' x = h v - h u := fun u v =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a c') (hint c' b)]
  have e1 : ∫ x in a..c', |h' x| = h c' - h a := by
    rcases eq_or_lt_of_le hac' with h1 | h1
    · rw [← h1]
      simp
    · have hmin : a < min c b := by
        by_contra hle
        push Not at hle
        have : c' = a := by rw [hc', max_eq_left hle]
        linarith
      have hc'c : c' ≤ c := by
        rw [hc', max_eq_right hmin.le]
        exact min_le_left _ _
      rw [← hFTC]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hac'] at hx
      exact abs_of_nonneg (hpos x ⟨hx.1, hx.2.trans hc'b⟩ (hx.2.trans hc'c))
  have e2 : ∫ x in c'..b, |h' x| = h c' - h b := by
    rcases eq_or_lt_of_le hc'b with h1 | h1
    · rw [h1]
      simp
    · have hmin : min c b = c := by
        by_contra hne
        have : min c b = b := (min_choice c b).resolve_left hne
        have : c' = b := by rw [hc', this, max_eq_right hab]
        linarith
      have hcc' : c ≤ c' := by
        rw [hc', hmin]
        exact le_max_right _ _
      have : ∫ x in c'..b, |h' x| = ∫ x in c'..b, -h' x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hc'b] at hx
        exact abs_of_nonpos (hneg x ⟨hac'.trans hx.1, hx.2⟩ (hcc'.trans hx.1))
      rw [this, intervalIntegral.integral_neg, hFTC]
      ring
  rw [e1, e2]
  have := h0 a ⟨le_rfl, hab⟩
  have := h0 b ⟨hab, le_rfl⟩
  have := hM c' ⟨hac', hc'b⟩
  linarith

/-- The second derivative of `g` is at most `27 / (5 T²)`. -/
private theorem gT2_le {T x : ℝ} (hT : 0 < T) :
    gT2 T x ≤ 27 / (5 * T ^ 2) := by
  unfold gT2
  set u := 2 * x + 5 / 2
  rcases le_total u 0 with h | hx
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      (by positivity)).trans (by positivity)
  have hden : 0 < (u ^ 2 + T ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith [sq_nonneg (3 * u ^ 2 - T ^ 2), sq_nonneg (u - T), mul_pos hT hT, sq_nonneg (u * T),
    mul_nonneg hx hT.le, sq_nonneg (5 * u - 3 * T), sq_nonneg (3 * u - 2 * T),
    mul_nonneg (mul_nonneg hx hT.le) (sq_nonneg (3 * u - 2 * T))]

/-- Euler–Maclaurin lower bound for `∑ g(j)`. -/
private theorem sum_gT_ge {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    (∫ x in (0 : ℝ)..N, gT T x) + (gT T 0 + gT T N) / 2 + (gT1 T N - gT1 T 0) / 12 -
      9 / (100 * T ^ 2) ≤ ∑ j ∈ Finset.range (N + 1), gT T j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcd : ContDiffOn ℝ (↑(3 : ℕ)) (gT T) (Icc (((0 : ℤ)) : ℝ) (((N : ℤ)) : ℝ)) := by
    intro x hx
    have : 0 < 2 * x + 5 / 2 := by
      simp only [Int.cast_zero, Int.cast_natCast, mem_Icc] at hx
      linarith [hx.1]
    exact (contDiffAt_gT this).contDiffWithinAt
  obtain ⟨P, hPper, hP3, hEM⟩ :=
    eulerMaclaurinFormula 0 N 3 (gT T) (by exact_mod_cast hN) (by norm_num) hcd
  simp only [Int.cast_zero, Int.cast_natCast] at hEM
  -- the sum
  have hsum : ∑ n ∈ Finset.Icc (0 : ℤ) N, gT T n = ∑ j ∈ Finset.range (N + 1), gT T j := by
    have hmap : (Finset.range (N + 1)).map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩ =
        Finset.Icc (0 : ℤ) N := by
      ext x
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Finset.mem_Icc]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 ha⟩
      · rintro ⟨h0, h1⟩
        exact ⟨x.toNat, by omega, by omega⟩
    rw [← hmap, Finset.sum_map]
    simp
  -- the Bernoulli term
  have hk : Finset.Icc 1 (3 / 2) = ({1} : Finset ℕ) := by decide
  have hB2 : (bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]
    norm_num
  obtain ⟨hD0, -⟩ := iteratedDerivWithin_gT hT hN' (x := 0) ⟨le_rfl, hN'.le⟩
  obtain ⟨hDN, -⟩ := iteratedDerivWithin_gT hT hN' (x := N) ⟨hN'.le, le_rfl⟩
  rw [hsum, hk, Finset.sum_singleton] at hEM
  simp only [show 2 * 1 = 2 from rfl, show 2 * 1 - 1 = 1 from rfl, hD0, hDN, hB2,
    Nat.factorial_two, Nat.cast_ofNat] at hEM
  -- the remainder
  have hB3 : ∀ x : ℝ, |P 3 x| ≤ 1 / 20 := by
    intro x
    have hper : Function.Periodic (P 3) 1 := fun y => hPper 3 y
    have hfx : P 3 x = P 3 (Int.fract x) := by
      rw [Int.fract, show x - ⌊x⌋ = x - (⌊x⌋ : ℤ) * (1 : ℝ) by ring, hper.sub_int_mul_eq]
    rw [hfx, hP3 _ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
    have h0 := Int.fract_nonneg x
    have h1 := (Int.fract_lt_one x).le
    have key := abs_bernoulli_three_le h0 h1
    convert key using 2
    simp [Finset.sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one,
      bernoulli'_two, bernoulli'_three]
    ring
  have hD3 : ∀ x ∈ uIcc (0 : ℝ) N, P 3 x * iteratedDerivWithin 3 (gT T) (Icc 0 N) x =
      P 3 x * gT3 T x := by
    intro x hx
    rw [uIcc_of_le hN'.le] at hx
    rw [(iteratedDerivWithin_gT hT hN' hx).2]
  rw [intervalIntegral.integral_congr hD3] at hEM
  have hint3 : ∫ x in (0 : ℝ)..N, |gT3 T x| ≤ 2 * (27 / (5 * T ^ 2)) := by
    have hcont3 : Continuous (gT3 T) := by
      unfold gT3
      have : ∀ x : ℝ, ((2 * x + 5 / 2) ^ 2 + T ^ 2) ^ 3 ≠ 0 := fun x => by positivity
      fun_prop (disch := exact this _)
    refine integral_abs_deriv_le (h := gT2 T) (c := (Real.sqrt (T ^ 2 / 3) - 5 / 2) / 2)
      hN'.le (hasDerivAt_gT2 hT) hcont3 ?_ ?_ ?_ ?_
    · intro x hx hxc
      unfold gT3
      have hu : 0 ≤ 2 * x + 5 / 2 := by linarith [hx.1]
      have hs : 2 * x + 5 / 2 ≤ Real.sqrt (T ^ 2 / 3) := by linarith
      have hsq : (2 * x + 5 / 2) ^ 2 ≤ T ^ 2 / 3 := by
        calc (2 * x + 5 / 2) ^ 2 ≤ Real.sqrt (T ^ 2 / 3) ^ 2 := by gcongr
          _ = T ^ 2 / 3 := Real.sq_sqrt (by positivity)
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by positivity)
      linarith
    · intro x hx hxc
      unfold gT3
      have hu : 0 ≤ 2 * x + 5 / 2 := by linarith [hx.1]
      have hs : Real.sqrt (T ^ 2 / 3) ≤ 2 * x + 5 / 2 := by linarith
      have hsq : T ^ 2 / 3 ≤ (2 * x + 5 / 2) ^ 2 := by
        calc T ^ 2 / 3 = Real.sqrt (T ^ 2 / 3) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ (2 * x + 5 / 2) ^ 2 := by gcongr
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      linarith
    · intro x hx
      unfold gT2
      have hu : 0 ≤ 2 * x + 5 / 2 := by linarith [hx.1]
      positivity
    · intro x _
      exact gT2_le hT
  have hR : |(-1 : ℝ) ^ (3 + 1) / (Nat.factorial 3 : ℝ) * ∫ x in (0 : ℝ)..N, P 3 x * gT3 T x| ≤
      9 / (100 * T ^ 2) := by
    have h1 : |∫ x in (0 : ℝ)..N, P 3 x * gT3 T x| ≤ ∫ x in (0 : ℝ)..N, |P 3 x * gT3 T x| :=
      intervalIntegral.abs_integral_le_integral_abs hN'.le
    have h2 : ∫ x in (0 : ℝ)..N, |P 3 x * gT3 T x| ≤ ∫ x in (0 : ℝ)..N, 1 / 20 * |gT3 T x| := by
      rw [intervalIntegral.integral_of_le hN'.le, intervalIntegral.integral_of_le hN'.le]
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun x => abs_nonneg _
      · have hcont3 : Continuous (gT3 T) := by
          unfold gT3
          have : ∀ x : ℝ, ((2 * x + 5 / 2) ^ 2 + T ^ 2) ^ 3 ≠ 0 := fun x => by positivity
          fun_prop (disch := exact this _)
        exact (continuous_const.mul hcont3.abs).integrableOn_Ioc
      · exact Eventually.of_forall fun x => by
          change |P 3 x * gT3 T x| ≤ 1 / 20 * |gT3 T x|
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hB3 x) (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h2
    rw [abs_mul]
    norm_num
    calc 1 / 6 * |∫ x in (0 : ℝ)..N, P 3 x * gT3 T x|
        ≤ 1 / 6 * (1 / 20 * (2 * (27 / (5 * T ^ 2)))) := by
          gcongr
          linarith
      _ = 9 / (100 * T ^ 2) := by field_simp; ring
  rw [hEM]
  have := (abs_le.1 hR).1
  linarith

/-! #### Elementary bounds -/

/-- A function vanishing at `0` with nonnegative derivative on `(0, ∞)` is nonnegative there. -/
private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x) (hpos : ∀ x, 0 < x → 0 ≤ f' x) {y : ℝ}
    (hy : 0 ≤ y) : 0 ≤ f y := by
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hd x (le_of_lt hx)).deriv]
      exact hpos x hx
  have := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy hy
  linarith

/-- `arctan y ≤ y` for `y ≥ 0`. -/
private theorem arctan_le_self_of_nonneg {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x => x - Real.arctan x)
    (f' := fun x => 1 - 1 / (1 + x ^ 2)) (by simp)
    (fun x _ => by
      have h1 := (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · rfl
      · rfl)
    (fun x _ => by
      have : 1 / (1 + x ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg x]
      linarith) hy
  linarith

/-- `y - y³/3 + y⁵/5 - y⁷/7 ≤ arctan y` for `y ≥ 0`. -/
private theorem arctan_ge_poly {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 ≤ Real.arctan y := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x => Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7))
    (f' := fun x => 1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4 - x ^ 6)) (by simp)
    (fun x _ => by
      have h1 := (Real.hasDerivAt_arctan x).sub
        (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
          ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 7 x).div_const 7)))
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · rfl
      · norm_num)
    (fun x _ => by
      have heq : 1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4 - x ^ 6) = x ^ 8 / (1 + x ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity) hy
  linarith

/-- `log (1 + z) ≤ z (6 + z) / (6 + 4z)` for `z ≥ 0`. -/
private theorem log_one_add_le_pade {z : ℝ} (hz : 0 ≤ z) :
    Real.log (1 + z) ≤ z * (6 + z) / (6 + 4 * z) := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x => x * (6 + x) / (6 + 4 * x) - Real.log (1 + x))
    (f' := fun x => 4 * x ^ 3 / ((6 + 4 * x) ^ 2 * (1 + x))) (by simp)
    (fun x hx => by
      have h6 : (6 + 4 * x) ≠ 0 := by positivity
      have h1 : (1 + x) ≠ 0 := by positivity
      have hA : HasDerivAt (fun x : ℝ => x * (6 + x)) (1 * (6 + x) + x * 1) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_id x).const_add 6)
      have hB : HasDerivAt (fun x : ℝ => 6 + 4 * x) 4 x := by
        simpa using ((hasDerivAt_id x).const_mul 4).const_add 6
      have hC : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
        have := ((hasDerivAt_id x).const_add 1).log h1
        exact this
      have h2 := (hA.div hB h6).sub hC
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · rfl
      · field_simp
        ring)
    (fun x hx => by positivity) hz
  linarith

/-- An antiderivative of `u ↦ arctan (T / u)`. -/
private noncomputable def bigPsi (T u : ℝ) : ℝ :=
  u * Real.arctan (T / u) + T / 2 * Real.log (u ^ 2 + T ^ 2)

private theorem integral_gT {T : ℝ} (hT : 0 < T) {N : ℝ} (hN : 0 ≤ N) :
    ∫ x in (0 : ℝ)..N, gT T x = bigPsi T (2 * N + 5 / 2) - bigPsi T (5 / 2) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) N,
      HasDerivAt (fun x => bigPsi T (2 * x + 5 / 2)) (gT T x) x := by
    intro x hx
    rw [uIcc_of_le hN] at hx
    have hx0 : 0 < 2 * x + 5 / 2 := by linarith [hx.1]
    have hu : HasDerivAt (fun x : ℝ => 2 * x + 5 / 2) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const (5 / 2 : ℝ)
    have harc := ((hasDerivAt_const x T).div hu hx0.ne').arctan
    have hsq : HasDerivAt (fun x : ℝ => (2 * x + 5 / 2) ^ 2 + T ^ 2)
        (2 * (2 * x + 5 / 2) * 2) x := by
      simpa using (hu.pow 2).add_const (T ^ 2)
    have hne : (2 * x + 5 / 2) ^ 2 + T ^ 2 ≠ 0 := by positivity
    have hlog := hsq.log hne
    have h := (hu.mul harc).add (hlog.const_mul (T / 2))
    simp only [Pi.div_apply] at h
    unfold bigPsi gT
    convert h using 1
    set u := 2 * x + 5 / 2 with hu_def
    have h3 : u ≠ 0 := hx0.ne'
    rw [div_pow, one_add_div (pow_ne_zero 2 h3), one_div_div, zero_mul, zero_sub]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le hN] at hx
    have hx0 : 0 < 2 * x + 5 / 2 := by linarith [hx.1]
    unfold gT
    have hc : ContinuousAt (fun x : ℝ => T / (2 * x + 5 / 2)) x :=
      continuousAt_const.div (by fun_prop) hx0.ne'
    exact (continuousAt_const.mul
      (Real.continuous_arctan.continuousAt.comp hc)).continuousWithinAt

/-- The closed form of the Euler–Maclaurin bound. -/
private noncomputable def phiT (T : ℝ) : ℝ :=
  -T - T * Real.log 2 + 3 / 2 * Real.arctan (2 * T / 5) + T / 2 * Real.log (T ^ 2 + 25 / 4) -
    T / (3 * (T ^ 2 + 25 / 4))

/-- Upper bound for the sum of the arctan series. -/
private theorem hasSum_le_phiT {T : ℝ} (hT : 0 < T) {S : ℝ}
    (hS : HasSum (fun j : ℕ => T / ((j : ℝ) + 1) - 2 * Real.arctan (T / (2 * (j : ℝ) + 5 / 2)))
      S) :
    S ≤ Real.eulerMascheroniConstant * T + phiT T + 9 / (100 * T ^ 2) := by
  set u : ℕ → ℝ := fun N => 2 * (N : ℝ) + 5 / 2 with hu_def
  have hupos : ∀ N, 0 < u N := fun N => by simp only [hu_def]; positivity
  have hu : Tendsto u atTop atTop := by
    simp only [hu_def]
    exact Filter.tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  have hinv : Tendsto (fun N => (u N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hu
  set R : ℕ → ℝ := fun N => T * (((harmonic (N + 1) : ℚ) : ℝ) - Real.log ((N : ℝ) + 1)) +
      (T * Real.log ((N : ℝ) + 1) - bigPsi T (u N)) + bigPsi T (5 / 2) -
      (gT T 0 + gT T N) / 2 - (gT1 T N - gT1 T 0) / 12 + 9 / (100 * T ^ 2) with hR
  have hpart : ∀ N : ℕ, 1 ≤ N → ∑ j ∈ Finset.range (N + 1),
      (T / ((j : ℝ) + 1) - 2 * Real.arctan (T / (2 * (j : ℝ) + 5 / 2))) ≤ R N := by
    intro N hN
    have h1 := sum_gT_ge hT N hN
    rw [integral_gT hT (Nat.cast_nonneg N)] at h1
    have hH : ∑ j ∈ Finset.range (N + 1), T / ((j : ℝ) + 1) =
        T * ((harmonic (N + 1) : ℚ) : ℝ) := by
      rw [harmonic, Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [Finset.sum_sub_distrib, hH]
    have hg : ∑ j ∈ Finset.range (N + 1), 2 * Real.arctan (T / (2 * (j : ℝ) + 5 / 2)) =
        ∑ j ∈ Finset.range (N + 1), gT T j := rfl
    rw [hg]
    simp only [hR, hu_def]
    linarith
  -- the four limits
  have hL1 : Tendsto (fun N : ℕ => T * (((harmonic (N + 1) : ℚ) : ℝ) - Real.log ((N : ℝ) + 1)))
      atTop (𝓝 (T * Real.eulerMascheroniConstant)) := by
    have h := (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).const_mul T
    refine h.congr fun N => ?_
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  have hA : Tendsto (fun N => u N * Real.arctan (T / u N)) atTop (𝓝 T) := by
    have hL : Tendsto (fun N => T - T ^ 3 * (u N)⁻¹ ^ 2 / 3 + T ^ 5 * (u N)⁻¹ ^ 4 / 5 -
        T ^ 7 * (u N)⁻¹ ^ 6 / 7) atTop (𝓝 T) := by
      have := (((tendsto_const_nhds (x := T)).sub
        (((hinv.pow 2).const_mul (T ^ 3)).div_const 3)).add
        (((hinv.pow 4).const_mul (T ^ 5)).div_const 5)).sub
        (((hinv.pow 6).const_mul (T ^ 7)).div_const 7)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds (fun N => ?_)
      (fun N => ?_)
    · have hy : 0 ≤ T / u N := div_nonneg hT.le (hupos N).le
      have h := mul_le_mul_of_nonneg_left (arctan_ge_poly hy) (hupos N).le
      have hu0 : u N ≠ 0 := (hupos N).ne'
      convert h using 1
      field_simp
    · have hy : 0 ≤ T / u N := div_nonneg hT.le (hupos N).le
      have h := mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg hy) (hupos N).le
      have hu0 : u N ≠ 0 := (hupos N).ne'
      calc u N * Real.arctan (T / u N) ≤ u N * (T / u N) := h
        _ = T := by field_simp
  have hB : Tendsto (fun N : ℕ => Real.log ((u N ^ 2 + T ^ 2) / ((N : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.log 4)) := by
    have hw : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hq : Tendsto (fun N : ℕ => (2 + 1 / 2 * (1 / ((N : ℝ) + 1))) ^ 2 +
        T ^ 2 * (1 / ((N : ℝ) + 1)) ^ 2) atTop (𝓝 4) := by
      have := (((tendsto_const_nhds (x := (2 : ℝ))).add (hw.const_mul (1 / 2))).pow 2).add
        ((hw.pow 2).const_mul (T ^ 2))
      convert this using 2
      norm_num
    have h := ((Real.continuousAt_log (by norm_num : (4 : ℝ) ≠ 0)).tendsto).comp hq
    refine h.congr fun N => ?_
    simp only [Function.comp, hu_def]
    congr 1
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hL3 : Tendsto (fun N : ℕ => gT T N) atTop (𝓝 0) := by
    have hT0 : Tendsto (fun N => T * (u N)⁻¹) atTop (𝓝 0) := by simpa using hinv.const_mul T
    have h := ((Real.continuous_arctan.tendsto 0).comp hT0).const_mul 2
    simp only [mul_zero, Real.arctan_zero] at h
    refine h.congr fun N => ?_
    simp only [Function.comp, gT, hu_def, div_eq_mul_inv]
  have hL4 : Tendsto (fun N : ℕ => gT1 T N) atTop (𝓝 0) := by
    have hden : Tendsto (fun N => u N ^ 2 + T ^ 2) atTop atTop :=
      Filter.tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp hu)
    have h := (tendsto_const_nhds (x := -(4 * T))).div_atTop hden
    refine h.congr fun N => ?_
    simp only [gT1, hu_def]
  have hL2 : Tendsto (fun N : ℕ => T * Real.log ((N : ℝ) + 1) - bigPsi T (u N)) atTop
      (𝓝 (-T - T / 2 * Real.log 4)) := by
    have h := (hA.neg).sub (hB.const_mul (T / 2))
    refine h.congr fun N => ?_
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hq : 0 < u N ^ 2 + T ^ 2 := by positivity
    simp only [bigPsi]
    rw [Real.log_div hq.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hg0 := ((tendsto_const_nhds (x := gT T 0)).add hL3).div_const (2 : ℝ)
  have hg1 := (hL4.sub (tendsto_const_nhds (x := gT1 T 0))).div_const (12 : ℝ)
  have hlim := ((((hL1.add hL2).add (tendsto_const_nhds (x := bigPsi T (5 / 2)))).sub hg0).sub
    hg1).add (tendsto_const_nhds (x := 9 / (100 * T ^ 2)))
  have hval : T * Real.eulerMascheroniConstant + (-T - T / 2 * Real.log 4) + bigPsi T (5 / 2) -
      (gT T 0 + 0) / 2 - (0 - gT1 T 0) / 12 + 9 / (100 * T ^ 2) =
      Real.eulerMascheroniConstant * T + phiT T + 9 / (100 * T ^ 2) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have ha : T / (5 / 2) = 2 * T / 5 := by ring
    have ha' : T / (2 * 0 + 5 / 2) = 2 * T / 5 := by ring
    have hb : (5 / 2 : ℝ) ^ 2 + T ^ 2 = T ^ 2 + 25 / 4 := by ring
    have hb' : (2 * 0 + 5 / 2 : ℝ) ^ 2 + T ^ 2 = T ^ 2 + 25 / 4 := by ring
    simp only [bigPsi, gT, gT1, phiT, h4, ha, ha', hb, hb']
    field_simp
    ring
  rw [hval] at hlim
  have hS' : Tendsto (fun N => ∑ j ∈ Finset.range (N + 1),
      (T / ((j : ℝ) + 1) - 2 * Real.arctan (T / (2 * (j : ℝ) + 5 / 2)))) atTop (𝓝 S) :=
    hS.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto hS' hlim (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  exact hpart N hN

/-! #### Argument principle and the gamma term -/

/-- (A1) Argument principle for an entire function on a rectangle. -/
private theorem rectIntegral_logDeriv_eq_sum_order {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z w : ℂ} (hre : z.re < w.re) (him : z.im < w.im)
    (hbd : ∀ s ∈ Icc z.re w.re ×ℂ Icc z.im w.im,
      s ∉ Ioo z.re w.re ×ℂ Ioo z.im w.im → f s ≠ 0) :
    rectIntegral (logDeriv f) z w =
      2 * π * I * ((∑ᶠ ρ ∈ (Ioo z.re w.re ×ℂ Ioo z.im w.im) ∩ f ⁻¹' {0},
        (analyticOrderAt f ρ).toNat : ℕ) : ℂ) := by
  set R := Icc z.re w.re ×ℂ Icc z.im w.im with hR
  set O := Ioo z.re w.re ×ℂ Ioo z.im w.im with hO
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hOR : ∀ u ∈ O, u ∈ R := fun u hu => ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
  have hzR : z ∈ R := ⟨⟨le_rfl, hre.le⟩, ⟨le_rfl, him.le⟩⟩
  have hzO : z ∉ O := fun h => lt_irrefl _ h.1.1
  have hfa : ∀ u, AnalyticAt ℂ f u := fun u => hf.analyticAt u
  have hordtop : ∀ u, analyticOrderAt f u ≠ ⊤ := by
    intro u h
    rw [AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero u hfa] at h
    exact hbd z hzR hzO (by rw [h]; rfl)
  have hmero : MeromorphicOn f R := fun u _ => (hfa u).meromorphicAt
  have hmord : ∀ u : R, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(hfa u).meromorphicOrderAt_eq, Ne, ENat.map_eq_top_iff]
    exact hordtop u
  set D := MeromorphicOn.divisor f R with hD
  have hDfin : D.support.Finite := D.finiteSupport hRc
  obtain ⟨g, hg, hg0, hfg⟩ := hmero.extract_zeros_poles hmord hDfin
  have hDval : ∀ u ∈ R, D u = ((analyticOrderAt f u).toNat : ℤ) := by
    intro u hu
    rw [hD, MeromorphicOn.divisor_apply hmero hu, (hfa u).meromorphicOrderAt_eq]
    induction h : analyticOrderAt f u using ENat.recTopCoe with
    | top => exact absurd h (hordtop u)
    | coe n => simp
  have hDout : ∀ u ∉ R, D u = 0 := fun u hu => D.apply_eq_zero_of_notMem hu
  have hDnonneg : ∀ u, 0 ≤ D u := by
    intro u
    by_cases huR : u ∈ R
    · rw [hDval u huR]
      positivity
    · rw [hDout u huR]
  have hDpos : ∀ u, D u ≠ 0 → u ∈ O ∧ f u = 0 := by
    intro u hu
    have huR : u ∈ R := by
      by_contra h
      exact hu (hDout u h)
    have hfu : f u = 0 := by
      by_contra hne
      apply hu
      rw [hDval u huR, analyticOrderAt_eq_zero.mpr (Or.inr hne)]
      rfl
    refine ⟨?_, hfu⟩
    by_contra hO'
    exact hbd u huR hO' hfu
  set S := hDfin.toFinset with hS
  have hmemS : ∀ u, u ∈ S ↔ D u ≠ 0 := fun u => by simp [hS]
  have hSO : ∀ u ∈ S, u ∈ O := fun u hu => (hDpos u ((hmemS u).1 hu)).1
  set n : ℂ → ℕ := fun u => (D u).toNat with hn
  set P : ℂ → ℂ := fun x => ∏ u ∈ S, (x - u) ^ n u with hP
  have hPeq : ∀ x, (∏ᶠ u, (· - u) ^ D u : ℂ → ℂ) x = P x := by
    intro x
    rw [Function.FactorizedRational.finprod_eq_fun hDfin]
    simp only [hP]
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · refine Finset.prod_congr rfl fun u _ => ?_
      simp only [hn]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnonneg u)]
    · intro u hu
      rw [Finset.mem_coe, hmemS]
      intro h0
      apply hu
      simp [h0]
  have hPd : Differentiable ℂ P := by
    simp only [hP]
    fun_prop
  have hbdry : ∀ s ∈ R, s ∉ O →
      logDeriv f s = (∑ u ∈ S, (n u : ℂ) * (1 / (s - u))) + logDeriv g s := by
    intro s hsR hsO
    have hsu : ∀ u ∈ S, s - u ≠ 0 := fun u hu h => hsO (by
      rw [sub_eq_zero] at h
      rw [h]
      exact hSO u hu)
    have hacc : ∃ᶠ x in 𝓝[≠] s, x ∈ R := by
      set c : ℂ := (((z.re + w.re) / 2 : ℝ) : ℂ) + (((z.im + w.im) / 2 : ℝ) : ℂ) * I with hc
      have hcre : c.re = (z.re + w.re) / 2 := by simp [hc]
      have hcim : c.im = (z.im + w.im) / 2 := by simp [hc]
      have hcO : c ∈ O := ⟨⟨by rw [hcre]; linarith, by rw [hcre]; linarith⟩,
        ⟨by rw [hcim]; linarith, by rw [hcim]; linarith⟩⟩
      have hcs : c - s ≠ 0 := fun h => hsO (by
        rw [sub_eq_zero] at h
        rw [← h]
        exact hcO)
      have htend : Tendsto (fun t : ℝ => s + (t : ℂ) * (c - s)) (𝓝[>] 0) (𝓝[≠] s) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have hcont : Continuous (fun t : ℝ => s + (t : ℂ) * (c - s)) := by fun_prop
          have := hcont.tendsto 0
          simp only [ofReal_zero, zero_mul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          intro h
          have h' : (t : ℂ) * (c - s) = 0 := by
            have h'' : s + (t : ℂ) * (c - s) = s := h
            linear_combination h''
          rcases mul_eq_zero.1 h' with h1 | h1
          · exact (ne_of_gt (show (0 : ℝ) < t from ht)) (by exact_mod_cast h1)
          · exact hcs h1
      refine htend.frequently (Eventually.frequently ?_)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      obtain ⟨⟨hs1, hs2⟩, ⟨hs3, hs4⟩⟩ := hsR
      obtain ⟨ht0, ht1⟩ := ht
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [add_re, add_im, mul_re, mul_im, ofReal_re,
        ofReal_im, sub_re, sub_im, zero_mul, sub_zero, add_zero] <;>
        nlinarith [mul_nonneg ht0.le (sub_nonneg.2 hs1), mul_nonneg ht0.le (sub_nonneg.2 hs2),
          mul_nonneg ht0.le (sub_nonneg.2 hs3), mul_nonneg ht0.le (sub_nonneg.2 hs4)]
    have hPg : AnalyticAt ℂ (fun x => P x * g x) s := (hPd.analyticAt s).mul (hg s hsR)
    have hev : f =ᶠ[𝓝 s] fun x => P x * g x := by
      refine ((hfa s).frequently_eq_iff_eventually_eq hPg).1 ?_
      have h1 : ∀ᶠ x in 𝓝[≠] s, x ∈ R → f x = P x * g x := by
        have h2 := (mem_codiscreteWithin.1 hfg) s hsR
        rw [Filter.disjoint_principal_right] at h2
        filter_upwards [h2] with x hx hxR
        have h3 : f x = ((∏ᶠ u, (· - u) ^ D u : ℂ → ℂ) • g) x := by
          by_contra hne
          exact hx ⟨hxR, hne⟩
        rw [h3, Pi.smul_apply', smul_eq_mul, hPeq]
      exact (hacc.and_eventually h1).mono fun x hx => hx.2 hx.1
    have hgs : g s ≠ 0 := hg0 ⟨s, hsR⟩
    have hPs : P s ≠ 0 := by
      simp only [hP]
      exact Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (hsu u hu)
    rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
      show (fun x => P x * g x) = P * g from rfl,
      logDeriv_mul s hPs hgs (hPd s) (hg s hsR).differentiableAt]
    congr 1
    simp only [hP]
    rw [logDeriv_fun_prod (f := fun u x => (x - u) ^ n u) (fun u hu => pow_ne_zero _ (hsu u hu))
      (fun u _ => by fun_prop)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [logDeriv_fun_pow (by fun_prop) (n u), logDeriv_apply]
    simp
  have hRint : ∀ u ∈ S, RectIntegrable (fun s => (n u : ℂ) * (1 / (s - u))) z w := by
    intro u hu
    apply rectIntegrable_of_continuousAt hre.le him.le
    intro s _ hsO
    have hsu : s - u ≠ 0 := fun h => hsO (by
      rw [sub_eq_zero] at h
      rw [h]
      exact hSO u hu)
    fun_prop (disch := assumption)
  have hsumint : RectIntegrable (fun s => ∑ u ∈ S, (n u : ℂ) * (1 / (s - u))) z w := by
    apply rectIntegrable_of_continuousAt hre.le him.le
    intro s _ hsO
    refine tendsto_finsetSum S fun u hu => ?_
    have hsu : s - u ≠ 0 := fun h => hsO (by
      rw [sub_eq_zero] at h
      rw [h]
      exact hSO u hu)
    have : ContinuousAt (fun s => (n u : ℂ) * (1 / (s - u))) s := by
      fun_prop (disch := assumption)
    exact this
  have hgint : RectIntegrable (logDeriv g) z w :=
    rectIntegrable_of_continuousAt hre.le him.le fun s hs _ =>
      continuousAt_logDeriv (hg s hs) (hg0 ⟨s, hs⟩)
  have hcg : rectIntegral (logDeriv g) z w = 0 := by
    apply rectIntegral_eq_zero_of_differentiableOn hre.le him.le
    intro s hs
    have h : logDeriv g = fun x => deriv g x / g x := funext fun x => logDeriv_apply _ _
    rw [h]
    exact ((hg s hs).deriv.differentiableAt.div (hg s hs).differentiableAt
      (hg0 ⟨s, hs⟩)).differentiableWithinAt
  have hset : O ∩ f ⁻¹' {0} = (S : Set ℂ) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Finset.mem_coe, hmemS]
    constructor
    · rintro ⟨huO, hfu⟩ hD0
      rw [hDval u (hOR u huO)] at hD0
      have h0 : (analyticOrderAt f u).toNat = 0 := by exact_mod_cast hD0
      have hne0 : analyticOrderAt f u ≠ 0 := by
        rw [Ne, analyticOrderAt_eq_zero]
        push Not
        exact ⟨hfa u, hfu⟩
      exact hne0 ((ENat.toNat_eq_zero.1 h0).resolve_right (hordtop u))
    · intro hD0
      exact hDpos u hD0
  have hnval : ∀ u ∈ S, n u = (analyticOrderAt f u).toNat := by
    intro u hu
    simp only [hn]
    rw [hDval u (hOR u (hSO u hu)), Int.toNat_natCast]
  rw [rectIntegral_congr hre.le him.le hbdry, rectIntegral_add hsumint hgint, hcg, add_zero,
    rectIntegral_finset_sum S hRint, hset, finsum_mem_coe_finset, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [rectIntegral_const_mul, rectIntegral_inv_sub (hSO u hu), hnval u hu]
  ring

/-- (A2) Symmetry of `ξ'/ξ`: the rectangle `[-1, 2] × [-T, T]` reduces to the path. -/
private theorem rectIntegral_logDeriv_riemannXi {T : ℝ} (hT' : NotOrdinate T) :
    rectIntegral (logDeriv RiemannXi.riemannXi) (-1 - T * I) (2 + T * I) =
      4 * I * ((pathIntegral (logDeriv RiemannXi.riemannXi) T).im : ℂ) := by
  set F := logDeriv RiemannXi.riemannXi with hF
  have hF1 : ∀ s, F (1 - s) = -F s := logDeriv_riemannXi_one_sub
  have hFc : ∀ s, F (conj s) = conj (F s) := logDeriv_riemannXi_conj
  have hV1 : IntervalIntegrable (fun y : ℝ => F (2 + y * I)) volume (-T) 0 :=
    intervalIntegrable_logDeriv_riemannXi (by fun_prop) fun t _ =>
      riemannXi_ne_zero_of_re (Or.inr (by simp))
  have hV2 : IntervalIntegrable (fun y : ℝ => F (2 + y * I)) volume 0 T :=
    intervalIntegrable_logDeriv_riemannXi (by fun_prop) fun t _ =>
      riemannXi_ne_zero_of_re (Or.inr (by simp))
  have hH1 : IntervalIntegrable (fun x : ℝ => F (x + T * I)) volume (-1) (1 / 2) :=
    intervalIntegrable_logDeriv_riemannXi (by fun_prop) fun t _ =>
      riemannXi_ne_zero_of_im hT' (Or.inl (by simp))
  have hH2 : IntervalIntegrable (fun x : ℝ => F (x + T * I)) volume (1 / 2) 2 :=
    intervalIntegrable_logDeriv_riemannXi (by fun_prop) fun t _ =>
      riemannXi_ne_zero_of_im hT' (Or.inl (by simp))
  set V := ∫ y in (0 : ℝ)..T, F (2 + y * I) with hV
  set H := ∫ x in (1 / 2 : ℝ)..2, F (x + T * I) with hH
  have hright : ∫ y in (-T)..T, F (2 + y * I) = conj V + V := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hV1 hV2]
    congr 1
    have h1 : ∫ y in (-T)..0, F (2 + y * I) = ∫ y in (0 : ℝ)..T, F (2 + ((-y : ℝ) : ℂ) * I) := by
      rw [intervalIntegral.integral_comp_neg (fun y : ℝ => F (2 + y * I))]
      simp
    rw [h1, ← intervalIntegral_conj]
    congr 1
    funext y
    rw [← hFc]
    congr 1
    apply Complex.ext <;> simp
  have hleft : ∫ y in (-T)..T, F (-1 + y * I) = -(conj V + V) := by
    have h1 : (fun y : ℝ => F (-1 + y * I)) = fun y : ℝ => -conj (F (2 + y * I)) := by
      funext y
      rw [← hFc, ← hF1]
      congr 1
      apply Complex.ext <;> simp; norm_num
    rw [h1, intervalIntegral.integral_neg, intervalIntegral_conj, hright, map_add, conj_conj,
      add_comm]
  have htop : ∫ x in (-1 : ℝ)..2, F (x + T * I) = -conj H + H := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hH1 hH2]
    congr 1
    have h1 : ∫ x in (-1 : ℝ)..(1 / 2), F (x + T * I) =
        ∫ x in (1 / 2 : ℝ)..2, F (((1 - x : ℝ) : ℂ) + T * I) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => F (x + T * I)) 1]
      norm_num
    have h2 : (fun x : ℝ => F (((1 - x : ℝ) : ℂ) + T * I)) =
        fun x : ℝ => -conj (F (x + T * I)) := by
      funext x
      rw [← hFc, ← hF1]
      congr 1
      apply Complex.ext <;> simp
    rw [h1, h2, intervalIntegral.integral_neg, intervalIntegral_conj]
  have hbot : ∫ x in (-1 : ℝ)..2, F (x + ((-T : ℝ) : ℂ) * I) = conj (-conj H + H) := by
    rw [← htop, ← intervalIntegral_conj]
    congr 1
    funext x
    rw [← hFc]
    congr 1
    apply Complex.ext <;> simp
  have e1 : (-1 - T * I).re = -1 := by simp
  have e2 : (-1 - T * I).im = -T := by simp
  have e3 : (2 + T * I).re = 2 := by simp
  have e4 : (2 + T * I).im = T := by simp
  unfold rectIntegral pathIntegral
  rw [e1, e2, e3, e4, hbot]
  have e5 : ∫ y in (-T)..T, F (((2 : ℝ) : ℂ) + y * I) = conj V + V := by
    rw [← hright]
    norm_num
  have e6 : ∫ y in (-T)..T, F (((-1 : ℝ) : ℂ) + y * I) = -(conj V + V) := by
    rw [← hleft]
    norm_num
  rw [e5, e6, htop, ← hV, ← hH]
  apply Complex.ext <;> simp; ring

/-- (A3) The zeros of `ξ` in `(-1, 2) × (-T, T)` count at least `2 N(T)`. -/
private theorem two_mul_zetaZeroCount_le {T : ℝ} (hT' : NotOrdinate T) :
    2 * zetaZeroCount T ≤
      ∑ᶠ ρ ∈ (Ioo (-1 : ℝ) 2 ×ℂ Ioo (-T) T) ∩ RiemannXi.riemannXi ⁻¹' {0},
        (analyticOrderAt RiemannXi.riemannXi ρ).toNat := by
  set U := riemannZetaZeros ∩ {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T} with hU
  set W := (Ioo (-1 : ℝ) 2 ×ℂ Ioo (-T) T) ∩ RiemannXi.riemannXi ⁻¹' {0} with hW
  set g : ℂ → ℕ := fun ρ => (analyticOrderAt RiemannXi.riemannXi ρ).toNat with hg
  have hUfin : U.Finite := zetaZeroSet_finite T
  have hVfin : (starRingEnd ℂ '' U).Finite := hUfin.image _
  have hWfin : W.Finite := by
    refine ((isCompact_Icc.reProdIm isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (-T) T)).inter_riemannZetaZeros_finite).subset ?_
    rintro ρ ⟨⟨_, him⟩, hρ⟩
    have hξ : RiemannXi.riemannXi ρ = 0 := hρ
    obtain ⟨h0, h1⟩ := RiemannXi.riemannXi_mem_strip hξ
    exact ⟨⟨⟨h0.le, h1.le⟩, ⟨him.1.le, him.2.le⟩⟩, (riemannXi_eq_zero_iff h0 h1).mp hξ⟩
  have hUW : U ⊆ W := by
    rintro ρ ⟨hρ, h0, h1, hpos, hle⟩
    have hlt : ρ.im < T := lt_of_le_of_ne hle (hT' ρ hρ h0 h1)
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, hlt⟩⟩, (riemannXi_eq_zero_iff h0 h1).mpr hρ⟩
  have hVW : starRingEnd ℂ '' U ⊆ W := by
    rintro _ ⟨ρ, ⟨hρ, h0, h1, hpos, hle⟩, rfl⟩
    have hlt : ρ.im < T := lt_of_le_of_ne hle (hT' ρ hρ h0 h1)
    have hζ : riemannZeta (conj ρ) = 0 := by
      rw [riemannZeta_conj, (show riemannZeta ρ = 0 from hρ), map_zero]
    refine ⟨⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩, ?_⟩
    exact (riemannXi_eq_zero_iff (by simpa using h0) (by simpa using h1)).mpr hζ
  have hdisj : Disjoint U (starRingEnd ℂ '' U) := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, _, _, hpos, _⟩ ⟨σ, ⟨_, _, _, hσ, _⟩, hσρ⟩
    have : ρ.im = -σ.im := by rw [← hσρ]; simp
    linarith
  have hord : ∀ ρ ∈ U, (WithTop.untopD 0 (meromorphicOrderAt riemannZeta ρ)).toNat = g ρ := by
    rintro ρ ⟨_, h0, h1, _, _⟩
    have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
    simp only [hg]
    rw [analyticOrderAt_riemannXi h0 h1, untopD_meromorphicOrderAt_riemannZeta hρ1]
  have hord' : ∀ ρ ∈ U, g (conj ρ) = g ρ := by
    rintro ρ ⟨_, h0, h1, _, _⟩
    have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
    have hc0 : 0 < (conj ρ).re := by simpa using h0
    have hc1 : (conj ρ).re < 1 := by simpa using h1
    simp only [hg]
    rw [analyticOrderAt_riemannXi hc0 hc1, analyticOrderAt_riemannXi h0 h1,
      analyticOrderAt_conj riemannZeta_conj (analyticAt_riemannZeta hρ1)]
  have hN : zetaZeroCount T = ∑ᶠ ρ ∈ U, g ρ := by
    rw [zetaZeroCount_eq_finsum]
    exact finsum_mem_congr rfl hord
  have hsplit : W = (U ∪ starRingEnd ℂ '' U) ∪ (W \ (U ∪ starRingEnd ℂ '' U)) :=
    (Set.union_sdiff_cancel (Set.union_subset hUW hVW)).symm
  have hsum : ∑ᶠ ρ ∈ W, g ρ =
      (∑ᶠ ρ ∈ U, g ρ + ∑ᶠ ρ ∈ U, g (conj ρ)) + ∑ᶠ ρ ∈ W \ (U ∪ starRingEnd ℂ '' U), g ρ := by
    conv_lhs => rw [hsplit]
    rw [finsum_mem_union disjoint_sdiff_right (hUfin.union hVfin) (hWfin.subset sdiff_subset),
      finsum_mem_union hdisj hUfin hVfin, finsum_mem_image (starRingEnd ℂ).injective.injOn]
  have hconj : ∑ᶠ ρ ∈ U, g (conj ρ) = ∑ᶠ ρ ∈ U, g ρ := finsum_mem_congr rfl hord'
  change 2 * zetaZeroCount T ≤ ∑ᶠ ρ ∈ W, g ρ
  rw [hsum, hconj, hN]
  omega

/-- (A4) `ξ` has no zero on the boundary of `[-1, 2] × [-T, T]`. -/
private theorem riemannXi_ne_zero_of_mem_boundary {T : ℝ} (hT' : NotOrdinate T) (s : ℂ)
    (hs : s ∈ Icc (-1 - T * I).re (2 + T * I).re ×ℂ Icc (-1 - T * I).im (2 + T * I).im)
    (hs' : s ∉ Ioo (-1 - T * I).re (2 + T * I).re ×ℂ Ioo (-1 - T * I).im (2 + T * I).im) :
    RiemannXi.riemannXi s ≠ 0 := by
  intro hξ
  obtain ⟨h0, h1⟩ := RiemannXi.riemannXi_mem_strip hξ
  have hζ : riemannZeta s = 0 := (riemannXi_eq_zero_iff h0 h1).mp hξ
  simp only [mem_reProdIm, mem_Icc, mem_Ioo] at hs hs'
  norm_num at hs hs'
  have him : s.im = T ∨ s.im = -T := by
    by_contra h
    push Not at h
    have h₁ := hs' (by linarith) (by linarith) (lt_of_le_of_ne hs.2.1 (Ne.symm h.2))
    have h₂ := lt_of_le_of_ne hs.2.2 h.1
    linarith
  rcases him with h | h
  · exact hT' s hζ h0 h1 h
  · refine hT' (starRingEnd ℂ s) (by rw [riemannZeta_conj, hζ, map_zero]) (by simpa using h0)
      (by simpa using h1) ?_
    simp [h]

/-- (B) `ξ'/ξ = 1/s + 1/(s - 1) + Γℝ'/Γℝ + ζ'/ζ` integrated along the path. -/
private theorem im_pathIntegral_logDeriv_riemannXi {T : ℝ} (hT : 0 < T) (hT' : NotOrdinate T) :
    (pathIntegral (logDeriv RiemannXi.riemannXi) T).im =
      π + (pathIntegral (logDeriv Gammaℝ) T).im + (pathIntegral (logDeriv riemannZeta) T).im := by
  have hpt1 : ∀ t : ℝ, 0 < (2 + t * I : ℂ).re ∧ (2 + t * I : ℂ) ≠ 1 ∧
      riemannZeta (2 + t * I) ≠ 0 := by
    intro t
    refine ⟨by simp, fun h => by simpa using congrArg Complex.re h, ?_⟩
    exact riemannZeta_ne_zero_of_one_le_re (by simp)
  have hpt2 : ∀ σ ∈ uIcc (1 / 2 : ℝ) 2, 0 < (σ + T * I : ℂ).re ∧ (σ + T * I : ℂ) ≠ 1 ∧
      riemannZeta (σ + T * I) ≠ 0 := by
    intro σ hσ
    rw [uIcc_of_le (by norm_num)] at hσ
    have hre : (σ + T * I : ℂ).re = σ := by simp
    refine ⟨by rw [hre]; linarith [hσ.1], fun h => by simpa [hT.ne'] using congrArg Complex.im h,
      fun hζ => ?_⟩
    rcases lt_or_ge σ 1 with h1 | h1
    · exact hT' _ hζ (by rw [hre]; linarith [hσ.1]) (by rw [hre]; exact h1) (by simp)
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [hre]; exact h1) hζ
  have hP : PathIntegrable (fun s => 1 / s + 1 / (s - 1)) T := by
    have hc : ∀ s : ℂ, 0 < s.re → s ≠ 1 → ContinuousAt (fun s => 1 / s + 1 / (s - 1)) s := by
      intro s hs hs1
      have hs0 : s ≠ 0 := by rintro rfl; simp at hs
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      fun_prop (disch := assumption)
    exact pathIntegrable_of_continuousAt (fun t _ => hc _ (hpt1 t).1 (hpt1 t).2.1)
      (fun σ hσ => hc _ (hpt2 σ hσ).1 (hpt2 σ hσ).2.1)
  have hG : PathIntegrable (logDeriv Gammaℝ) T :=
    pathIntegrable_of_continuousAt
      (fun t _ => continuousAt_logDeriv (analyticAt_Gammaℝ (hpt1 t).1)
        (Gammaℝ_ne_zero_of_re_pos (hpt1 t).1))
      (fun σ hσ => continuousAt_logDeriv (analyticAt_Gammaℝ (hpt2 σ hσ).1)
        (Gammaℝ_ne_zero_of_re_pos (hpt2 σ hσ).1))
  have hZ : PathIntegrable (logDeriv riemannZeta) T :=
    pathIntegrable_of_continuousAt
      (fun t _ => continuousAt_logDeriv (analyticAt_riemannZeta (hpt1 t).2.1) (hpt1 t).2.2)
      (fun σ hσ => continuousAt_logDeriv (analyticAt_riemannZeta (hpt2 σ hσ).2.1)
        (hpt2 σ hσ).2.2)
  have hsplit : pathIntegral (logDeriv RiemannXi.riemannXi) T =
      pathIntegral (fun s => ((1 / s + 1 / (s - 1)) + logDeriv Gammaℝ s) +
        logDeriv riemannZeta s) T :=
    pathIntegral_congr (fun t _ => logDeriv_riemannXi_eq (hpt1 t).1 (hpt1 t).2.1 (hpt1 t).2.2)
      (fun σ hσ => logDeriv_riemannXi_eq (hpt2 σ hσ).1 (hpt2 σ hσ).2.1 (hpt2 σ hσ).2.2)
  rw [hsplit, pathIntegral_add (hP.add hG) hZ, pathIntegral_add hP hG, add_im, add_im,
    im_pathIntegral_inv_add_inv hT]

/-- A function commuting with conjugation has a logarithmic derivative commuting with it. -/
private theorem logDeriv_conj_of_conj {G : ℂ → ℂ} (hG : ∀ s, G (conj s) = conj (G s)) (s : ℂ) :
    logDeriv G (conj s) = conj (logDeriv G s) := by
  have hfun : (conj ∘ G ∘ conj) = G := by
    funext x
    simp [Function.comp, hG]
  have hd : deriv G (conj s) = conj (deriv G s) := by
    have h := congrFun (deriv_conj_conj (f := G)) (conj s)
    rw [hfun] at h
    simpa using h
  rw [logDeriv_apply, logDeriv_apply, hd, hG, map_div₀]

/-- `Γℝ'/Γℝ = -(log π)/2 + ψ(s/2)/2` on the right half-plane. -/
private theorem logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(1 / 2) * log π + (1 / 2) * digamma (s / 2) := by
  have hs2 : 0 < (s / 2).re := by simp; linarith
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hc : (π : ℂ) ^ (-s / 2) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hπ)
  have hfun : Gammaℝ = (fun x : ℂ => (π : ℂ) ^ (-x / 2)) * (Gamma ∘ fun x : ℂ => x / 2) := by
    funext x
    simp [Gammaℝ_def, Function.comp]
  have hd1 : HasDerivAt (fun x : ℂ => (π : ℂ) ^ (-x / 2)) ((π : ℂ) ^ (-s / 2) * log π * (-1 / 2))
      s := by
    have := ((hasDerivAt_id s).neg.div_const 2).const_cpow (c := (π : ℂ)) (Or.inl hπ)
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  have hGd : DifferentiableAt ℂ Gamma (s / 2) := by
    apply differentiableAt_Gamma
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    linarith [hs2, (by positivity : (0 : ℝ) ≤ m)]
  have hdiv : DifferentiableAt ℂ (fun x : ℂ => x / 2) s := by fun_prop
  have hG0 : (Gamma ∘ fun x : ℂ => x / 2) s ≠ 0 := by
    simpa using Gamma_ne_zero_of_re_pos hs2
  have hderiv : deriv (fun x : ℂ => x / 2) s = 1 / 2 := by
    simpa using ((hasDerivAt_id s).div_const 2).deriv
  rw [hfun, logDeriv_mul s hc hG0 hd1.differentiableAt (hGd.comp s hdiv),
    logDeriv_comp (f := Gamma) (g := fun x : ℂ => x / 2) hGd hdiv, hderiv, ← digamma_def,
    logDeriv_apply, hd1.deriv]
  have hsimp : (π : ℂ) ^ (-s / 2) * log π * (-1 / 2) / (π : ℂ) ^ (-s / 2) = log π * (-1 / 2) := by
    field_simp
  simp only [hsimp]
  ring

/-- (C1) The theta integral, moved to the line `Re s = 1/2`. -/
private theorem im_pathIntegral_logDeriv_Gammaℝ {T : ℝ} (hT : 0 ≤ T) :
    (pathIntegral (logDeriv Gammaℝ) T).im =
      ∫ t in (0 : ℝ)..T, (logDeriv Gammaℝ (1 / 2 + t * I)).re := by
  set F := logDeriv Gammaℝ with hF
  have hcont : ∀ s : ℂ, 0 < s.re → ContinuousAt F s := fun s hs =>
    continuousAt_logDeriv (analyticAt_Gammaℝ hs) (Gammaℝ_ne_zero_of_re_pos hs)
  have hdiffAt : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ F s := by
    intro s hs
    have h : F = fun x => deriv Gammaℝ x / Gammaℝ x := funext fun x => logDeriv_apply _ _
    rw [h]
    exact ((analyticAt_Gammaℝ hs).deriv.differentiableAt).div
      (analyticAt_Gammaℝ hs).differentiableAt (Gammaℝ_ne_zero_of_re_pos hs)
  have hz1 : ((1 / 2 : ℂ)).re < (2 + T * I).re := by norm_num
  have hz2 : ((1 / 2 : ℂ)).im ≤ (2 + T * I).im := by simpa using hT
  have hrect := rectIntegral_eq_zero_of_differentiableOn hz1.le hz2 (fun s hs =>
    (hdiffAt s (by
      obtain ⟨⟨h1, _⟩, _⟩ := hs
      have : (1 / 2 : ℝ) ≤ s.re := by simpa using h1
      linarith)).differentiableWithinAt)
  unfold rectIntegral at hrect
  have e1 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have e2 : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have e3 : (2 + T * I).re = 2 := by simp
  have e4 : (2 + T * I).im = T := by simp
  rw [e1, e2, e3, e4] at hrect
  have hreal : ∀ x : ℝ, 0 < x → (F (x : ℂ)).im = 0 := by
    intro x hx
    have h := logDeriv_conj_of_conj Gammaℝ_conj (x : ℂ)
    rw [conj_ofReal] at h
    exact conj_eq_iff_im.1 h.symm
  have hI1 : IntervalIntegrable (fun t : ℝ => F (1 / 2 + t * I)) volume 0 T :=
    ContinuousOn.intervalIntegrable fun t _ =>
      ((hcont _ (by simp)).comp (f := fun t : ℝ => (1 / 2 : ℂ) + t * I) (x := t)
        (by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℂ) + t * I).continuousAt
        ).continuousWithinAt
  have hI2 : IntervalIntegrable (fun x : ℝ => F (x + (0 : ℝ) * I)) volume (1 / 2) 2 :=
    ContinuousOn.intervalIntegrable fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      exact ((hcont _ (by simp; linarith [hx.1])).comp (f := fun x : ℝ => (x : ℂ) + (0 : ℝ) * I)
        (x := x) (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (0 : ℝ) * I).continuousAt
        ).continuousWithinAt
  have hpath : pathIntegral F T = I * (∫ t in (0 : ℝ)..T, F (((1 / 2 : ℝ) : ℂ) + t * I)) -
      ∫ x in (1 / 2 : ℝ)..2, F (x + (0 : ℝ) * I) := by
    unfold pathIntegral
    have h2 : ∫ t in (0 : ℝ)..T, F (2 + t * I) = ∫ y in (0 : ℝ)..T, F (((2 : ℝ) : ℂ) + y * I) := by
      norm_num
    rw [h2]
    linear_combination hrect
  have him0 : (∫ x in (1 / 2 : ℝ)..2, F (x + (0 : ℝ) * I)).im = 0 := by
    have h := intervalIntegral.intervalIntegral_im hI2
    simp only [RCLike.im_to_complex] at h
    rw [← h]
    have : ∀ x ∈ uIcc (1 / 2 : ℝ) 2, (F (x + (0 : ℝ) * I)).im = 0 := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      simpa using hreal x (by linarith [hx.1])
    rw [intervalIntegral.integral_congr this]
    simp
  rw [hpath, sub_im, him0, sub_zero, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
  have hcast : ∀ t : ℝ, (((1 / 2 : ℝ) : ℂ) + t * I) = (1 / 2 + t * I : ℂ) := by
    intro t
    push_cast
    ring
  simp only [hcast]
  have hre := intervalIntegral.intervalIntegral_re hI1
  simp only [RCLike.re_to_complex] at hre
  exact hre.symm

/-- The polynomial whose nonnegativity closes the final elementary inequality. -/
private theorem poly_nonneg {T : ℝ} (hT : 2718 / 1000 ≤ T) :
    0 ≤ 263 / 25 * T ^ 10 - 54 / 25 * T ^ 9 + 2555 / 24 * T ^ 8 - 45 / 2 * T ^ 7 +
      8975 / 32 * T ^ 6 - 225 / 4 * T ^ 5 - 78125 / 112 * T ^ 4 - 12890625 / 896 * T ^ 2 -
      146484375 / 1792 := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, T = 2718 / 1000 + s ^ 2 :=
    ⟨Real.sqrt (T - 2718 / 1000), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  subst hs
  ring_nf
  positivity

/-- The final elementary inequality for the digamma integral. -/
private theorem phiT_bound {T : ℝ} (hT : Real.exp 1 ≤ T) :
    phiT T + 9 / (100 * T ^ 2) - 2 * Real.arctan (2 * T) ≤
      T * Real.log (T / (2 * Real.exp 1)) - π / 4 + 12 / (25 * T) := by
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have he : (2718 / 1000 : ℝ) ≤ T := le_trans (le_trans (by norm_num) Real.exp_one_gt_d9.le) hT
  have hA : Real.arctan (2 * T / 5) = π / 2 - Real.arctan (5 / (2 * T)) := by
    have := Real.arctan_inv_of_pos (show 0 < 2 * T / 5 by positivity)
    rw [show (2 * T / 5)⁻¹ = 5 / (2 * T) by field_simp] at this
    linarith
  have hB : Real.arctan (2 * T) = π / 2 - Real.arctan (1 / (2 * T)) := by
    have := Real.arctan_inv_of_pos (show 0 < 2 * T by positivity)
    rw [show (2 * T)⁻¹ = 1 / (2 * T) by ring] at this
    linarith
  have hL : Real.log (T ^ 2 + 25 / 4) = 2 * Real.log T + Real.log (1 + 25 / (4 * T ^ 2)) := by
    rw [show T ^ 2 + 25 / 4 = T ^ 2 * (1 + 25 / (4 * T ^ 2)) by field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hL2 : Real.log (T / (2 * Real.exp 1)) = Real.log T - Real.log 2 - 1 := by
    rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp]
    ring
  have b1 := arctan_ge_poly (show 0 ≤ 5 / (2 * T) by positivity)
  have b2 := arctan_le_self_of_nonneg (show 0 ≤ 1 / (2 * T) by positivity)
  have b3 := mul_le_mul_of_nonneg_left (log_one_add_le_pade (show 0 ≤ 25 / (4 * T ^ 2) by
    positivity)) (show 0 ≤ T / 2 by positivity)
  have key : -(3 / 2) * (5 / (2 * T) - (5 / (2 * T)) ^ 3 / 3 + (5 / (2 * T)) ^ 5 / 5 -
      (5 / (2 * T)) ^ 7 / 7) + T / 2 * (25 / (4 * T ^ 2) * (6 + 25 / (4 * T ^ 2)) /
      (6 + 4 * (25 / (4 * T ^ 2)))) + 2 * (1 / (2 * T)) - T / (3 * (T ^ 2 + 25 / 4)) +
      9 / (100 * T ^ 2) - 12 / (25 * T) ≤ 0 := by
    have hQ := poly_nonneg he
    have hEq : -(3 / 2) * (5 / (2 * T) - (5 / (2 * T)) ^ 3 / 3 + (5 / (2 * T)) ^ 5 / 5 -
        (5 / (2 * T)) ^ 7 / 7) + T / 2 * (25 / (4 * T ^ 2) * (6 + 25 / (4 * T ^ 2)) /
        (6 + 4 * (25 / (4 * T ^ 2)))) + 2 * (1 / (2 * T)) - T / (3 * (T ^ 2 + 25 / 4)) +
        9 / (100 * T ^ 2) - 12 / (25 * T) =
        -(263 / 25 * T ^ 10 - 54 / 25 * T ^ 9 + 2555 / 24 * T ^ 8 - 45 / 2 * T ^ 7 +
          8975 / 32 * T ^ 6 - 225 / 4 * T ^ 5 - 78125 / 112 * T ^ 4 - 12890625 / 896 * T ^ 2 -
          146484375 / 1792) / (T ^ 7 * (6 * T ^ 2 + 25) * (4 * T ^ 2 + 25)) := by
      have h1 : 6 * T ^ 2 + 25 ≠ 0 := by positivity
      have h2 : 4 * T ^ 2 + 25 ≠ 0 := by positivity
      have h3 : T ^ 2 + 25 / 4 ≠ 0 := by positivity
      have h4 : 6 + 4 * (25 / (4 * T ^ 2)) ≠ 0 := by positivity
      field_simp
      ring
    rw [hEq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hQ) (by positivity)
  unfold phiT
  rw [hA, hB, hL, hL2]
  nlinarith [b1, b2, b3, key]

/-- (C3) Explicit Stirling bound: the integral of `Re ψ` along `1/4 + it/2`. -/
private theorem integral_re_digamma_le {T : ℝ} (hT : Real.exp 1 ≤ T) :
    ∫ t in (0 : ℝ)..T, (digamma (1 / 4 + t / 2 * I)).re ≤
      T * Real.log (T / (2 * Real.exp 1)) - π / 4 + 12 / (25 * T) := by
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have hle := hasSum_le_phiT hT0 (hasSum_integral_re_digamma hT0.le)
  have hint1 : IntervalIntegrable (fun t : ℝ => (digamma (5 / 4 + t / 2 * I)).re) volume 0 T :=
    ContinuousOn.intervalIntegrable fun t _ =>
      (Complex.continuous_re.continuousAt.comp
        ((continuousAt_digamma_of_re_pos (by simp)).comp
        (f := fun t : ℝ => (5 / 4 + t / 2 * I : ℂ)) (x := t)
        (by fun_prop : Continuous fun t : ℝ => (5 / 4 + t / 2 * I : ℂ)).continuousAt)
        ).continuousWithinAt
  have hint2 : IntervalIntegrable (fun t : ℝ => 4 / (1 + 4 * t ^ 2)) volume 0 T := by
    apply Continuous.intervalIntegrable
    have : ∀ t : ℝ, 1 + 4 * t ^ 2 ≠ 0 := fun t => by positivity
    fun_prop (disch := exact this _)
  have h1 : ∫ t in (0 : ℝ)..T, (digamma (1 / 4 + t / 2 * I)).re =
      (∫ t in (0 : ℝ)..T, (digamma (5 / 4 + t / 2 * I)).re) - 2 * Real.arctan (2 * T) := by
    rw [← integral_four_div T, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    funext t
    exact re_digamma_quarter t
  rw [h1]
  have h2 := phiT_bound hT
  linarith

/-- (C) Explicit Stirling bound for the Riemann–Siegel theta function. -/
private theorem im_pathIntegral_logDeriv_Gammaℝ_le {T : ℝ} (hT : Real.exp 1 ≤ T) :
    (pathIntegral (logDeriv Gammaℝ) T).im ≤
      T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8 + 6 / (25 * T) := by
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have hψc : ∀ z : ℂ, 0 < z.re → ContinuousAt digamma z := by
    intro z hz
    have hGa : AnalyticAt ℂ Gamma z := by
      apply DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re})
      · intro w hw
        apply (differentiableAt_Gamma w _).differentiableWithinAt
        intro m hm
        have := congrArg Complex.re hm
        simp at this
        have hw' : 0 < w.re := hw
        linarith [(by positivity : (0 : ℝ) ≤ m)]
      · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
    rw [digamma_def]
    exact continuousAt_logDeriv hGa (Gamma_ne_zero_of_re_pos hz)
  have hψint : IntervalIntegrable (fun t : ℝ => (digamma (1 / 4 + t / 2 * I)).re) volume 0 T :=
    ContinuousOn.intervalIntegrable fun t _ =>
      (Complex.continuous_re.continuousAt.comp ((hψc _ (by simp)).comp
        (f := fun t : ℝ => (1 / 4 + t / 2 * I : ℂ)) (x := t)
        (by fun_prop : Continuous fun t : ℝ => (1 / 4 + t / 2 * I : ℂ)).continuousAt)
        ).continuousWithinAt
  rw [im_pathIntegral_logDeriv_Gammaℝ hT0.le]
  have hpt : ∀ t : ℝ, (logDeriv Gammaℝ (1 / 2 + t * I)).re =
      -(1 / 2) * Real.log π + (1 / 2) * (digamma (1 / 4 + t / 2 * I)).re := by
    intro t
    rw [logDeriv_Gammaℝ_eq (by simp)]
    have h : (1 / 2 + t * I) / 2 = (1 / 4 + t / 2 * I : ℂ) := by ring
    rw [h]
    simp [log_ofReal_re]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hψint.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have hC := integral_re_digamma_le hT
  have hlog : Real.log (T / (2 * π * Real.exp 1)) = Real.log (T / (2 * Real.exp 1)) -
      Real.log π := by
    rw [show T / (2 * π * Real.exp 1) = T / (2 * Real.exp 1) / π by ring,
      Real.log_div (by positivity) Real.pi_ne_zero]
  rw [hlog]
  simp only [sub_zero, smul_eq_mul]
  calc T * (-(1 / 2) * Real.log π) +
        1 / 2 * ∫ t in (0 : ℝ)..T, (digamma (1 / 4 + t / 2 * I)).re
      ≤ T * (-(1 / 2) * Real.log π) +
        1 / 2 * (T * Real.log (T / (2 * Real.exp 1)) - π / 4 + 12 / (25 * T)) := by
        linarith
    _ = T / 2 * (Real.log (T / (2 * Real.exp 1)) - Real.log π) - π / 8 + 6 / (25 * T) := by
        field_simp
        ring

/-! #### Backlund's argument bound -/

/-- Backlund's lemma: if `Re (F^N)` has at most `m` zeros on `[a, b]`, the change of
argument of `F` along `[a, b]` is at most `π (m + 1) / N`. -/
private theorem abs_im_integral_logDeriv_le {F F' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) {N : ℕ}
    (hN : 1 ≤ N) (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' (Icc a b))
    (hne : ∀ x ∈ Icc a b, F x ≠ 0) {m : ℕ}
    (hm : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Icc a b ∧ (F x ^ N).re = 0) → S.card ≤ m) :
    |(∫ x in a..b, F' x / F x).im| ≤ π * (m + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases eq_or_lt_of_le hab with hab' | hab'
  · subst hab'
    simp only [intervalIntegral.integral_same, zero_im, abs_zero]
    positivity
  by_contra hcon
  push Not at hcon
  set g : ℝ → ℂ := fun x => F' x / F x with hg
  have hgc : ContinuousOn g (Icc a b) :=
    hF'.div (fun x hx => (hF x hx).continuousAt.continuousWithinAt) hne
  set G : ℝ → ℂ := fun x => ∫ t in a..x, g t with hG
  have hGc : ContinuousOn G (Icc a b) := by
    have hint : IntegrableOn g (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact hgc.integrableOn_compact isCompact_Icc
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rwa [uIcc_of_le hab] at h
  have hGd : ∀ x ∈ Ioo a b, HasDerivAt G (g x) x := by
    intro x hx
    have hint : IntervalIntegrable g volume a x :=
      (hgc.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hmeas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
      (hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hgc.continuousAt (Icc_mem_nhds hx.1 hx.2))
  -- `F = F(a) exp G` on `[a, b]`
  set H : ℝ → ℂ := fun x => F x * Complex.exp (-G x) with hH
  have hHd : ∀ x ∈ Ioo a b, HasDerivAt H 0 x := by
    intro x hx
    have h1 := (hF x (Ioo_subset_Icc_self hx)).mul ((hGd x hx).neg.cexp)
    convert h1 using 1
    simp only [hg]
    field_simp [hne x (Ioo_subset_Icc_self hx)]
    ring
  have hHc : ContinuousOn H (Icc a b) :=
    (fun x hx => ((hF x hx).continuousAt.continuousWithinAt).mul
      ((hGc x hx).neg.cexp))
  have hHconst : ∀ x ∈ Icc a b, H x = H a := by
    have hc : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hopen : ∀ x ∈ Ioo a b, H x = H ((a + b) / 2) := fun x hx =>
      IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun y hy => (hHd y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hHd y hy).deriv) hx hc
    have hend : ∀ e ∈ Icc a b, H e = H ((a + b) / 2) := by
      intro e he
      have hcl : e ∈ closure (Ioo a b) := by rw [closure_Ioo hab'.ne]; exact he
      have htend : Tendsto H (𝓝[Ioo a b] e) (𝓝 (H e)) :=
        ((hHc e he).mono Ioo_subset_Icc_self).tendsto
      have : (𝓝[Ioo a b] e).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have htend' : Tendsto H (𝓝[Ioo a b] e) (𝓝 (H ((a + b) / 2))) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hopen y hy).symm)
      exact tendsto_nhds_unique htend htend'
    intro x hx
    rw [hend x hx, hend a ⟨le_rfl, hab⟩]
  have hFexp : ∀ x ∈ Icc a b, F x = F a * Complex.exp (G x) := by
    intro x hx
    have h1 := hHconst x hx
    simp only [hH, hG, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at h1
    calc F x = F x * Complex.exp (-G x) * Complex.exp (G x) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = F a * Complex.exp (G x) := by rw [show F x * Complex.exp (-G x) = F a from h1]
  -- the argument function
  set α := Complex.arg (F a) with hα
  set ψ : ℝ → ℝ := fun x => N * α + N * (G x).im with hψ
  have hψc : ContinuousOn ψ (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hGc))
  have hRe : ∀ x ∈ Icc a b, (F x ^ N).re =
      ‖F a‖ ^ N * (Real.exp (N * (G x).re) * Real.cos (ψ x)) := by
    intro x hx
    rw [hFexp x hx, mul_pow, ← Complex.exp_nat_mul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (F a)]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add, ← ofReal_pow,
      Complex.re_ofReal_mul, Complex.exp_re]
    congr 2
    · simp
    · simp [hψ, hα]
  -- many zeros
  have hGb : ψ b - ψ a = N * (∫ x in a..b, F' x / F x).im := by
    simp only [hψ, hG, intervalIntegral.integral_same, zero_im, mul_zero, add_zero]
    ring
  set lo := min (ψ a) (ψ b) with hlo
  set hi := max (ψ a) (ψ b) with hhi
  have hgap : π * (m + 1) < hi - lo := by
    have h1 : hi - lo = |ψ b - ψ a| := by
      simp only [hlo, hhi]
      rcases le_total (ψ a) (ψ b) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]
        ring
    rw [h1, hGb, abs_mul, abs_of_pos hN']
    have := (div_lt_iff₀' hN').1 hcon
    linarith
  set k₀ : ℤ := ⌈(lo - π / 2) / π⌉ with hk₀
  set v : ℕ → ℝ := fun j => π / 2 + ((k₀ : ℝ) + j) * π with hv
  have hk1 : (lo - π / 2) / π ≤ k₀ := Int.le_ceil _
  have hk2 : (k₀ : ℝ) < (lo - π / 2) / π + 1 := Int.ceil_lt_add_one _
  have hpi : 0 < π := Real.pi_pos
  have hv_mem : ∀ j ≤ m, v j ∈ uIcc (ψ a) (ψ b) := by
    intro j hj
    rw [uIcc, ← hlo, ← hhi]
    have h1 : lo ≤ π / 2 + k₀ * π := by
      have := (div_le_iff₀ hpi).1 hk1
      linarith
    have h2 : π / 2 + k₀ * π < lo + π := by
      have := (lt_div_iff₀ hpi).1 (by linarith : (k₀ : ℝ) - 1 < (lo - π / 2) / π)
      linarith
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    constructor
    · simp only [hv]
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · simp only [hv]
      nlinarith
  have hIVT := intermediate_value_uIcc (hψc.mono (by rw [uIcc_of_le hab]))
  rw [uIcc_of_le hab] at hIVT
  choose! xs hxs using fun j (hj : j ≤ m) => hIVT (hv_mem j hj)
  have hS : ∀ x ∈ (Finset.range (m + 1)).image xs, x ∈ Icc a b ∧ (F x ^ N).re = 0 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨hxI, hψx⟩ := hxs j hj'
    refine ⟨hxI, ?_⟩
    rw [hRe _ hxI, hψx]
    have : Real.cos (v j) = 0 := by
      simp only [hv]
      rw [show π / 2 + ((k₀ : ℝ) + j) * π = π / 2 + ((k₀ + j : ℤ) : ℝ) * π by push_cast; ring,
        Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
    rw [this, mul_zero, mul_zero]
  have hcard := hm _ hS
  have hinj : Set.InjOn xs (Finset.range (m + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := (hxs i hi').2
    have h2 := (hxs j hj').2
    rw [hij] at h1
    have : v i = v j := h1.symm.trans h2
    simp only [hv] at this
    have : (i : ℝ) = j := by nlinarith [hpi]
    exact_mod_cast this
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  omega

/-! #### A strip form of Backlund's method -/

private noncomputable def bwZ (x : ℝ) : ℝ := Real.log (1 + 1 / (x - 1))

private noncomputable def stripWeight (c u : ℝ) : ℝ := (u - c) / (u + c - 1)

private noncomputable def bwPhi (T : ℝ) (z : ℂ) : ℂ :=
  RiemannXi.riemannXi (z + T * I) *
    Complex.exp (2 / (T : ℂ) * (z - 1 / 2) ^ 2 - π / 4 * I * (z - 1 / 2))

private noncomputable def bwGammaFactor (s : ℂ) : ℂ := s * (s - 1) / 2 * Gammaℝ s

private noncomputable def bwBase (T c : ℝ) : ℝ := Real.log ‖bwGammaFactor (c + T * I)‖

private noncomputable def bwVar (F : ℂ → ℂ) (c : ℝ) : ℝ :=
  (∫ x in (1 / 2 : ℝ)..c, logDeriv F x).im

private noncomputable def bwOuter (T c : ℝ) : ℝ :=
  (I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + t * I)) -
    ∫ x in c..2, logDeriv riemannZeta (x + T * I)).im

private def IsStripPair (c u : ℝ) : Prop :=
  1 < c ∧ c ≤ 1.12 ∧ c < u ∧ u ≤ 1.6

/-- A weak unconditional bound, including the critical line. -/
private theorem critical_line_bound {s : ℂ} (hs : 1 / 2 ≤ s.re) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2 + 2 * ‖s‖ := by
  have hs' : 0 < s.re := by linarith
  have ht' : 1 ≤ ‖s - 1‖ := ht.trans (by simpa using abs_im_le_norm (s - 1))
  have hne : s ≠ 1 := fun he => by rw [he, sub_self, norm_zero] at ht'; linarith
  have h1 : 1 / ‖s - 1‖ ≤ 1 := (div_le_one (by linarith)).2 ht'
  have h2 : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ hs']
    nlinarith [norm_nonneg s]
  exact (norm_riemannZeta_le_of_re_pos hs' hne).trans (by linarith)

private theorem phi_bounded {T c u : ℝ} (hT : Real.exp 1 ≤ T) (hcu : IsStripPair c u)
    (hweak : ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ |s.im| → ‖riemannZeta s‖ ≤ 2 + 2 * ‖s‖) :
    ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Icc (1 - c) u → ‖bwPhi T z‖ ≤ M := by
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have hπ : π ≤ 4 := Real.pi_lt_four.le
  have hGamma : ContinuousOn Real.Gamma (Icc (1 / 4) 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (Real.differentiableAt_Gamma
      (fun n => by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hGamma
  have hxi (s : ℂ) (hs : s.re ∈ Icc (1 / 2 : ℝ) 2) (ht : 1 ≤ |s.im|) :
      ‖RiemannXi.riemannXi s‖ ≤ |M| * Real.exp (6 + 4 * ‖s‖) := by
    have hs0 : s ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
    have hs1 : s ≠ 1 := by intro h; rw [h] at ht; norm_num at ht
    have h0 : 0 < s.re := by linarith [hs.1]
    have hg : ‖Gammaℝ s‖ ≤ |M| := by
      rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hp : π ^ (-s / 2).re ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
      refine (mul_le_of_le_one_left (norm_nonneg _) hp).trans ?_
      refine (norm_Gamma_le_Gamma_re (by simp only [div_ofNat_re]; positivity)).trans ?_
      exact (Real.le_norm_self _).trans ((hM _ (by simpa using
        (show s.re / 2 ∈ Icc (1 / 4 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩))).trans
          (le_abs_self M))
    have heq : RiemannXi.riemannXi s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s := by
      rw [RiemannXi.riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0]
      field_simp [Gammaℝ_ne_zero_of_re_pos h0]
    have hsub : ‖s - 1‖ ≤ Real.exp (1 + ‖s‖) := by
      apply (norm_sub_le _ _).trans
      rw [norm_one]
      linarith [Real.add_one_le_exp (1 + ‖s‖)]
    have hz : ‖riemannZeta s‖ ≤ Real.exp (5 + 2 * ‖s‖) :=
      (hweak s hs.1 ht).trans (by linarith [Real.add_one_le_exp (5 + 2 * ‖s‖)])
    have hse : ‖s‖ ≤ Real.exp ‖s‖ := by linarith [Real.add_one_le_exp ‖s‖]
    rw [heq, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ Real.exp ‖s‖ * Real.exp (1 + ‖s‖) / 2 * |M| * Real.exp (5 + 2 * ‖s‖) := by gcongr
      _ = |M| * Real.exp (‖s‖ + (1 + ‖s‖) + (5 + 2 * ‖s‖)) / 2 := by
        rw [Real.exp_add (‖s‖ + (1 + ‖s‖)) (5 + 2 * ‖s‖), Real.exp_add ‖s‖ (1 + ‖s‖)]
        ring
      _ ≤ _ := by
        rw [show ‖s‖ + (1 + ‖s‖) + (5 + 2 * ‖s‖) = 6 + 4 * ‖s‖ by ring]
        exact half_le_self (by positivity)
  have hd : Differentiable ℂ (bwPhi T) := by
    unfold bwPhi
    have hd := RiemannXi.differentiable_riemannXi
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (1 - c) u ×ℂ Icc (-T - 1) (-T + 1))).exists_bound_of_continuousOn
      hd.continuous.continuousOn
  refine ⟨max B (|M| * Real.exp (14 + 8 * T + 8 / T)), fun z hz => ?_⟩
  have hre : -1 ≤ z.re ∧ z.re ≤ 1.6 :=
    ⟨by linarith [hz.1, hcu.2.1], by linarith [hz.2, hcu.2.2.2]⟩
  by_cases ht : 1 ≤ |z.im + T|
  swap
  · have ht' := abs_lt.1 (not_le.1 ht)
    exact (hB z ⟨hz, by constructor <;> linarith [ht'.1, ht'.2]⟩).trans (le_max_left _ _)
  have hx : ‖RiemannXi.riemannXi (z + T * I)‖ ≤ |M| * Real.exp (14 + 4 * (|z.im| + T)) := by
    have aux (s : ℂ) (hs : s.re ∈ Icc (1 / 2 : ℝ) 2) (ht' : |s.im| = |z.im + T|) :
        ‖RiemannXi.riemannXi s‖ ≤ |M| * Real.exp (14 + 4 * (|z.im| + T)) := by
      apply (hxi s hs (ht' ▸ ht)).trans
      have hsn := norm_le_abs_re_add_abs_im s
      rw [ht', abs_of_nonneg (by linarith [hs.1] : 0 ≤ s.re)] at hsn
      have he := abs_add_le z.im T
      rw [abs_of_pos hT0] at he
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (abs_nonneg M)
      linarith [hs.2]
    rcases le_total (1 / 2 : ℝ) z.re with h | h
    · exact aux _ (by simp; constructor <;> linarith [hre.2]) (by simp)
    rw [← RiemannXi.riemannXi_one_sub]
    exact aux _ (by simp; constructor <;> linarith [hre.1]) (by
      simp only [sub_im, add_im, one_im, mul_I_im, ofReal_re, zero_sub, abs_neg])
  apply le_trans _ (le_max_right _ _)
  unfold bwPhi
  rw [norm_mul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.2
  rw [show 2 / (T : ℂ) = ((2 / T : ℝ) : ℂ) by push_cast; rfl,
    show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; rfl]
  simp only [sq, sub_re, mul_re, mul_im, I_im, I_re, zero_mul,
    mul_zero, mul_one, sub_im, ofReal_re, ofReal_im]
  norm_num
  have hlin : π / 4 * z.im ≤ |z.im| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : (0 : ℝ) ≤ π / 4)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  have hs : (z.re - 1 / 2) ^ 2 ≤ 4 := by nlinarith [hre.1, hre.2]
  have hy : 5 * |z.im| * T ≤ 4 * T ^ 2 + 2 * z.im ^ 2 := by
    nlinarith [sq_nonneg (4 * |z.im| - 5 * T), sq_abs z.im]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hlin hT0.le]

/-- Explicit three-lines estimate with the loss at finitely many real zeros included. -/
private theorem phragmen_lindelof_strip {c u A B : ℝ} (hcu : IsStripPair c u)
    {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    (hbd : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Icc (1 - c) u → ‖F z‖ ≤ M)
    (hl : ∀ z : ℂ, z.re = 1 - c → ‖F z‖ ≤ Real.exp A)
    (hr : ∀ z : ℂ, z.re = u → ‖F z‖ ≤ Real.exp B)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Ioo (1 - c) c ∧ F x = 0) (hc : F c ≠ 0) :
    Real.log ‖F c‖ + ∑ x ∈ S, Real.log
      (Real.sin (π / (2 * (u + c - 1)) * (c + x - 2 * (1 - c))) /
        Real.sin (π / (2 * (u + c - 1)) * (c - x))) ≤
      stripWeight c u * A + (1 - stripWeight c u) * B := by
  let D := Complex.HadamardThreeLines.verticalClosedStrip (1 - c) u
  let a : ℝ := π / (2 * (u + c - 1))
  have hc1 := hcu.1
  have huc := hcu.2.2.1
  have hw : 0 < u + c - 1 := by linarith
  have ha : 0 < a := by unfold a; positivity
  have haw : a * (u + c - 1) = π / 2 := by unfold a; field_simp
  have hcD : (c : ℂ) ∈ D := by
    change (c : ℂ).re ∈ Icc (1 - c) u
    rw [ofReal_re]
    exact ⟨by linarith, huc.le⟩
  have hsine (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sin_eq]
    simp only [add_re, mul_re, sin_ofReal_re, cosh_ofReal_re, sin_ofReal_im, cosh_ofReal_im,
      add_im, mul_im, cos_ofReal_re, sinh_ofReal_re, cos_ofReal_im, sinh_ofReal_im, I_re, I_im]
    linear_combination (Real.sin z.re ^ 2) * Real.cosh_sq z.im +
      (Real.sinh z.im ^ 2) * Real.sin_sq_add_cos_sq z.re
  have habs (t : ℝ) : t ^ 2 ≤ Real.sinh t ^ 2 := by
    rcases le_total 0 t with ht | ht
    · exact pow_le_pow_left₀ ht (Real.self_le_sinh_iff.2 ht) 2
    · have h := pow_le_pow_left₀ (neg_nonneg.2 ht) (Real.self_le_sinh_iff.2 (neg_nonneg.2 ht)) 2
      simpa [Real.sinh_neg] using h
  have hf : AnalyticOnNhd ℂ F D := fun z _ => hd.analyticAt z
  clear hd
  induction S using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨M, hM⟩ := hbd
    have hcl : closure (Complex.HadamardThreeLines.verticalStrip (1 - c) u) ⊆ D :=
      closure_minimal (fun _ hz => Ioo_subset_Icc_self hz)
        (isClosed_Icc.preimage Complex.continuous_re)
    have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (f := F) (l := 1 - c) (u := u) (by linarith) hcD
      (hf.differentiableOn.mono hcl).diffContOnCl
      ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩ (fun z hz => hl z hz) (fun z hz => hr z hz)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ofReal_re] at h
    rw [Finset.sum_empty, add_zero]
    refine ((Real.log_le_iff_le_exp (norm_pos_iff.2 hc)).2 h).trans (le_of_eq ?_)
    unfold stripWeight
    have : 0 < u - (1 - c) := by linarith
    field_simp
    ring
  | @insert x S hx ih =>
    obtain ⟨⟨hx0, hx1⟩, hxF⟩ := hS x (Finset.mem_insert_self _ _)
    let P : ℂ → ℂ := fun z => Complex.sin (a * (z - x))
    let Q : ℂ → ℂ := fun z => Complex.sin (a * (z + x - 2 * (1 - c)))
    have hP (z : ℂ) : ‖P z‖ ^ 2 = Real.sin (a * (z.re - x)) ^ 2 +
        Real.sinh (a * z.im) ^ 2 := by simp [P, hsine]
    have hQ (z : ℂ) : ‖Q z‖ ^ 2 = Real.sin (a * (z.re + x - 2 * (1 - c))) ^ 2 +
        Real.sinh (a * z.im) ^ 2 := by
      unfold Q
      rw [hsine, re_ofReal_mul, im_ofReal_mul]
      simp
    have hs (z : ℂ) (hz : z ∈ D) (hne : z ≠ x) : P z ≠ 0 := by
      intro he
      have h := hP z
      rw [he, norm_zero] at h
      have hi : a * z.im = 0 := by
        nlinarith [habs (a * z.im), sq_nonneg (Real.sin (a * (z.re - x)))]
      have hre : Real.sin (a * (z.re - x)) = 0 := by rw [hi, Real.sinh_zero] at h; nlinarith
      obtain ⟨hz1, hz2⟩ := (show z.re ∈ Icc (1 - c) u from hz)
      rw [Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])] at hre
      apply hne
      exact Complex.ext
        (by rw [ofReal_re]; exact sub_eq_zero.1 ((mul_eq_zero.1 hre).resolve_left ha.ne'))
        (by rw [ofReal_im]; exact (mul_eq_zero.1 hi).resolve_left ha.ne')
    have hP0 : P x = 0 := by simp [P]
    have hds : ∀ z ∈ D, dslope P (x : ℂ) z ≠ 0 := by
      intro z hz
      by_cases he : z = x
      · subst z
        have h := (((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).const_mul (a : ℂ)).csin
        rw [dslope_same, show deriv P x = _ from h.deriv]
        simp [ha.ne']
      · rw [dslope_of_ne _ he, slope_def_field, hP0, sub_zero]
        exact div_ne_zero (hs _ hz he) (sub_ne_zero.2 he)
    let G : ℂ → ℂ := fun z => dslope F (x : ℂ) z / dslope P (x : ℂ) z * Q z
    have hG : AnalyticOnNhd ℂ G D := by
      have hp : Differentiable ℂ P := by unfold P; fun_prop
      have hq : Differentiable ℂ Q := by unfold Q; fun_prop
      intro z hz
      exact (((hf z hz).dslope _).div ((hp.analyticAt z).dslope _) (hds z hz)).mul (hq.analyticAt z)
    have hGeq (z : ℂ) (hne : z ≠ x) : G z = F z * (Q z / P z) := by
      unfold G
      rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field, hxF, hP0,
        sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.2 hne)]
      ring
    have hside (z : ℂ) (hz : z.re = 1 - c ∨ z.re = u) : ‖G z‖ = ‖F z‖ := by
      have hne : z ≠ x := by
        intro he
        rw [he, ofReal_re] at hz
        rcases hz with h | h <;> linarith
      have hzD : z ∈ D := by
        change z.re ∈ Icc (1 - c) u
        rcases hz with h | h <;> constructor <;> linarith
      have he : ‖Q z‖ = ‖P z‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        rw [hQ, hP]
        rcases hz with h | h
        · rw [show a * (z.re + x - 2 * (1 - c)) = -(a * (z.re - x)) by rw [h]; ring,
            Real.sin_neg, neg_sq]
        · rw [show a * (z.re + x - 2 * (1 - c)) = π - a * (z.re - x) by rw [h]; linarith,
            Real.sin_pi_sub]
      rw [hGeq z hne, norm_mul, norm_div, he, div_self (norm_ne_zero_iff.2 (hs z hzD hne)), mul_one]
    have hGb : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Icc (1 - c) u → ‖G z‖ ≤ M := by
      obtain ⟨M, hM⟩ := hbd
      obtain ⟨B', hB'⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
        IsCompact (Icc (1 - c) u ×ℂ Icc (-(1 / a)) (1 / a))).exists_bound_of_continuousOn
        (hG.continuousOn.mono (fun _ hz => hz.1))
      refine ⟨max B' (2 * M), fun z hz => ?_⟩
      by_cases hb : |z.im| ≤ 1 / a
      · exact (hB' z ⟨hz, abs_le.1 hb⟩).trans (le_max_left _ _)
      have hlarge : 1 ≤ |a * z.im| := by
        rw [abs_mul, abs_of_pos ha, mul_comm]
        exact ((div_lt_iff₀ ha).1 (not_le.1 hb)).le
      have hp1 : 1 ≤ Real.sinh (a * z.im) ^ 2 := by
        have ht := habs (a * z.im)
        nlinarith [sq_abs (a * z.im)]
      have hp2 : 0 < ‖P z‖ := by
        nlinarith [hP z, sq_nonneg (Real.sin (a * (z.re - x))), norm_nonneg (P z)]
      have hq2 : ‖Q z‖ ≤ 2 * ‖P z‖ := by
        have hsin := Real.sin_sq_add_cos_sq (a * (z.re + x - 2 * (1 - c)))
        nlinarith [hP z, hQ z, sq_nonneg (Real.sin (a * (z.re - x))),
          sq_nonneg (Real.cos (a * (z.re + x - 2 * (1 - c)))), norm_nonneg (Q z)]
      have hne : z ≠ x := fun he => hp2.ne' (by rw [he, hP0, norm_zero])
      rw [hGeq z hne, norm_mul, norm_div]
      apply le_trans _ (le_max_right _ _)
      rw [mul_comm (2 : ℝ) M]
      exact mul_le_mul (hM z hz) ((div_le_iff₀ hp2).2 hq2) (by positivity)
        ((norm_nonneg _).trans (hM z hz))
    have hcx : (c : ℂ) ≠ x := ofReal_injective.ne hx1.ne'
    have hden : 0 < Real.sin (a * (c - x)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ha (by linarith)) (by nlinarith [Real.pi_pos])
    have hnum : 0 < Real.sin (a * (c + x - 2 * (1 - c))) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ha (by linarith)) (by nlinarith [Real.pi_pos])
    have hGc : ‖G c‖ = ‖F c‖ * (Real.sin (a * (c + x - 2 * (1 - c))) /
        Real.sin (a * (c - x))) := by
      rw [hGeq _ hcx, norm_mul, norm_div]
      have hPc : P c = (Real.sin (a * (c - x)) : ℂ) := by unfold P; push_cast; rfl
      have hQc : Q c = (Real.sin (a * (c + x - 2 * (1 - c))) : ℂ) := by unfold Q; push_cast; rfl
      rw [hPc, hQc, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hnum, abs_of_pos hden]
    have hGc' : G c ≠ 0 := by
      rw [← norm_pos_iff, hGc]
      exact mul_pos (norm_pos_iff.2 hc) (div_pos hnum hden)
    have hv := ih (F := G) hGb (fun z hz => (hside z (Or.inl hz)).trans_le (hl z hz))
      (fun z hz => (hside z (Or.inr hz)).trans_le (hr z hz)) (fun y hy => by
        obtain ⟨hyI, hyF⟩ := hS y (Finset.mem_insert_of_mem hy)
        have hne : (y : ℂ) ≠ x := ofReal_injective.ne (by rintro rfl; contradiction)
        exact ⟨hyI, by rw [hGeq y hne, hyF, zero_mul]⟩) hGc' hG
    rw [hGc, Real.log_mul (norm_ne_zero_iff.2 hc) (div_pos hnum hden).ne'] at hv
    rw [Finset.sum_insert hx, ← add_assoc]
    exact hv

private noncomputable def stripGreen (c u x : ℝ) : ℝ :=
  Real.log (Real.sin (π / (2 * (u + c - 1)) * (c + x - 2 * (1 - c))) /
    Real.sin (π / (2 * (u + c - 1)) * (c - x)))

private theorem stripGreen_pair {c u x L : ℝ} (hcu : IsStripPair c u)
    (hgreen : Real.exp L ≤ 1 + 2 * Real.sin (π * stripWeight c u / 2))
    (hx : x ∈ Ioo (1 - c) c) : 2 * L ≤ stripGreen c u x + stripGreen c u (1 - x) := by
  let a := π / (2 * (u + c - 1))
  let t := a * (c - 1 / 2)
  let y := a * (x - 1 / 2)
  obtain ⟨hc, _, hcu', _⟩ := hcu
  have hw : 0 < u + c - 1 := by linarith
  have ha : 0 < a := by unfold a; positivity
  have haw : a * (u + c - 1) = π / 2 := by unfold a; field_simp
  have ht : 0 < t := mul_pos ha (by linarith)
  have ht' : 4 * t < π := by unfold t; nlinarith
  have hy : -t < y ∧ y < t := by
    unfold y t
    constructor <;> nlinarith [hx.1, hx.2]
  have h0 := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hd := Real.sin_pos_of_pos_of_lt_pi (show 0 < t - y by linarith [hy.2]) (by linarith [hy.1])
  have hd' := Real.sin_pos_of_pos_of_lt_pi (show 0 < t + y by linarith [hy.1]) (by linarith [hy.2])
  have hn := Real.sin_pos_of_pos_of_lt_pi (show 0 < 3 * t + y by linarith [hy.1])
    (by linarith [hy.2])
  have hn' := Real.sin_pos_of_pos_of_lt_pi (show 0 < 3 * t - y by linarith [hy.2])
    (by linarith [hy.1])
  have heq : π * stripWeight c u / 2 = π / 2 - 2 * t := by
    unfold stripWeight t a
    field_simp
    ring
  rw [heq, Real.sin_pi_div_two_sub] at hgreen
  have hcos : 0 < Real.cos (2 * t) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have mid : Real.sin (3 * t) = (1 + 2 * Real.cos (2 * t)) * Real.sin t := by
    rw [Real.sin_three_mul, Real.cos_two_mul, Real.cos_sq']
    ring
  have hprod (z : ℝ) : Real.sin (z + y) * Real.sin (z - y) = Real.sin z ^ 2 - Real.sin y ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination Real.sin z ^ 2 * Real.sin_sq_add_cos_sq y -
      Real.sin y ^ 2 * Real.sin_sq_add_cos_sq z
  unfold stripGreen
  change 2 * L ≤ Real.log (Real.sin (a * (c + x - 2 * (1 - c))) / Real.sin (a * (c - x))) +
    Real.log (Real.sin (a * (c + (1 - x) - 2 * (1 - c))) / Real.sin (a * (c - (1 - x))))
  rw [show a * (c + x - 2 * (1 - c)) = 3*t + y by unfold t y; ring,
    show a * (c + (1 - x) - 2 * (1 - c)) = 3*t - y by unfold t y; ring,
    show a * (c - x) = t - y by unfold t y; ring,
    show a * (c - (1 - x)) = t + y by unfold t y; ring,
    ← Real.log_mul (div_pos hn hd).ne' (div_pos hn' hd').ne',
    Real.le_log_iff_exp_le (by positivity), two_mul, Real.exp_add, ← sq]
  apply le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hgreen 2)
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos hd hd'), mul_comm (Real.sin (t - y)),
    hprod, hprod, mid, mul_pow, mul_sub]
  have hsq : 1 ≤ (1 + 2 * Real.cos (2 * t)) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.sin y))]

/-- Pairing reflected zeros gives twice the strip Green function at the midpoint. -/
private theorem strip_backlund {c u A B L : ℝ} (hcu : IsStripPair c u) (hL : 0 < L)
    (hgreen : Real.exp L ≤ 1 + 2 * Real.sin (π * stripWeight c u / 2))
    {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    (hsym : ∀ z : ℂ, F (1 - z) = conj (F (conj z)))
    (hbd : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Icc (1 - c) u → ‖F z‖ ≤ M)
    (hl : ∀ z : ℂ, z.re = 1 - c → ‖F z‖ ≤ Real.exp A)
    (hr : ∀ z : ℂ, z.re = u → ‖F z‖ ≤ Real.exp B)
    (hne : ∀ x ∈ Icc (1 / 2 : ℝ) c, F x ≠ 0) :
    -(2 * L / π) * bwVar F c + Real.log ‖F c‖ ≤
      stripWeight c u * A + (1 - stripWeight c u) * B + 0.004 := by
  classical
  have hc1 := hcu.1
  have hc0 : 1 / 2 ≤ c := by linarith
  have hc := hne c ⟨hc0, le_rfl⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * L + 1) / 0.004)
  have hchoice : ∃ N : ℕ, (2 * L + 1) / 0.004 < N ∧
      ‖F c‖ ^ N / 2 ≤ |(F c ^ N).re| := by
    by_cases h : ‖F c‖ ^ m / 2 ≤ |(F c ^ m).re|
    · exact ⟨m, hm, h⟩
    push Not at h
    refine ⟨m * 2, by push_cast; linarith, ?_⟩
    rw [pow_mul, pow_mul, ← norm_pow]
    set z := F c ^ m
    rw [← norm_pow] at h
    have hs : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg z.re) h.le 2
    rw [sq_abs] at hsq
    refine le_trans ?_ (neg_le_abs _)
    rw [sq z, mul_re]
    nlinarith
  obtain ⟨N, hN, hFc⟩ := hchoice
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hN'.ne')
  let G : ℂ → ℂ := fun z => (F z ^ N + F (1 - z) ^ N) / 2
  have hG : Differentiable ℂ G := by unfold G; fun_prop
  have hGre (x : ℝ) : G x = ((F x ^ N).re : ℂ) := by
    unfold G
    rw [hsym, conj_ofReal, ← map_pow, Complex.add_conj]
    push_cast
    ring
  have hGc : ‖F c‖ ^ N / 2 ≤ ‖G c‖ := by rw [hGre, norm_real, Real.norm_eq_abs]; exact hFc
  have hGc0 : 0 < ‖G c‖ := lt_of_lt_of_le (by have := norm_pos_iff.2 hc; positivity) hGc
  have hcenter : (N : ℝ) * Real.log ‖F c‖ - 1 ≤ Real.log ‖G c‖ := by
    have h := Real.log_le_log (by have := norm_pos_iff.2 hc; positivity) hGc
    rw [Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.2 hc)) (by norm_num), Real.log_pow] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnorm {M : ℝ} (z : ℂ) (hz : ‖F z‖ ≤ M) (hz' : ‖F (conj z)‖ ≤ M) : ‖G z‖ ≤ M ^ N := by
    unfold G
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), hsym]
    apply (norm_add_le _ _).trans
    rw [norm_pow, norm_pow, norm_conj]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hz N, pow_le_pow_left₀ (norm_nonneg _) hz' N]
  have hb : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Icc (1 - c) u → ‖G z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hbd
    exact ⟨M ^ N, fun z hz => hnorm z (hM z hz) (hM _ (by simpa using hz))⟩
  have hleft (z : ℂ) (hz : z.re = 1 - c) : ‖G z‖ ≤ Real.exp (N * A) := by
    rw [Real.exp_nat_mul]
    exact hnorm z (hl z hz) (hl _ (by simpa using hz))
  have hright (z : ℂ) (hz : z.re = u) : ‖G z‖ ≤ Real.exp (N * B) := by
    rw [Real.exp_nat_mul]
    exact hnorm z (hr z hz) (hr _ (by simpa using hz))
  let J := ((N : ℝ) * (stripWeight c u * A + (1 - stripWeight c u) * B - Real.log ‖F c‖) + 1) /
    (2 * L)
  have hcard (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Icc (1 / 2 : ℝ) c ∧ (F x ^ N).re = 0) :
      (S.card : ℝ) ≤ J := by
    let r : ℝ → ℝ := fun x => 1 - x
    have hz (x : ℝ) (hx : x ∈ S) : G x = 0 := by rw [hGre, (hS x hx).2, ofReal_zero]
    have hx (x : ℝ) (hs : x ∈ S) : x ∈ Ioo (1 / 2 : ℝ) c := by
      obtain ⟨⟨ha, hb⟩, -⟩ := hS x hs
      constructor
      · apply ha.lt_of_ne
        intro he
        have hm : (1 : ℂ) - x = x := by rw [← he]; push_cast; ring
        have h := hz x hs
        unfold G at h
        rw [hm, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at h
        exact pow_ne_zero N (hne x ⟨ha, hb⟩) h
      · exact hb.lt_of_ne (by rintro rfl; exact (norm_pos_iff.1 hGc0) (hz x hs))
    have hrx (x : ℝ) (hs : x ∈ S) : x ∈ Ioo (1 - c) c :=
      ⟨by linarith [(hx x hs).1], (hx x hs).2⟩
    have hdis : Disjoint S (S.image r) := by
      rw [Finset.disjoint_left]
      intro x hs hxr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxr
      have h := (hx (r y) hs).1
      unfold r at h
      linarith [(hx y hy).1]
    have hpair : ∀ x ∈ S ∪ S.image r, x ∈ Ioo (1 - c) c ∧ G x = 0 := by
      intro x hs
      rcases Finset.mem_union.1 hs with h | h
      · exact ⟨hrx x h, hz x h⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      have hrY := hrx y hy
      refine ⟨by unfold r; constructor <;> linarith [hrY.1, hrY.2], ?_⟩
      have h' := hz y hy
      unfold G r
      rw [ofReal_sub, ofReal_one, sub_sub_cancel, add_comm]
      exact h'
    have hPL := phragmen_lindelof_strip hcu hG hb hleft hright _ hpair (norm_pos_iff.1 hGc0)
    change Real.log ‖G c‖ + ∑ x ∈ S ∪ S.image r, stripGreen c u x ≤ _ at hPL
    have hinj : Set.InjOn r S := fun x _ y _ h => by unfold r at h; linarith
    rw [Finset.sum_union hdis, Finset.sum_image hinj, ← Finset.sum_add_distrib] at hPL
    have hsum := Finset.sum_le_sum (s := S) (fun x hs => stripGreen_pair hcu hgreen (hrx x hs))
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    unfold r at hPL
    unfold J
    rw [le_div_iff₀ (by positivity)]
    linarith only [hPL, hsum, hcenter]
  have hj : 0 ≤ J := by simpa using hcard ∅ (by simp)
  have hD (x : ℝ) : HasDerivAt (fun x : ℝ => F x) (deriv F x) x := by
    have h := (hd (x : ℂ)).hasDerivAt.comp x (hasDerivAt_id x).ofReal_comp
    rw [ofReal_one, mul_one] at h
    exact h
  have hB := abs_im_integral_logDeriv_le (F := fun x : ℝ => F x)
    (F' := fun x : ℝ => deriv F x) hc0 hN1 (fun x _ => hD x)
    (fun x _ => (((hd.analyticAt x).deriv.continuousAt).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt) hne
    (m := ⌊J⌋₊) (fun S hS => Nat.le_floor (hcard S hS))
  have hB' : -bwVar F c ≤ π * (J + 1) / N := by
    apply (neg_le_abs _).trans
    unfold bwVar
    simp only [logDeriv_apply]
    apply hB.trans
    have := Nat.floor_le hj
    gcongr
  have hJ : J * (2 * L) =
      (N : ℝ) * (stripWeight c u * A + (1 - stripWeight c u) * B - Real.log ‖F c‖) + 1 :=
    div_mul_cancel₀ _ (by positivity)
  rw [div_lt_iff₀ (by norm_num)] at hN
  rw [le_div_iff₀ hN'] at hB'
  apply le_of_mul_le_mul_right _ Real.pi_pos
  field_simp
  apply le_of_mul_le_mul_right _ hN'
  linarith only [mul_le_mul_of_nonneg_right hB' hL.le,
    congrArg (· * π) hJ, mul_lt_mul_of_pos_right hN Real.pi_pos]

private theorem phi_differentiable {T : ℝ} : Differentiable ℂ (bwPhi T) := by
  unfold bwPhi
  have hd := RiemannXi.differentiable_riemannXi
  fun_prop

private theorem phi_symm (T : ℝ) (z : ℂ) : bwPhi T (1 - z) = conj (bwPhi T (conj z)) := by
  unfold bwPhi
  rw [map_mul, ← riemannXi_conj, ← Complex.exp_conj]
  simp only [map_add, map_mul, map_sub, map_pow, map_div₀, map_ofNat, map_one, conj_ofReal,
    conj_conj, conj_I]
  rw [show 1 - z + T * I = 1 - (z + T * -I) by ring, RiemannXi.riemannXi_one_sub]
  congr 2
  ring

private theorem phi_ne_zero {T c : ℝ} (hT' : NotOrdinate T) :
    ∀ x ∈ Icc (1 / 2 : ℝ) c, bwPhi T x ≠ 0 := by
  intro x _
  exact mul_ne_zero (riemannXi_ne_zero_of_im hT' (Or.inl (by simp))) (Complex.exp_ne_zero _)

private theorem norm_zeta_bw {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum : LSeriesSummable 1 s :=
    LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => by simp⟩
  have heq : ∀ n : ℕ, ‖LSeries.term 1 s n‖ = (n : ℝ) ^ (-s.re) := by
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (show -s.re ≠ 0 by linarith)]
    simp [hn, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [← LSeries_one_eq_riemannZeta hs]
  apply (norm_tsum_le_tsum_norm hsum.norm).trans
  simp_rw [heq]
  have hneg : -s.re < -1 := by linarith
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-s.re)) (Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 hanti
    (integrableOn_Ioi_rpow_of_lt hneg (by norm_num)) (fun t ht =>
      Real.rpow_nonneg (le_trans (by norm_num) (le_of_lt ht)) _)
  rw [integral_Ioi_rpow_of_lt hneg (by norm_num), Nat.cast_one, Real.one_rpow] at htail
  rw [← (Real.summable_nat_rpow.2 hneg).sum_add_tsum_nat_add 2]
  norm_num [Finset.sum_range_succ, Real.zero_rpow (show -s.re ≠ 0 by linarith)]
  convert htail using 1
  · apply tsum_congr
    intro n
    push_cast
    ring_nf
  · rw [show -s.re + 1 = -(s.re - 1) by ring, div_neg, neg_div, neg_neg, one_div]

private theorem digamma_im_bounds {z : ℂ} (hx : 0 < z.re) :
    (digamma z).im ≤ π / 2 + 1 / (2 * z.re) ∧
    (0 < z.im → π / 2 - z.re / z.im ≤ (digamma z).im ∧
      (digamma z).im ≤ π / 2 + 1 / z.im) := by
  let f : ℝ → ℝ := fun t => z.im / (t ^ 2 + z.im ^ 2)
  have hrec := digamma_apply_add_one z (fun m h => by
    rw [h, neg_re, natCast_re] at hx
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hs : HasSum (fun j : ℕ => f (z.re + ↑(j + 1))) ((digamma z).im - f z.re) := by
    have h := imCLM.hasSum (Complex.hasSum_digamma_series (z + 1) (by simp; linarith))
    simp only [imCLM_apply, hrec, add_im, ofReal_im, add_zero, inv_im, Complex.normSq_apply] at h
    convert h using 1
    · funext n
      simp only [f, digammaSeriesTerm, one_div, sub_im, inv_im, Complex.normSq_apply, add_im,
        add_re, natCast_re, natCast_im, one_re, one_im, zero_add, add_zero, neg_zero, zero_div,
        zero_sub, neg_div, neg_neg]
      push_cast
      ring
    · unfold f
      ring
  by_cases hy : 0 < z.im
  swap
  · have h0 : (digamma z).im - f z.re ≤ 0 := by
      apply hasSum_le _ hs hasSum_zero
      intro i
      exact div_nonpos_of_nonpos_of_nonneg (not_lt.1 hy) (by positivity)
    have hf0 : f z.re ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hy) (by positivity)
    exact ⟨by linarith [Real.pi_pos, show 0 < 1 / (2 * z.re) by positivity], fun h => (hy h).elim⟩
  have hi (n : ℕ) : ∫ t in z.re..z.re + n, f t =
      Real.arctan ((z.re + n) / z.im) - Real.arctan (z.re / z.im) := by
    have hd (t : ℝ) (_ : t ∈ uIcc z.re (z.re + n)) :
        HasDerivAt (fun u : ℝ => Real.arctan (u / z.im)) (f t) t := by
      have h := ((hasDerivAt_id t).div_const z.im).arctan
      refine h.congr_deriv ?_
      simp only [id_eq, f]
      field_simp
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((show Continuous f by
        exact continuous_const.div (by fun_prop) (fun _ => by positivity)).intervalIntegrable _ _)
  have hanti (n : ℕ) : AntitoneOn f (Icc z.re (z.re + n)) := by
    intro v hv w _ hvw
    exact div_le_div_of_nonneg_left hy.le (by positivity) (by gcongr; linarith [hv.1])
  have htan : Tendsto (fun n : ℕ => Real.arctan ((z.re + n) / z.im)) atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atTop_add_const_left _ z.re tendsto_natCast_atTop_atTop).atTop_div_const hy)
  have ht := htan.sub_const (Real.arctan (z.re / z.im))
  have hup : (digamma z).im - f z.re ≤ π / 2 - Real.arctan (z.re / z.im) := by
    apply le_of_tendsto_of_tendsto hs.tendsto_sum_nat ht
    exact Eventually.of_forall fun n => (hanti n).sum_le_integral.trans_eq (hi n)
  have hlo : π / 2 - Real.arctan (z.re / z.im) ≤ (digamma z).im - f z.re + f z.re := by
    apply le_of_tendsto_of_tendsto ht (hs.tendsto_sum_nat.add_const (f z.re))
    refine Eventually.of_forall fun n => ?_
    change Real.arctan ((z.re + n) / z.im) - Real.arctan (z.re / z.im) ≤
      ∑ j ∈ Finset.range n, f (z.re + ↑(j + 1)) + f z.re
    have he := Finset.sum_range_succ' (fun j : ℕ => f (z.re + j)) n
    simp only [Nat.cast_zero, add_zero] at he
    rw [← hi, ← he]
    apply (hanti n).integral_le_sum.trans
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (by unfold f; positivity)
  have ht0 := Real.arctan_nonneg.2 (div_nonneg hx.le hy.le)
  have hf1 : f z.re ≤ 1 / (2 * z.re) := by
    unfold f
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (z.re - z.im)]
  have hf2 : f z.re ≤ 1 / z.im := by
    unfold f
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨by linarith, fun _ => ⟨by linarith [Real.arctan_le_self (div_nonneg hx.le hy.le)],
    by linarith⟩⟩

private theorem gamma_re_bound {s : ℂ} (hx : 1 ≤ s.re) (hx' : s.re ≤ 1.6) (hy : 0 < s.im) :
    (logDeriv Gammaℝ s).re ≤ Real.log s.im / 2 + 1.5 / s.im := by
  let z := s / 2
  have hz : z.re = s.re / 2 := by simp [z]
  have ht : z.im = s.im / 2 := by simp [z]
  have hzr : 0 < z.re := by linarith
  have hzi : 0 < z.im := by linarith
  have h1 : 1 < (z + 1).re := by simp [hz]; linarith
  let a := z.re + 1 + 2 * z.im
  have ha : 1 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  let f : ℕ → ℝ := fun n => (digammaSeriesTerm n (z + 1)).re -
    (digammaSeriesTerm n (z + 1)).im / 2
  have hsum : HasSum f ((digamma (z + 1)).re + Real.eulerMascheroniConstant -
      (digamma (z + 1)).im / 2) := by
    have h := Complex.hasSum_digamma_series _ h1
    simpa only [f, reCLM_apply, imCLM_apply, add_re, ofReal_re, add_im, ofReal_im, add_zero,
      Function.comp_def] using (reCLM.hasSum h).sub ((imCLM.hasSum h).div_const 2)
  have hterm (n : ℕ) : f n ≤ 1 / ((n : ℝ) + 1) - 1 / (a + n) := by
    let t : ℝ := n + (z.re + 1)
    have ht0 : 0 < t := by unfold t; positivity
    have he : f n = 1 / ((n : ℝ) + 1) - (t + z.im / 2) / (t ^ 2 + z.im ^ 2) := by
      have hcast : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      unfold f digammaSeriesTerm
      rw [hcast, one_div, ← ofReal_inv, one_div, sub_re, sub_im, ofReal_re, ofReal_im,
        inv_re, inv_im, Complex.normSq_apply]
      simp only [add_re, add_im, natCast_re, natCast_im, one_re, one_im, add_zero, zero_add]
      unfold t
      ring
    rw [he, show a + n = t + 2 * z.im by unfold a t; ring]
    apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlim : (digamma (z + 1)).re + Real.eulerMascheroniConstant -
      (digamma (z + 1)).im / 2 ≤ Real.eulerMascheroniConstant + Real.log a := by
    apply le_of_tendsto_of_tendsto hsum.tendsto_sum_nat
      (Real.tendsto_harmonic_sub_log_add_one.add_const (Real.log a))
    refine Eventually.of_forall fun n => ?_
    have htel (m : ℕ) : Real.log (a + m) - Real.log a ≤
        ∑ j ∈ Finset.range m, 1 / (a + j) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.cast_add_one, ← add_assoc]
        have h := Real.log_le_sub_one_of_pos
          (by positivity : 0 < (a + (m : ℝ) + 1) / (a + (m : ℝ)))
        rw [Real.log_div (by positivity) (by positivity), add_div, div_self (by positivity)] at h
        linarith
    apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hterm i)).trans
    rw [Finset.sum_sub_distrib]
    have hh : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) = (harmonic n : ℝ) := by
      simp [harmonic, one_div]
    rw [hh]
    have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) + 1)
      (show (n : ℝ) + 1 ≤ a + n by linarith)
    linarith [htel n]
  have hrec := digamma_apply_add_one z (fun m h => by
    rw [h, neg_re, natCast_re] at hzr
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hd : (digamma z).re ≤ (digamma (z + 1)).re := by
    rw [hrec, add_re, inv_re]
    exact le_add_of_nonneg_right (div_nonneg hzr.le (normSq_nonneg _))
  have hi := ((digamma_im_bounds (z := z + 1) (by simp; linarith)).2 (by simpa using hzi)).2
  rw [add_im, one_im, add_zero, ht, show 1 / (s.im / 2) = 2 / s.im by ring] at hi
  have hl : Real.log a ≤ Real.log s.im + 2 / s.im := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha0 hy)
    rw [Real.log_div ha0.ne' hy.ne'] at h
    have h' : a / s.im ≤ 1 + 2 / s.im := by
      rw [div_le_iff₀ hy, add_mul, div_mul_cancel₀ _ hy.ne']
      unfold a
      linarith
    linarith
  have hπ : 1 ≤ Real.log π := (Real.le_log_iff_exp_le Real.pi_pos).2
    (by linarith [Real.pi_gt_three, Real.exp_one_lt_d9])
  rw [logDeriv_Gammaℝ_eq (by linarith), add_re, ← Complex.ofReal_log Real.pi_pos.le]
  change _ + ((1 / 2 : ℂ) * digamma z).re ≤ _
  simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im]
  norm_num
  simp only [div_eq_mul_inv] at hl hi ⊢
  linarith only [hlim, hd, hi, hl, hπ, Real.pi_lt_four]

private theorem hasDerivAt_log_gamma_norm {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hd : HasDerivAt g g' t) (h : 0 < (g t).re) :
    HasDerivAt (fun v => Real.log ‖Gammaℝ (g v)‖) ((logDeriv Gammaℝ (g t) * g').re) t := by
  have hG : Gammaℝ (g t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos h
  have hd' := (analyticAt_Gammaℝ h).differentiableAt.hasDerivAt.comp t hd
  have hd'' := (hd'.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.2 hG))).div_const 2
  have hf : (fun v => Real.log (‖(Gammaℝ ∘ g) v‖ ^ 2) / 2) =
      fun v => Real.log ‖Gammaℝ (g v)‖ := by
    funext v
    rw [Real.log_pow, Function.comp_apply]
    push_cast
    ring
  rw [hf] at hd''
  apply hd''.congr_deriv
  rw [Complex.inner, Function.comp_apply, logDeriv_apply, div_mul_eq_mul_div, Complex.div_re,
    Complex.normSq_eq_norm_sq, mul_re, conj_re, conj_im]
  ring

private theorem gamma_vertical {T x : ℝ} (hT : 0 < T) (hx : 1 < x) (hx' : x ≤ 1.6) (y : ℝ) :
    Real.log ‖Gammaℝ (x + (T + y : ℝ) * I)‖ + π / 4 * y ≤
      Real.log ‖Gammaℝ (x + T * I)‖ + 2 * |y| / T + y ^ 2 / T := by
  let g (r : ℝ) := (x : ℂ) + (↑(T + r * y) : ℂ) * I
  let h (r : ℝ) := Real.log ‖Gammaℝ (g r)‖
  let h' (r : ℝ) := (logDeriv Gammaℝ (g r) * (y * I)).re
  have hd (r : ℝ) : HasDerivAt h (h' r) r := by
    have hg : HasDerivAt g (y * I) r := by
      simpa [g] using (((hasDerivAt_id r).mul_const y).const_add T).ofReal_comp.mul_const I
        |>.const_add (x : ℂ)
    exact hasDerivAt_log_gamma_norm hg (by simp [g]; linarith)
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope h h' (show (0 : ℝ) < 1 by norm_num)
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  rw [sub_zero, div_one] at he
  have hh0 : h 0 = Real.log ‖Gammaℝ (x + T * I)‖ := by simp [h, g]
  have hh1 : h 1 = Real.log ‖Gammaℝ (x + (T + y : ℝ) * I)‖ := by simp [h, g]
  rw [hh0, hh1] at he
  have hre : (g r / 2).re = x / 2 := by simp [g]
  have him : (g r / 2).im = (T + r * y) / 2 := by simp [g]
  have hψ := digamma_im_bounds (z := g r / 2) (by linarith)
  rw [hre, him] at hψ
  let b := (digamma (g r / 2)).im
  have hd' : h' r = -(b / 2) * y := by
    unfold h' b
    rw [logDeriv_Gammaℝ_eq (by simp [g]; linarith), ← Complex.ofReal_log Real.pi_pos.le]
    simp only [mul_re, mul_im, add_im, neg_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num
    left
    ring
  have hbound : -(b / 2) * y + π / 4 * y ≤ 2 * |y| / T + y ^ 2 / T := by
    obtain ⟨hr0, hr1⟩ := hr
    rcases le_total 0 y with hy | hy
    · have hty : T ≤ T + r * y := by nlinarith
      have hψ' : π / 2 - x / (T + r * y) ≤ b := by
        have h' := (hψ.2 (by linarith)).1
        rwa [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] at h'
      have hl : x / (T + r * y) ≤ 4 / T :=
        div_le_div₀ (by linarith) (by linarith) hT hty
      have hh := mul_le_mul_of_nonneg_right (show π / 2 - 4 / T ≤ b by linarith) hy
      rw [abs_of_nonneg hy]
      have hnn : 0 ≤ y ^ 2 / T := by positivity
      simp only [div_eq_mul_inv] at hh hnn ⊢
      linarith only [hh, hnn]
    rw [abs_of_nonpos hy]
    by_cases hb : -y ≤ T / 2
    · have hty : T / 2 ≤ T + r * y := by nlinarith
      have hl : 1 / ((T + r * y) / 2) ≤ 4 / T := by
        rw [div_le_div_iff₀ (by linarith) hT]
        linarith
      have hh := mul_le_mul_of_nonneg_right
        (show b ≤ π / 2 + 4 / T by linarith [(hψ.2 (by linarith)).2]) (neg_nonneg.2 hy)
      have hnn : 0 ≤ y ^ 2 / T := by positivity
      simp only [div_eq_mul_inv] at hh hnn ⊢
      linarith only [hh, hnn]
    have ht : -y / 2 ≤ y ^ 2 / T := by
      rw [le_div_iff₀ hT]
      nlinarith
    have hl : 1 / (2 * (x / 2)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hh := mul_le_mul_of_nonneg_right (show b ≤ π / 2 + 1 by linarith [hψ.1]) (neg_nonneg.2 hy)
    linarith only [hh, ht, show 0 ≤ 2 * -y / T by have := neg_nonneg.2 hy; positivity]
  linarith only [he, hd', hbound]

private theorem phi_edge {T c x : ℝ} (hT : Real.exp 1 ≤ T) (hc : 1 < c) (hcx : c ≤ x)
    (hx : x ≤ 1.6) :
    ∀ z : ℂ, z.re = x → ‖bwPhi T z‖ ≤
      Real.exp (bwBase T c + (x - c) / 2 * Real.log T + bwZ x + 9 / T) := by
  intro z hz
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have hcx' : 1 < x := hc.trans_le hcx
  let w : ℂ := z + T * I
  let v : ℂ := c + T * I
  have hw : w.re = x := by simp [w, hz]
  have hv : v.re = c := by simp [v]
  have hwi : w.im = z.im + T := by simp [w]
  have hvi : v.im = T := by simp [v]
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; linarith
  have hw1 : w ≠ 1 := fun h => by rw [h, one_re] at hw; linarith
  have hv0 : v ≠ 0 := fun h => by rw [h, zero_re] at hv; linarith
  have hv1 : v ≠ 1 := fun h => by rw [h, one_re] at hv; linarith
  have hg := Gammaℝ_ne_zero_of_re_pos (show 0 < w.re by linarith)
  have hgv := Gammaℝ_ne_zero_of_re_pos (show 0 < v.re by linarith)
  have hhor : Real.log ‖Gammaℝ (x + T * I)‖ ≤
      Real.log ‖Gammaℝ v‖ + (Real.log T / 2 + 1.5 / T) * (x - c) := by
    rcases hcx.eq_or_lt with h | h
    · simp [v, h]
    let G (r : ℝ) := (r : ℂ) + T * I
    have hd (r : ℝ) (hr : r ∈ Icc c x) : HasDerivAt (fun t => Real.log ‖Gammaℝ (G t)‖)
        (logDeriv Gammaℝ (G r)).re r := by
      have hD : HasDerivAt G 1 r := by
        simpa [G] using (hasDerivAt_id r).ofReal_comp.add_const ((T : ℂ) * I)
      have h' := hasDerivAt_log_gamma_norm hD (by simp [G]; linarith [hr.1])
      rwa [mul_one] at h'
    obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log ‖Gammaℝ (G t)‖)
      (fun t => (logDeriv Gammaℝ (G t)).re) h
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => hd r (Ioo_subset_Icc_self hr))
    have helper := gamma_re_bound (s := G r) (by simp [G]; linarith [hr.1])
      (by simp [G]; linarith [hr.2]) (by simpa [G] using hT0)
    rw [he, show (G r).im = T by simp [G], div_le_iff₀ (sub_pos.2 h)] at helper
    exact sub_le_iff_le_add'.1 helper
  have hver := gamma_vertical hT0 hcx' hx z.im
  rw [show (x : ℂ) + (↑(T + z.im) : ℂ) * I = w by
    apply Complex.ext <;> simp [hw, hwi, add_comm]] at hver
  have hpoly (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (ht : T ≤ ‖q‖) (he : p - q = w - v) :
      Real.log ‖p‖ ≤ Real.log ‖q‖ + (x - c + |z.im|) / T := by
    have ht' := norm_le_abs_re_add_abs_im (w - v)
    rw [sub_re, hw, hv, sub_im, hwi, hvi, add_sub_cancel_right,
      abs_of_nonneg (sub_nonneg.2 hcx)] at ht'
    have hj := norm_sub_norm_le p q
    rw [he] at hj
    have hh := Real.log_le_sub_one_of_pos (div_pos (norm_pos_iff.2 hp) (norm_pos_iff.2 hq))
    rw [Real.log_div (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.2 hq)] at hh
    have hle : ‖p‖ / ‖q‖ - 1 ≤ (x - c + |z.im|) / T := by
      rw [div_sub_one (norm_ne_zero_iff.2 hq)]
      exact div_le_div₀ (by linarith [abs_nonneg z.im]) (by linarith) hT0 ht
    linarith
  have hp := hpoly w v hw0 hv0 (by simpa [hvi, abs_of_pos hT0] using abs_im_le_norm v) rfl
  have hp' := hpoly (w - 1) (v - 1) (sub_ne_zero.2 hw1) (sub_ne_zero.2 hv1)
    (by simpa [hvi, abs_of_pos hT0] using abs_im_le_norm (v - 1)) (by ring)
  have hζ := riemannZeta_ne_zero_of_one_le_re (show 1 ≤ w.re by linarith)
  have hζb : Real.log ‖riemannZeta w‖ ≤ bwZ x := by
    apply Real.log_le_log (norm_pos_iff.2 hζ)
    simpa [hw] using norm_zeta_bw (s := w) (by linarith)
  have hxi : RiemannXi.riemannXi w = w * (w - 1) / 2 * Gammaℝ w * riemannZeta w := by
    rw [RiemannXi.riemannXi_eq_mul_completedRiemannZeta hw0 hw1, riemannZeta_def_of_ne_zero hw0]
    field_simp
  have hre : (2 / (T : ℂ) * (z - 1 / 2) ^ 2 - π / 4 * I * (z - 1 / 2)).re =
      2 / T * ((x - 1 / 2) ^ 2 - z.im ^ 2) + π / 4 * z.im := by
    rw [show 2 / (T : ℂ) = ((2 / T : ℝ) : ℂ) by push_cast; rfl,
      show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; rfl]
    simp [sq, hz, mul_re, mul_im]
  have hlog (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hG : Gammaℝ s ≠ 0) :
      Real.log ‖bwGammaFactor s‖ =
        Real.log ‖s‖ + Real.log ‖s - 1‖ - Real.log 2 + Real.log ‖Gammaℝ s‖ := by
    have hpos := norm_pos_iff.2 hs0
    have hpos' := norm_pos_iff.2 (sub_ne_zero.2 hs1)
    rw [bwGammaFactor, norm_mul, norm_div, norm_mul, Complex.norm_ofNat,
      Real.log_mul (by positivity) (norm_ne_zero_iff.2 hG), Real.log_div (by positivity)
        (by norm_num), Real.log_mul hpos.ne' hpos'.ne']
  have hg0 : bwGammaFactor w ≠ 0 := mul_ne_zero (div_ne_zero
    (mul_ne_zero hw0 (sub_ne_zero.2 hw1)) (by norm_num)) hg
  have hphi : ‖bwPhi T z‖ = ‖bwGammaFactor w‖ * ‖riemannZeta w‖ *
      Real.exp (2 / T * ((x - 1 / 2) ^ 2 - z.im ^ 2) + π / 4 * z.im) := by
    rw [bwPhi, norm_mul, Complex.norm_exp, hre, show z + T * I = w from rfl, hxi, norm_mul]
    rfl
  rw [hphi, ← Real.log_le_iff_le_exp (mul_pos (mul_pos (norm_pos_iff.2 hg0) (norm_pos_iff.2 hζ))
    (Real.exp_pos _)), Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hg0) (norm_ne_zero_iff.2 hζ))
    (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (norm_ne_zero_iff.2 hg0) (norm_ne_zero_iff.2 hζ),
    hlog w hw0 hw1 hg, bwBase, show (c : ℂ) + T * I = v from rfl, hlog v hv0 hv1 hgv]
  have hcost : (1.5 / T) * (x - c) + 2 * |z.im| / T + z.im ^ 2 / T +
      2 * ((x - c + |z.im|) / T) + 2 / T * ((x - 1 / 2) ^ 2 - z.im ^ 2) ≤ 9 / T := by
    field_simp
    nlinarith [sq_nonneg (|z.im| - 2), sq_abs z.im,
      show (x - 1 / 2) ^ 2 ≤ 1.21 by nlinarith]
  linarith only [hhor, hver, hp, hp', hζb, hcost]

private theorem phi_horizontal {T c : ℝ} (hT : Real.exp 1 ≤ T) (hT' : NotOrdinate T)
    (hc : 1 < c) (hc' : c ≤ 1.12) :
    (pathIntegral (logDeriv riemannZeta) T).im ≤ bwOuter T c - bwVar (bwPhi T) c + 6 / T := by
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  let w (x : ℝ) : ℂ := x + T * I
  have hw (x : ℝ) : (w x).im = T := by simp [w]
  have hw1 (x : ℝ) : w x ≠ 1 := by
    intro he
    have := hw x
    rw [he, one_im] at this
    linarith
  have hz (x : ℝ) (hx : 1 / 2 ≤ x) : riemannZeta (w x) ≠ 0 := by
    rcases lt_or_ge x 1 with h | h
    · exact fun he => hT' _ he (by simp [w]; linarith) (by simpa [w] using h) (hw x)
    exact riemannZeta_ne_zero_of_one_le_re (by simpa [w] using h)
  have hcont : ContinuousOn (fun x : ℝ => logDeriv riemannZeta (w x)) (Icc (1 / 2) 2) := by
    intro x hx
    exact ((continuousAt_logDeriv (analyticAt_riemannZeta (hw1 x)) (hz x hx.1)).comp
      (f := w) (x := x) (by unfold w; fun_prop)).continuousWithinAt
  have hcont' : ContinuousOn (fun x : ℝ => logDeriv (bwPhi T) x) (Icc (1 / 2) c) := by
    intro x hx
    exact ((continuousAt_logDeriv (phi_differentiable.analyticAt _) (phi_ne_zero hT' x hx)).comp
      (f := Complex.ofReal) (x := x) Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hpt (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) c) :
      (logDeriv (bwPhi T) x).im ≤ (logDeriv riemannZeta (w x)).im + 1 / T := by
    let P (s : ℂ) := 2 / (T : ℂ) * (s - 1 / 2) ^ 2 - π / 4 * I * (s - 1 / 2)
    let U (s : ℂ) := s + T * I
    have hD : HasDerivAt P (2 / (T : ℂ) * (2 * (x - 1 / 2)) - π / 4 * I) x := by
      have hd := (hasDerivAt_id (x : ℂ)).sub_const (1 / 2)
      simpa [P] using! ((hd.pow 2).const_mul (2 / (T : ℂ))).sub (hd.const_mul ((π : ℂ) / 4 * I))
    have hU : HasDerivAt U 1 (x : ℂ) := (hasDerivAt_id _).add_const _
    have hne : RiemannXi.riemannXi (U x) ≠ 0 := riemannXi_ne_zero_of_im hT' (Or.inl (hw x))
    have hΦ : bwPhi T = (RiemannXi.riemannXi ∘ U) * (Complex.exp ∘ P) := rfl
    have hx0 : 0 < (w x).re := by simp [w]; linarith [hx.1]
    have hlog : logDeriv (bwPhi T) x =
        (1 / w x + 1 / (w x - 1) + logDeriv Gammaℝ (w x) + logDeriv riemannZeta (w x)) +
          (2 / (T : ℂ) * (2 * (x - 1 / 2)) - π / 4 * I) := by
      rw [hΦ, logDeriv_mul (f := RiemannXi.riemannXi ∘ U) (g := Complex.exp ∘ P) (x : ℂ)
          hne (Complex.exp_ne_zero _)
          ((RiemannXi.differentiable_riemannXi (U x)).comp (x : ℂ) hU.differentiableAt)
          ((Complex.differentiable_exp (P x)).comp (x : ℂ) hD.differentiableAt),
        logDeriv_comp (g := U) (RiemannXi.differentiable_riemannXi _) hU.differentiableAt,
        logDeriv_comp (g := P) (Complex.differentiable_exp _) hD.differentiableAt,
        hU.deriv, mul_one, Complex.logDeriv_exp, Pi.one_apply, one_mul, hD.deriv]
      exact congrArg (· + _) (logDeriv_riemannXi_eq hx0 (hw1 x) (hz x hx.1))
    have h1 : (1 / w x).im ≤ 0 := by
      rw [one_div, inv_im, hw]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)
    have h2 : (1 / (w x - 1)).im ≤ 0 := by
      rw [one_div, inv_im, sub_im, hw, one_im]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)
    have h3 : (logDeriv Gammaℝ (w x)).im ≤ π / 4 + 1 / T := by
      have hψ := ((digamma_im_bounds (z := w x / 2) (by simp; linarith)).2
        (by simp only [div_ofNat_im, hw]; positivity)).2
      rw [show (w x / 2).im = T / 2 by simp [hw], show 1 / (T / 2) = 2 / T by ring] at hψ
      rw [logDeriv_Gammaℝ_eq hx0, ← Complex.ofReal_log Real.pi_pos.le]
      simp only [add_im, mul_im, ofReal_im, neg_re, neg_im, ofReal_re]
      norm_num
      simp only [div_eq_mul_inv] at hψ ⊢
      linarith
    have h4 : (2 / (T : ℂ) * (2 * (x - 1 / 2)) - π / 4 * I).im = -(π / 4) := by
      rw [show 2 / (T : ℂ) = ((2 / T : ℝ) : ℂ) by push_cast; rfl]
      simp
    rw [hlog, add_im, h4, add_im, add_im, add_im]
    linarith
  have hhalf : 1 / 2 ≤ c := by linarith
  have h2 : c ≤ 2 := by linarith
  have hI : IntervalIntegrable (fun x => logDeriv riemannZeta (w x)) volume (1 / 2 : ℝ) c :=
    (hcont.mono (Icc_subset_Icc le_rfl h2)).intervalIntegrable_of_Icc hhalf
  have hI' : IntervalIntegrable (fun x => logDeriv riemannZeta (w x)) volume c 2 :=
    (hcont.mono (Icc_subset_Icc hhalf le_rfl)).intervalIntegrable_of_Icc h2
  have hJ : IntervalIntegrable (fun x : ℝ => logDeriv (bwPhi T) x) volume (1 / 2 : ℝ) c :=
    hcont'.intervalIntegrable_of_Icc hhalf
  have hi := intervalIntegral.integral_mono_on (μ := volume) hhalf
    (f := fun x : ℝ => (logDeriv (bwPhi T) x).im)
    (g := fun x : ℝ => (logDeriv riemannZeta (w x)).im + 1 / T)
    (Complex.continuous_im.comp_continuousOn hcont' |>.intervalIntegrable_of_Icc hhalf)
    (((Complex.continuous_im.comp_continuousOn (hcont.mono (Icc_subset_Icc le_rfl h2))).add
      continuousOn_const).intervalIntegrable_of_Icc hhalf) hpt
  have hi' := intervalIntegral.intervalIntegral_im hI
  have hj' := intervalIntegral.intervalIntegral_im hJ
  simp only [RCLike.im_to_complex] at hi' hj'
  have hRI : IntervalIntegrable (fun x => (logDeriv riemannZeta (w x)).im) volume (1 / 2 : ℝ) c :=
    (Complex.continuous_im.comp_continuousOn (hcont.mono
      (Icc_subset_Icc le_rfl h2))).intervalIntegrable_of_Icc hhalf
  rw [hj', intervalIntegral.integral_add hRI (g := fun _ => 1 / T) intervalIntegrable_const,
    hi', intervalIntegral.integral_const, smul_eq_mul] at hi
  have hs : (pathIntegral (logDeriv riemannZeta) T).im = bwOuter T c -
      (∫ x in (1 / 2 : ℝ)..c, logDeriv riemannZeta (w x)).im := by
    unfold pathIntegral bwOuter
    rw [← intervalIntegral.integral_add_adjacent_intervals hI hI']
    simp only [sub_im, add_im, w]
    ring
  have he : (c - 1 / 2) * (1 / T) ≤ 6 / T := by field_simp; linarith
  rw [hs, bwVar]
  linarith only [hi, he]

/-- Simultaneous control of modulus and argument by the logarithmic series. -/
private theorem phi_centre {T c k q : ℝ} (hT : Real.exp 1 ≤ T) (hc : 1 < c) (hc' : c ≤ 1.12)
    (hk : 0 ≤ k) (hkq : 1 + q ^ 2 ≤ k ^ 2) :
    q * bwOuter T c - Real.log ‖bwPhi T c‖ ≤ k * bwZ c - bwBase T c := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) / Real.log n
  let g := LSeries f
  have hfa : LSeries.abscissaOfAbsConv f ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => ?_⟩
    have hm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hn := Real.log_natCast_nonneg n
    simp only [f, norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg hm, abs_of_nonneg hn]
    rcases hn.eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    exact (div_le_one h).2 ArithmeticFunction.vonMangoldt_le_log
  have hder (s : ℂ) (hs : 1 < s.re) : HasDerivAt g (logDeriv riemannZeta s) s := by
    have hd : HasDerivAt g _ s := LSeries_hasDerivAt (f := f)
      (lt_of_le_of_lt hfa (by exact_mod_cast hs))
    have he : (fun z => Complex.exp (g z)) =ᶠ[𝓝 s] riemannZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
      exact riemannZeta_eq_exp_LSeries hz
    have hh := hd.cexp.congr_of_eventuallyEq he.symm
    refine hd.congr_deriv ?_
    rw [logDeriv_apply, hh.deriv, he.eq_of_nhds]
    field_simp [riemannZeta_ne_zero_of_one_le_re hs.le]
  have hcont (s : ℂ) (hs : 1 < s.re) : ContinuousAt (logDeriv riemannZeta) s := by
    have h1 : s ≠ 1 := by rintro rfl; simp at hs
    have h0 : AnalyticAt ℂ riemannZeta s := Complex.analyticAt_iff_eventually_differentiableAt.2
      (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds h1)
        (fun _ hx => differentiableAt_riemannZeta hx))
    simp only [show logDeriv riemannZeta = fun z => deriv riemannZeta z / riemannZeta z from
      funext (logDeriv_apply _)]
    exact h0.deriv.continuousAt.div h0.continuousAt (riemannZeta_ne_zero_of_one_le_re hs.le)
  have hV : I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + t * I)) =
      g (2 + T * I) - g 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hd (t : ℝ) : HasDerivAt (fun y : ℝ => (2 : ℂ) + y * I) I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add 2
    have h' (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) T) :
        HasDerivAt (fun y : ℝ => g (2 + y * I)) (I * logDeriv riemannZeta (2 + t * I)) t := by
      rw [mul_comm]
      exact (hder _ (by simp)).comp t (hd t)
    have hint : Continuous (fun t : ℝ => I * logDeriv riemannZeta (2 + t * I)) :=
      continuous_iff_continuousAt.2 fun t => continuousAt_const.mul
        ((hcont _ (by simp)).comp (hd t).continuousAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hint.intervalIntegrable _ _)]
    simp
  have hH : (∫ x in c..2, logDeriv riemannZeta (x + T * I)) =
      g (2 + T * I) - g (c + T * I) := by
    have hre (x : ℝ) (hx : x ∈ uIcc c 2) : 1 < ((x : ℂ) + T * I).re := by
      rw [uIcc_of_le (by linarith : c ≤ 2)] at hx
      simpa using hc.trans_le hx.1
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ) + T * I) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp.add_const ((T : ℂ) * I)
    have h' (x : ℝ) (hx : x ∈ uIcc c 2) : HasDerivAt (fun y : ℝ => g (y + T * I))
        (logDeriv riemannZeta (x + T * I)) x := by
      have h := (hder _ (hre x hx)).comp x (hd x)
      rw [mul_one] at h
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (ContinuousOn.intervalIntegrable
      (fun x hx => ((hcont _ (hre x hx)).comp (f := fun y : ℝ => (y : ℂ) + T * I)
        (x := x) (hd x).continuousAt).continuousWithinAt))]
    norm_num
  have hreal (r : ℝ) : (g r).im = 0 := by
    apply Complex.conj_eq_iff_im.1
    unfold g LSeries
    rw [Complex.conj_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    rw [LSeries.term_def, ite_eq_right hn, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow
      (Nat.cast_nonneg n)]
    simp only [f, map_div₀, conj_ofReal]
  let s : ℂ := c + T * I
  have hs : s.re = c := by simp [s]
  have hs1 : 1 < s.re := hs.symm ▸ hc
  have houter : bwOuter T c = (g s).im := by
    unfold bwOuter
    rw [hV, hH, sub_sub_sub_cancel_left, sub_im, show (g 2).im = 0 by simpa using hreal 2, sub_zero]
  have hg : ‖g s‖ ≤ bwZ c := by
    have hsum : LSeriesSummable f s := LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt hfa (by exact_mod_cast hs1))
    have hterm : ∀ n : ℕ, ‖LSeries.term f s n‖ =
        ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ c * Real.log n) := by
      intro n
      rw [LSeries.norm_term_eq]
      by_cases hn : n = 0
      · simp [hn]
      have hm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      simp only [hn, ite_false, f, norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg hm,
        abs_of_nonneg (Real.log_natCast_nonneg n), hs]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
    simp_rw [hterm]
    rw [← log_riemannZeta_eq hc]
    have hp : 0 < (riemannZeta c).re := by
      rw [← riemannZeta_eq_exp_LSeries (by simpa using hc)]
      have him := hreal c
      rw [Complex.exp_re, show (LSeries f c).im = 0 from him, Real.cos_zero, mul_one]
      exact Real.exp_pos _
    exact Real.log_le_log hp ((re_le_norm _).trans (norm_zeta_bw (by simpa using hc)))
  have hjoint : q * (g s).im - (g s).re ≤ k * bwZ c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hk)
    have hsq : ‖g s‖ ^ 2 = (g s).re ^ 2 + (g s).im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have hq := mul_le_mul_of_nonneg_right hkq (sq_nonneg ‖g s‖)
    rw [hsq] at hq ⊢
    linarith [sq_nonneg (q * (g s).re + (g s).im)]
  have h0 : s ≠ 0 := by rintro he; rw [he] at hs1; norm_num at hs1
  have h1 : s ≠ 1 := by rintro he; rw [he] at hs1; norm_num at hs1
  have hG := Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have hfac : RiemannXi.riemannXi s = bwGammaFactor s * Complex.exp (g s) := by
    rw [show Complex.exp (g s) = riemannZeta s from riemannZeta_eq_exp_LSeries hs1,
      RiemannXi.riemannXi_eq_mul_completedRiemannZeta h0 h1, riemannZeta_def_of_ne_zero h0]
    unfold bwGammaFactor
    field_simp
  have hγ : bwGammaFactor s ≠ 0 := mul_ne_zero (div_ne_zero
    (mul_ne_zero h0 (sub_ne_zero.2 h1)) (by norm_num)) hG
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  rw [houter, bwPhi, show (c : ℂ) + T * I = s from rfl, hfac, norm_mul, norm_mul, Complex.norm_exp,
    Complex.norm_exp, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hγ)
      (Real.exp_pos _).ne') (Real.exp_pos _).ne', Real.log_mul (norm_ne_zero_iff.2 hγ)
      (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  have hn : 0 ≤ (2 / (T : ℂ) * ((c : ℂ) - 1 / 2) ^ 2 - π / 4 * I * (c - 1 / 2)).re := by
    rw [show 2 / (T : ℂ) = ((2 / T : ℝ) : ℂ) by push_cast; rfl,
      show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; rfl,
      show (c : ℂ) - 1 / 2 = ((c - 1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_pow]
    simp only [sub_re, ofReal_re, mul_re, mul_im, I_re, I_im, ofReal_im, mul_zero,
      zero_mul, sub_zero]
    positivity
  change _ ≤ k * bwZ c - Real.log ‖bwGammaFactor s‖
  linarith only [hjoint, hn]

private theorem exists_backlund_parameters {T : ℝ} (hT : Real.exp 1 ≤ T) :
    ∃ c u L k : ℝ, IsStripPair c u ∧ 0 < L ∧ L ≤ 0.7 ∧ 0 ≤ k ∧
      1 + (2 * L / π) ^ 2 ≤ k ^ 2 ∧ Real.exp L ≤ 1 + 2 * Real.sin (π * stripWeight c u / 2) ∧
      (stripWeight c u + k) * bwZ c + (1 - stripWeight c u) * bwZ u +
        stripWeight c u * (c - 1 / 2) * Real.log T + 12 / T + 0.004 ≤
        2 * L * (0.10076 * Real.log T + 0.24460 * Real.log (Real.log T) + 7.18) := by
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have ht : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
  have hlog := Real.log_nonneg ht
  have hπ : (3.14159 : ℝ) ≤ π := by linarith [Real.pi_gt_d6]
  have coef (L k : ℝ) (h : 0 ≤ L) (h' : 1 + (2 * L / 3.14159) ^ 2 ≤ k ^ 2) :
      1 + (2 * L / π) ^ 2 ≤ k ^ 2 := by
    refine le_trans ?_ h'
    gcongr
  have green (L p : ℝ) (hL : 0 ≤ L) (hL' : L ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 0.5)
      (hh : (∑ i ∈ Finset.range 8, L ^ i / i.factorial) + L ^ 8 * (8 + 1) / (40320 * 8) ≤
        1 + 2 * ((3.14159 * p / 2) - (3.14159 * p / 2) ^ 3 / 6 - (3.14159 * p / 2) ^ 5 / 100)) :
      Real.exp L ≤ 1 + 2 * Real.sin (π * p / 2) := by
    have he := Real.exp_bound' hL hL' (by decide : 0 < 8)
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one] at he
    have h1 : 0 ≤ 3.14159 * p / 2 := by positivity
    have ha : |3.14159 * p / 2| ≤ 1 := by rw [abs_of_nonneg h1]; linarith
    have hs := (abs_le.1 (Real.sin_bound ha)).1
    rw [abs_of_nonneg h1] at hs
    have hs' := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(π / 2) ≤ 3.14159 * p / 2 by linarith)
      (show π * p / 2 ≤ π / 2 by nlinarith) (by gcongr)
    linarith only [he, hh, hs, hs']
  have logBound (x y : ℝ) (hx : 1 < x) (hy : 0 ≤ y)
      (h : 1 + 1 / (x - 1) ≤ (∑ i ∈ Finset.range 6, (y / 8) ^ i / i.factorial) ^ 8) :
      bwZ x ≤ y := by
    unfold bwZ
    apply (Real.log_le_iff_le_exp (by have := sub_pos.2 hx; positivity)).2
    refine h.trans ?_
    have he := Real.sum_le_exp_of_nonneg (show 0 ≤ y / 8 by positivity) 6
    have h8 := pow_le_pow_left₀ (by positivity) he 8
    rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (y / 8) = y by norm_num; ring] at h8
    exact h8
  by_cases hsmall : Real.log T ≤ 10
  · refine ⟨1.12, 1.6, 0.61, 1.08, by norm_num [IsStripPair], by norm_num, by norm_num,
      by norm_num, coef _ _ (by norm_num) (by norm_num),
      green _ _ (by norm_num) (by norm_num) (by norm_num [stripWeight])
        (by norm_num [stripWeight])
        (by norm_num [stripWeight, Finset.sum_range_succ, Nat.factorial]),
      ?_⟩
    have h1 := logBound 1.12 2.24 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h2 := logBound 1.6 0.99 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have he : 12 / T ≤ 4.42 := by
      rw [div_le_iff₀ hT0]
      linarith [Real.exp_one_gt_d9]
    unfold stripWeight
    linarith only [h1, h2, he, hsmall, hlog]
  have he : 12 / T ≤ 0.001 := by
    have h10 : Real.exp 10 ≤ T := (Real.le_log_iff_exp_le hT0).1 (le_of_not_ge hsmall)
    rw [show (10 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul] at h10
    have h10' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
      (show (2.7 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 10
    rw [div_le_iff₀ hT0]
    linarith only [h10, h10']
  by_cases hmid : Real.log T ≤ 220
  · refine ⟨1.035, 1.28, 0.455, 1.042, by norm_num [IsStripPair], by norm_num, by norm_num,
      by norm_num, coef _ _ (by norm_num) (by norm_num),
      green _ _ (by norm_num) (by norm_num) (by norm_num [stripWeight])
        (by norm_num [stripWeight])
        (by norm_num [stripWeight, Finset.sum_range_succ, Nat.factorial]),
      ?_⟩
    have h1 := logBound 1.035 3.39 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h2 := logBound 1.28 1.53 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    unfold stripWeight
    by_cases h100 : Real.log T ≤ 100
    · linarith only [h1, h2, he, h100, hlog]
    have hl : 4 ≤ Real.log (Real.log T) := by
      apply (Real.le_log_iff_exp_le (by linarith : 0 < Real.log T)).2
      rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      linarith [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4]
    linarith only [h1, h2, he, hmid, hl]
  refine ⟨1.022, 1.19, 0.35908, 1.026, by norm_num [IsStripPair], by norm_num, by norm_num,
    by norm_num, coef _ _ (by norm_num) (by norm_num),
    green _ _ (by norm_num) (by norm_num) (by norm_num [stripWeight])
      (by norm_num [stripWeight]) (by norm_num [stripWeight, Finset.sum_range_succ, Nat.factorial]),
    ?_⟩
  have h1 := logBound 1.022 3.84 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 := logBound 1.19 1.84 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : 5.3 ≤ Real.log (Real.log T) := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < Real.log T)).2
    rw [show (5.3 : ℝ) = (5 : ℕ) * (1 : ℝ) + 0.3 by norm_num, Real.exp_add, Real.exp_nat_mul]
    have hh := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5)
      (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 0.3) (by norm_num))
      (Real.exp_pos _).le (by positivity)
    linarith only [hh, hmid]
  unfold stripWeight
  linarith only [h1, h2, he, hmid, hl]

/-- (D) Explicit upper bound for `S(T) = π⁻¹ arg ζ(1/2 + iT)`. -/
private theorem im_pathIntegral_logDeriv_riemannZeta_le {T : ℝ} (hT : Real.exp 1 ≤ T)
    (hT' : NotOrdinate T) :
    (pathIntegral (logDeriv riemannZeta) T).im / π ≤
      0.10076 * Real.log T + 0.24460 * Real.log (Real.log T) + 7.18 := by
  obtain ⟨c, u, L, k, hcu, hL, hL', hk, hkq, hg, hp⟩ := exists_backlund_parameters hT
  obtain ⟨hc, hc', hcu', hu⟩ := id hcu
  have hleft : ∀ z : ℂ, z.re = 1 - c → ‖bwPhi T z‖ ≤
      Real.exp (bwBase T c + bwZ c + 9 / T) := by
    intro z hz
    have hh := phi_edge hT hc le_rfl (by linarith) (1 - conj z) (by simp [hz])
    rw [phi_symm, norm_conj, conj_conj, sub_self, zero_div, zero_mul, add_zero] at hh
    exact hh
  have hstrip := strip_backlund hcu hL hg phi_differentiable (phi_symm T)
    (phi_bounded hT hcu (fun _ => critical_line_bound)) hleft
    (phi_edge hT hc hcu'.le hu) (phi_ne_zero hT')
  have houter := phi_centre hT hc hc' hk hkq
  have hhor := phi_horizontal hT hT' hc hc'
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have hw : (1 - stripWeight c u) * ((u - c) / 2) = stripWeight c u * (c - 1 / 2) := by
    unfold stripWeight
    have : 0 < u + c - 1 := by linarith
    field_simp
    ring
  have hq : 2 * L / π ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hq0 : 0 < 2 * L / π := by positivity
  have herr := mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ 6 / T)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * L by positivity)
  have hmul := congrArg (· * Real.log T) hw
  have hhor' := mul_le_mul_of_nonneg_left hhor hq0.le
  simp only [div_eq_mul_inv] at hp hstrip houter hhor' herr hmul ⊢
  linarith only [hp, hstrip, houter, hhor', herr, hmul]

/-- (E1) Just above any height, heights are not ordinates and the count does not change. -/
private theorem eventually_notOrdinate_and_count_eq (T : ℝ) :
    ∀ᶠ T' in 𝓝[>] T, NotOrdinate T' ∧ zetaZeroCount T' = zetaZeroCount T := by
  have hfin := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc T (T + 1))).inter_riemannZetaZeros_finite
  have hev1 : ∀ᶠ T' in 𝓝[>] T, T' < T + 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show T < T + 1 by linarith)] with x hx using hx.2
  have hev2 : ∀ᶠ T' in 𝓝[>] T, ∀ ρ ∈ (Icc (0 : ℝ) 1 ×ℂ Icc T (T + 1)) ∩ riemannZetaZeros,
      T < ρ.im → T' < ρ.im := by
    refine (Filter.eventually_all_finite hfin).2 fun ρ _ => ?_
    by_cases hρ : T < ρ.im
    · filter_upwards [Ioo_mem_nhdsGT hρ] with x hx using fun _ => hx.2
    · exact Eventually.of_forall fun x h => absurd h hρ
  filter_upwards [hev1, hev2, self_mem_nhdsWithin] with T' h1 h2 h3
  have h3' : T < T' := h3
  have key : ∀ ρ ∈ riemannZetaZeros, 0 < ρ.re → ρ.re < 1 → T < ρ.im → T' < ρ.im := by
    intro ρ hρ h0 hlt hT
    by_contra hle
    push Not at hle
    exact absurd (h2 ρ ⟨⟨⟨h0.le, hlt.le⟩, ⟨hT.le, by linarith⟩⟩, hρ⟩ hT) (not_lt.mpr hle)
  refine ⟨fun ρ hρ h0 hlt him => ?_, ?_⟩
  · have := key ρ (mem_riemannZetaZeros.mpr hρ) h0 hlt (by rw [him]; exact h3')
    rw [him] at this
    exact lt_irrefl _ this
  · have hset : riemannZetaZeros ∩ {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T'} =
        riemannZetaZeros ∩ {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T} := by
      ext ρ
      constructor
      · rintro ⟨hρ, h0, hlt, hpos, hle⟩
        refine ⟨hρ, h0, hlt, hpos, ?_⟩
        by_contra hgt
        push Not at hgt
        exact absurd hle (not_le.mpr (key ρ hρ h0 hlt hgt))
      · rintro ⟨hρ, h0, hlt, hpos, hle⟩
        exact ⟨hρ, h0, hlt, hpos, hle.trans h3'.le⟩
    rw [zetaZeroCount_eq_finsum, zetaZeroCount_eq_finsum, hset]

/-- (E2) The bound is continuous at every height `T ≥ e`. -/
private theorem continuousAt_bwBound {T : ℝ} (hT : Real.exp 1 ≤ T) : ContinuousAt bwBound T := by
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have hlog : 0 < Real.log T := by
    have : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
    linarith
  have h1 : ContinuousAt Real.log T := Real.continuousAt_log hT0.ne'
  have h2 : ContinuousAt (fun x => Real.log (Real.log x)) T := h1.log hlog.ne'
  have h3 : ContinuousAt (fun x => Real.log (x / (2 * π * Real.exp 1))) T :=
    (continuousAt_id.div_const _).log (div_pos hT0 (by positivity)).ne'
  unfold bwBound
  exact ((((continuousAt_id.div_const _).mul h3).add (continuousAt_const.mul h1)).add
    (continuousAt_const.mul h2)).add continuousAt_const

/-! #### Assembly -/

/-- `N(T) ≤ π⁻¹ Im ∫ ξ'/ξ` along the path, for heights that are not ordinates. -/
private theorem zetaZeroCount_le_im_pathIntegral {T : ℝ} (hT : 0 < T) (hT' : NotOrdinate T) :
    (zetaZeroCount T : ℝ) ≤ (pathIntegral (logDeriv RiemannXi.riemannXi) T).im / π := by
  have h1 := rectIntegral_logDeriv_eq_sum_order RiemannXi.differentiable_riemannXi
    (z := -1 - T * I) (w := 2 + T * I) (by simp; norm_num) (by simp; linarith)
    (riemannXi_ne_zero_of_mem_boundary hT')
  rw [rectIntegral_logDeriv_riemannXi hT'] at h1
  have hre : (-1 - T * I).re = -1 := by simp
  have him : (-1 - T * I).im = -T := by simp
  have hre' : (2 + T * I).re = 2 := by simp
  have him' : (2 + T * I).im = T := by simp
  rw [hre, him, hre', him'] at h1
  set n := ∑ᶠ ρ ∈ (Ioo (-1 : ℝ) 2 ×ℂ Ioo (-T) T) ∩ RiemannXi.riemannXi ⁻¹' {0},
    (analyticOrderAt RiemannXi.riemannXi ρ).toNat with hn
  have h2 : 4 * (pathIntegral (logDeriv RiemannXi.riemannXi) T).im = 2 * π * n := by
    have := congrArg Complex.im h1
    simpa using this
  have h3' : 2 * zetaZeroCount T ≤ n := two_mul_zetaZeroCount_le hT'
  have h3 : (2 * zetaZeroCount T : ℝ) ≤ n := by exact_mod_cast h3'
  rw [le_div_iff₀ Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- The first Bellotti–Wong bound at heights that are not ordinates. -/
private theorem zetaZeroCount_le_bwBound_of_notOrdinate {T : ℝ} (hT : Real.exp 1 ≤ T)
    (hT' : NotOrdinate T) : (zetaZeroCount T : ℝ) ≤ bwBound T := by
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have hA := zetaZeroCount_le_im_pathIntegral hT0 hT'
  rw [im_pathIntegral_logDeriv_riemannXi hT0 hT'] at hA
  have hC := im_pathIntegral_logDeriv_Gammaℝ_le hT
  have hD := im_pathIntegral_logDeriv_riemannZeta_le hT hT'
  set G := (pathIntegral (logDeriv Gammaℝ) T).im
  set Z := (pathIntegral (logDeriv riemannZeta) T).im
  have hπ : 0 < π := Real.pi_pos
  have hsplit : (π + G + Z) / π = 1 + G / π + Z / π := by field_simp
  have hG : G / π ≤ (T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8 + 6 / (25 * T)) / π :=
    div_le_div_of_nonneg_right hC hπ.le
  have hG' : (T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8 + 6 / (25 * T)) / π =
      T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 1 / 8 + 6 / (25 * π * T) := by
    field_simp
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsmall : 6 / (25 * π * T) ≤ 0.02844 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d2]
  unfold bwBound
  rw [hsplit] at hA
  linarith

/-- **First Bellotti–Wong bound on the zero-counting function.** For every real number
$T \ge e$, the number $N(T)$ of zeros $\rho = \beta + i\gamma$ of the Riemann zeta function with
$0 < \beta < 1$ and $0 < \gamma \le T$, counted with multiplicity, satisfies
$$
N(T) \le \frac{T}{2\pi} \log \frac{T}{2\pi e} + 0.10076 \log T + 0.24460 \log \log T + 8.08344.
$$

This bound is sharper than the second Bellotti–Wong bound for $T$ above about $e^{447.981}$. -/
public theorem bellotti_wong_zero_count_bound (T : ℝ) (hT : Real.exp 1 ≤ T) :
    (zetaZeroCount T : ℝ) ≤ T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))
      + 0.10076 * Real.log T + 0.24460 * Real.log (Real.log T) + 8.08344 := by
  change (zetaZeroCount T : ℝ) ≤ bwBound T
  have hlim : Tendsto bwBound (𝓝[>] T) (𝓝 (bwBound T)) :=
    (continuousAt_bwBound hT).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_notOrdinate_and_count_eq T, self_mem_nhdsWithin] with T' hT' hT'T
  rw [← hT'.2]
  exact zetaZeroCount_le_bwBound_of_notOrdinate (hT.trans (le_of_lt hT'T)) hT'.1

end MetaMathlibExt
