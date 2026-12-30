/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.PartialFractions

/-!
# The classical zero-free region with constant `34.82`

The Riemann zeta function has no zero `σ + i t` with `|t| ≥ 2` and
`σ > 1 - 1 / (34.82 log |t|)`. Hence the classical zero-free-region constant `C₈` of
Optimization Problem 8a, the infimum of the admissible constants, is at most `34.82`.

## Main result

* `upperBound_dlVP1899_holds`: `classicalZeroFreeRegionConstant ≤ 34.82`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

open Complex

/-- The classical zero-free boundary `1 - 1 / (R * log t)`. -/
noncomputable def classicalZeroFreeThreshold (R t : ℝ) : ℝ :=
  1 - 1 / (R * Real.log t)

/-- A complex number lies in the open region excluded by a candidate `R` when
its ordinate satisfies `|t| ≥ 2` and its real part satisfies the source's
strict inequality `σ > 1 - 1 / (R * log |t|)`.

Binder map: `R` is the candidate constant; `s.re` is `σ`; `s.im` is `t`.
The first conjunct is also the domain guard making `Real.log |t|` positive.
-/
def InClassicalZeroFreeRegion (R : ℝ) (s : ℂ) : Prop :=
  2 ≤ |s.im| ∧ classicalZeroFreeThreshold R |s.im| < s.re

/-- A candidate constant is admitted exactly when it is positive and the
Riemann zeta function has no zero in its associated open region.

Binder map: `R` is the source's constant and `s` ranges over every complex
number `σ + it`.  Positivity excludes the totalized-division degeneration at
`R = 0`.
-/
def IsAdmissibleConstant (R : ℝ) : Prop :=
  0 < R ∧ ∀ s : ℂ, InClassicalZeroFreeRegion R s → riemannZeta s ≠ 0

/-- The set of all positive constants satisfying the source's zero-free
condition. -/
def admissibleConstants : Set ℝ :=
  {R | IsAdmissibleConstant R}

/-- `C₈ = R`, the optimized object itself: the infimum of all admissible
classical zero-free-region constants. -/
noncomputable def classicalZeroFreeRegionConstant : ℝ :=
  sInf admissibleConstants

/-- The statement that `C₈ ≤ 34.82`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_dlVP1899 : Prop :=
  classicalZeroFreeRegionConstant ≤ 34.82

/-- At a zero `ρ` of `ζ`, the order of vanishing is at least one. Adapted from the private
lemma `zero_mult_pos` of
`MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZeroFreeRegion`. -/
private lemma one_le_analyticOrderNatAt_riemannZeta {ρ : ℂ} (hρ : riemannZeta ρ = 0) :
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have h1 : ρ ≠ 1 := fun e => riemannZeta_one_ne_zero (e ▸ hρ)
  refine ENat.toNat_pos ((analyticOn_riemannZeta ρ h1).analyticOrderAt_ne_zero.mpr hρ) ?_
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (x := 2) (by simp) h1 ?_
  rw [analyticOrderAt_eq_zero.mpr (.inr (riemannZeta_ne_zero_of_one_le_re (by norm_num)))]
  simp

/-- For `Re s > 1`, the pole and Gamma-factor terms bound `-Re ζ'/ζ (s)` from above. A zero `ρ`
of `ζ` with `Re ρ > 0` improves the bound by `Re (1 / (s - ρ))`. Both cases come from
`MetaMathlibExt.riemannZeta_partial_fraction_le`. -/
private lemma neg_re_logDeriv_riemannZeta_le_pole_add_digamma {s : ℂ} (hs : 1 < s.re) :
    -(deriv riemannZeta s / riemannZeta s).re ≤ (1 / (s - 1)).re +
      ((Complex.digamma (s / 2 + 1)).re - Real.log Real.pi) / 2 ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re →
      -(deriv riemannZeta s / riemannZeta s).re ≤ (1 / (s - 1)).re +
        ((Complex.digamma (s / 2 + 1)).re - Real.log Real.pi) / 2 - (1 / (s - ρ)).re := by
  refine ⟨?_, fun ρ hρ hρ0 => ?_⟩
  · have h := MetaMathlibExt.riemannZeta_partial_fraction_le hs ∅ (by simp)
    rw [Finset.sum_empty] at h
    linarith
  · have h := MetaMathlibExt.riemannZeta_partial_fraction_le hs {ρ} (by simp [hρ, hρ0])
    rw [Finset.sum_singleton] at h
    have hρ1 : ρ.re < 1 := lt_of_not_ge fun h1 => riemannZeta_ne_zero_of_one_le_re h1 hρ
    have hterm : 0 ≤ (1 / (s - ρ)).re := by
      rw [one_div, Complex.inv_re, Complex.sub_re]
      exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
    have hm : (1 : ℝ) ≤ analyticOrderNatAt riemannZeta ρ :=
      mod_cast one_le_analyticOrderNatAt_riemannZeta hρ
    linarith [le_mul_of_one_le_left hterm hm]

/-- `ψ (x) ≤ log x` for real `x > 0`, from the convexity of `log Γ`. -/
private lemma deriv_Gamma_div_le_log {x : ℝ} (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x ≤ Real.log x := by
  have hU : ∀ m : ℕ, x ≠ -(m : ℝ) := by
    intro m h
    have : x ≤ 0 := by rw [h]; exact neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith
  have hΓ : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hdiff : DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x :=
    (Real.differentiableAt_Gamma hU).log hΓ.ne'
  have h := Real.convexOn_log_Gamma.deriv_le_slope (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1)) (by linarith) hdiff
  rw [slope_def_field, show x + 1 - x = 1 by ring, div_one] at h
  simp only [Function.comp_apply] at h
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' hΓ.ne', add_sub_cancel_right] at h
  have e : (Real.log ∘ Real.Gamma) = fun t => Real.log (Real.Gamma t) := rfl
  rw [e, Real.deriv_log_Gamma x hx] at h
  exact h

/-- One step of the integral comparison: `g (a + 1) ≤ H (a) - H (a + 1)` for
`g v = y² / (v (v² + y²))` and `H v = log (1 + y² / v²) / 2`. -/
private lemma sq_div_le_half_log_sub {y a : ℝ} (ha : 0 < a) :
    y ^ 2 / ((a + 1) * ((a + 1) ^ 2 + y ^ 2)) ≤
      Real.log (1 + y ^ 2 / a ^ 2) / 2 - Real.log (1 + y ^ 2 / (a + 1) ^ 2) / 2 := by
  set f : ℝ → ℝ := fun v => -(Real.log (1 + y ^ 2 / v ^ 2) / 2)
  have hderiv : ∀ v : ℝ, 0 < v → HasDerivAt f (y ^ 2 / (v * (v ^ 2 + y ^ 2))) v := by
    intro v hv
    have h1 : HasDerivAt (fun v : ℝ => 1 + y ^ 2 / v ^ 2) (-(2 * y ^ 2 / v ^ 3)) v := by
      have h0 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by
        simpa using hasDerivAt_pow 2 v
      have := (h0.inv (by positivity)).const_mul (y ^ 2) |>.const_add 1
      convert this using 1
      · funext w; simp [div_eq_mul_inv]
      · field_simp
    have hpos : 0 < 1 + y ^ 2 / v ^ 2 := by positivity
    have h2 := ((h1.log hpos.ne').div_const 2).neg
    convert h2 using 1
    field_simp
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) := fun v hv =>
    (hderiv v (by linarith [hv.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a (a + 1))) := by
    rw [interior_Icc]
    exact fun v hv => (hderiv v (by linarith [hv.1])).differentiableAt.differentiableWithinAt
  have hle : ∀ v ∈ interior (Set.Icc a (a + 1)),
      y ^ 2 / ((a + 1) * ((a + 1) ^ 2 + y ^ 2)) ≤ deriv f v := by
    rw [interior_Icc]
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    rw [(hderiv v hv0).deriv]
    apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
    have h1 : v ≤ a + 1 := hv.2.le
    have h2 : v ^ 2 + y ^ 2 ≤ (a + 1) ^ 2 + y ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by linarith)
  have key := (convex_Icc a (a + 1)).mul_sub_le_image_sub_of_le_deriv hcont hdiff hle a
    ⟨le_refl _, by linarith⟩ (a + 1) ⟨by linarith, le_refl _⟩ (by linarith)
  simp only [f] at key
  linarith

/-- **Digamma bound.** `Re ψ (w) ≤ log ‖w‖ + 1 / Re w` for `Re w > 1`. -/
private lemma re_digamma_le {w : ℂ} (hw : 1 < w.re) :
    (Complex.digamma w).re ≤ Real.log ‖w‖ + 1 / w.re := by
  set x := w.re with hx
  set y := w.im with hy
  have hx0 : 0 < x := by linarith
  set g : ℕ → ℝ := fun j => y ^ 2 / ((x + j) * ((x + j) ^ 2 + y ^ 2))
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  -- the series for `Re ψ (w) - ψ (x)`
  have hxc : 1 < ((x : ℂ)).re := by simpa using hw
  have hS := (Complex.hasSum_digamma_series w hw).sub (Complex.hasSum_digamma_series (x : ℂ) hxc)
  have hS' := Complex.hasSum_re hS
  have hterm : ∀ j : ℕ, (Complex.digammaSeriesTerm j w - Complex.digammaSeriesTerm j (x : ℂ)).re =
      g j := by
    intro j
    have hxj : 0 < x + j := by positivity
    have e0 : Complex.digammaSeriesTerm j w - Complex.digammaSeriesTerm j (x : ℂ) =
        1 / ((j : ℂ) + x) - 1 / ((j : ℂ) + w) := by
      simp only [Complex.digammaSeriesTerm]; ring
    have e1 : (j : ℂ) + w = ⟨x + j, y⟩ := by
      apply Complex.ext
      · simp [x]; ring
      · simp [y]
    have e2 : (j : ℂ) + (x : ℂ) = ⟨x + j, 0⟩ := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [e0, e1, e2, Complex.sub_re, one_div, one_div, Complex.inv_re, Complex.inv_re,
      Complex.normSq_mk, Complex.normSq_mk]
    simp only [g]
    have : (x + j) * (x + j) + y * y ≠ 0 := by
      have := mul_pos hxj hxj
      nlinarith [mul_self_nonneg y]
    field_simp
    ring
  simp only [hterm] at hS'
  -- partial sums of `g`
  have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), g j ≤
      g 0 + Real.log (1 + y ^ 2 / x ^ 2) / 2 - Real.log (1 + y ^ 2 / (x + n) ^ 2) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep := sq_div_le_half_log_sub (y := y) (a := x + k) (by positivity)
      have e : g (k + 1) = y ^ 2 / ((x + k + 1) * ((x + k + 1) ^ 2 + y ^ 2)) := by
        simp only [g]; push_cast; ring_nf
      push_cast
      rw [e, show x + ((k : ℝ) + 1) = x + k + 1 by ring]
      linarith
  have hbound : ∑' j, g j ≤ g 0 + Real.log (1 + y ^ 2 / x ^ 2) / 2 := by
    apply Real.tsum_le_of_sum_range_le hg0
    intro n
    rcases n with _ | n
    · simp only [Finset.range_zero, Finset.sum_empty]
      have := hg0 0
      have : 0 ≤ Real.log (1 + y ^ 2 / x ^ 2) := Real.log_nonneg (by
        have : 0 ≤ y ^ 2 / x ^ 2 := by positivity
        linarith)
      linarith
    · have h1 := hpart n
      have h2 : 0 ≤ Real.log (1 + y ^ 2 / (x + n) ^ 2) := Real.log_nonneg (by
        have : 0 ≤ y ^ 2 / (x + n) ^ 2 := by positivity
        linarith)
      linarith
  -- `Re ψ (x) ≤ log x`
  have hψx : (Complex.digamma (x : ℂ)).re ≤ Real.log x := by
    rw [Complex.digamma_ofReal_of_pos x hx0, Complex.ofReal_re]
    exact deriv_Gamma_div_le_log hx0
  have hsum : (Complex.digamma w - Complex.digamma (x : ℂ)).re = ∑' j, g j := by
    have := hS'.tsum_eq
    rw [this]
    simp only [Complex.sub_re, Complex.add_re]
    ring
  have hnorm : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hlogw : Real.log ‖w‖ = Real.log x + Real.log (1 + y ^ 2 / x ^ 2) / 2 := by
    have hw0 : 0 < ‖w‖ := by
      apply norm_pos_iff.mpr
      intro h
      have : w.re = 0 := by rw [h]; simp
      linarith
    have e1 : 1 + y ^ 2 / x ^ 2 = ‖w‖ ^ 2 / x ^ 2 := by rw [hnorm]; field_simp
    rw [e1, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hg0x : g 0 ≤ 1 / x := by
    simp only [g, Nat.cast_zero, add_zero]
    rw [div_le_div_iff₀ (by positivity) hx0]
    nlinarith [sq_nonneg x, sq_nonneg y]
  have : (Complex.digamma w).re = (Complex.digamma (x : ℂ)).re + ∑' j, g j := by
    rw [← hsum, Complex.sub_re]; ring
  rw [this, hlogw]
  linarith

/-- Real part of a term of the von Mangoldt `L`-series on a vertical line. -/
private lemma re_term_vonMangoldt (σ u : ℝ) (n : ℕ) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ + u * I) n).re =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (u * Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : (n : ℂ) ^ ((σ : ℂ) + u * I) =
      (((n : ℝ) ^ σ : ℝ) : ℂ) * Complex.exp ((u * Real.log n : ℝ) * I) := by
    rw [Complex.cpow_add _ _ hn0, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hnpos.le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnpos.ne'),
      ← Complex.ofReal_log hnpos.le]
    push_cast
    ring_nf
  rw [hpow]
  have hv : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hnpos σ
  have e : (ArithmeticFunction.vonMangoldt n : ℂ) /
      ((((n : ℝ) ^ σ : ℝ) : ℂ) * Complex.exp ((u * Real.log n : ℝ) * I)) =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) *
        Complex.exp ((-(u * Real.log n) : ℝ) * I) := by
    rw [show ((-(u * Real.log n) : ℝ) : ℂ) * I = -(((u * Real.log n : ℝ) : ℂ) * I) by
        push_cast; ring,
      Complex.exp_neg]
    have := Complex.exp_ne_zero (((u * Real.log n : ℝ) : ℂ) * I)
    have hv' : (((n : ℝ) ^ σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    push_cast
    field_simp
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- **The `5`–`8`–`4`–`1` inequality.** For real `σ > 1` and `t`,
`5 Re (-ζ'/ζ (σ)) + 8 Re (-ζ'/ζ (σ + i t)) + 4 Re (-ζ'/ζ (σ + 2 i t)) + Re (-ζ'/ζ (σ + 3 i t)) ≥ 0`,
since `5 + 8 cos θ + 4 cos 2θ + cos 3θ = 2 (1 + cos θ) (1 + 2 cos θ) ^ 2 ≥ 0`. -/
private lemma five_eight_four_one {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ 5 * (-(deriv riemannZeta σ / riemannZeta σ)).re
      + 8 * (-(deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I))).re
      + 4 * (-(deriv riemannZeta (σ + 2 * t * I) / riemannZeta (σ + 2 * t * I))).re
      + (-(deriv riemannZeta (σ + 3 * t * I) / riemannZeta (σ + 3 * t * I))).re := by
  set Λ : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hL : ∀ u : ℝ, -(deriv riemannZeta ((σ : ℂ) + u * I) / riemannZeta ((σ : ℂ) + u * I)) =
      LSeries Λ (σ + u * I) := by
    intro u
    rw [← neg_div, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div]
    simpa using hσ
  have hsum : ∀ u : ℝ, LSeriesSummable Λ (σ + u * I) := fun u =>
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  have hre : ∀ u : ℝ, (LSeries Λ (σ + u * I)).re =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (u * Real.log n) := by
    intro u
    rw [LSeries, Complex.re_tsum (hsum u)]
    exact tsum_congr fun n => re_term_vonMangoldt σ u n
  have hsr : ∀ u : ℝ, Summable fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (u * Real.log n) := by
    intro u
    have := (Complex.reCLM.summable (hsum u))
    refine this.congr fun n => ?_
    simp only [Complex.reCLM_apply]
    exact re_term_vonMangoldt σ u n
  have hL0 : -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)) =
      LSeries Λ ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) := by
    rw [← hL 0]; simp
  have e2 : (σ : ℂ) + 2 * t * I = (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
  have e3 : (σ : ℂ) + 3 * t * I = (σ : ℂ) + ((3 * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [e2, e3, hL0, hL t, hL (2 * t), hL (3 * t), hre 0, hre t, hre (2 * t), hre (3 * t),
    ← (hsr 0).tsum_mul_left, ← (hsr t).tsum_mul_left, ← (hsr (2 * t)).tsum_mul_left,
    ← ((hsr 0).mul_left 5).tsum_add ((hsr t).mul_left 8),
    ← (((hsr 0).mul_left 5).add ((hsr t).mul_left 8)).tsum_add ((hsr (2 * t)).mul_left 4),
    ← ((((hsr 0).mul_left 5).add ((hsr t).mul_left 8)).add ((hsr (2 * t)).mul_left 4)).tsum_add
      (hsr (3 * t))]
  refine tsum_nonneg fun n => ?_
  set θ := t * Real.log n
  have hq : 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have h2 : Real.cos (2 * t * Real.log n) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [show 2 * t * Real.log n = 2 * θ by ring, Real.cos_two_mul]
  have h3 : Real.cos (3 * t * Real.log n) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show 3 * t * Real.log n = 3 * θ by ring, Real.cos_three_mul]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [h2, h3]
  have hc := Real.neg_one_le_cos θ
  have hp : 0 ≤ 5 + 8 * Real.cos θ + 4 * (2 * Real.cos θ ^ 2 - 1)
      + (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) := by
    have : 5 + 8 * Real.cos θ + 4 * (2 * Real.cos θ ^ 2 - 1) + (4 * Real.cos θ ^ 3 - 3 * Real.cos θ)
        = (1 + Real.cos θ) * (1 + 2 * Real.cos θ) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [mul_nonneg hq hp]

/-- `-Re ζ'/ζ (σ) ≤ 1 / (σ - 1)` for `1 < σ ≤ 2`. -/
private lemma neg_re_logDeriv_riemannZeta_real_le {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    -(deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / (σ - 1) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have h := (neg_re_logDeriv_riemannZeta_le_pole_add_digamma hs).1
  have hψ : (Complex.digamma ((σ : ℂ) / 2 + 1)).re ≤ Real.log 2 := by
    have e : (σ : ℂ) / 2 + 1 = ((σ / 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.digamma_ofReal_of_pos _ (by linarith), Complex.ofReal_re]
    exact (deriv_Gamma_div_le_log (by linarith)).trans
      (Real.log_le_log (by linarith) (by linarith))
  have hπ : Real.log 2 ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  have h1 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re]
  linarith

/-- `log 3 ≥ 2 log 2 - 1 / 3`. -/
private lemma log_three_ge : 2 * Real.log 2 - 1 / 3 ≤ Real.log 3 := by
  have h1 : Real.log (4 / 3) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (4 / 3) = Real.log 4 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  linarith

/-- `-Re ζ'/ζ (σ + i y) ≤ log |y| / 2 + 1 / 8` for `1 < σ ≤ 2`, `|y| ≥ 2`, improved by
`1 / (σ - β)` when `β + i y` is a zero of `ζ` with `β > 0`. -/
private lemma neg_re_logDeriv_riemannZeta_le {σ y : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    (hy : 2 ≤ |y|) :
    -(deriv riemannZeta (σ + y * I) / riemannZeta (σ + y * I)).re ≤ Real.log |y| / 2 + 1 / 8 ∧
    ∀ β : ℝ, 0 < β → riemannZeta (β + y * I) = 0 →
      -(deriv riemannZeta (σ + y * I) / riemannZeta (σ + y * I)).re ≤
        Real.log |y| / 2 + 1 / 8 - 1 / (σ - β) := by
  set s : ℂ := σ + y * I with hs_def
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hs : 1 < s.re := by rw [hsre]; exact hσ
  obtain ⟨hA, hB⟩ := neg_re_logDeriv_riemannZeta_le_pole_add_digamma hs
  have hy2 : 4 ≤ y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  -- the pole term
  have hpole : (1 / (s - 1)).re ≤ 1 / 4 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hsre, hsim,
      sub_zero]
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  -- the digamma term
  set w : ℂ := s / 2 + 1 with hw
  have hwre : w.re = σ / 2 + 1 := by simp [w, hsre]
  have hwim : w.im = y / 2 := by simp [w, hsim]
  have hψ := re_digamma_le (w := w) (by rw [hwre]; linarith)
  have hwnorm : ‖w‖ ≤ 9 / 8 * |y| := by
    have h1 : ‖w‖ ^ 2 = (σ / 2 + 1) ^ 2 + (y / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwre, hwim]; ring
    have h2 : ‖w‖ ^ 2 ≤ (9 / 8 * |y|) ^ 2 := by
      rw [h1]; nlinarith [sq_abs y]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2
  have hy0 : 0 < |y| := by linarith
  have hlogw : Real.log ‖w‖ ≤ Real.log |y| + 1 / 8 := by
    have hw0 : 0 < ‖w‖ := by
      apply norm_pos_iff.mpr
      intro h
      have := congrArg Complex.re h
      rw [hwre] at this
      simp at this
      linarith
    have h98 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
    calc Real.log ‖w‖ ≤ Real.log (9 / 8 * |y|) := Real.log_le_log hw0 hwnorm
      _ = Real.log (9 / 8) + Real.log |y| := Real.log_mul (by norm_num) hy0.ne'
      _ ≤ Real.log |y| + 1 / 8 := by linarith
  have hinv : 1 / w.re ≤ 2 / 3 := by
    rw [hwre, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hπ : 2 * Real.log 2 - 1 / 3 ≤ Real.log Real.pi :=
    log_three_ge.trans (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three]))
  have hl2 := Real.log_two_gt_d9
  constructor
  · linarith
  · intro β hβ hζ
    have hB := hB (β + y * I) hζ (by simpa using hβ)
    have e : (1 / (s - (β + y * I))).re = 1 / (σ - β) := by
      rw [show s - (β + y * I) = ((σ - β : ℝ) : ℂ) by simp only [s]; push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [e] at hB
    linarith

/-- The closing real inequality. -/
private lemma final_arith {L β : ℝ} (hL : Real.log 2 ≤ L) (hβ : β < 1)
    (H : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → 8 / (σ - β) ≤ 5 / (σ - 1) + 13 / 2 * L + 15 / 4) :
    β ≤ 1 - 1 / (34.82 * L) := by
  have hl2 := Real.log_two_gt_d9
  have hL0 : 0.69 < L := by linarith
  set Λ := L + 15 / 26 with hΛdef
  have hΛ : 0 < Λ := by linarith
  set σ := 1 + 1 / (5 * Λ) with hσdef
  have hpos : 0 < 1 / (5 * Λ) := by positivity
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by
    have : 1 / (5 * Λ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have h := H σ hσ1 hσ2
  have e1 : 5 / (σ - 1) = 25 * Λ := by
    rw [hσdef, add_sub_cancel_left]; field_simp; ring
  rw [e1] at h
  have hσβ : 0 < σ - β := by linarith
  have h' : 8 / (σ - β) ≤ 63 / 2 * Λ := by rw [hΛdef] at h ⊢; linarith
  have h'' : 16 / (63 * Λ) ≤ σ - β := by
    rw [div_le_iff₀ hσβ] at h'
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc : 1 / (34.82 * L) ≤ 17 / (315 * Λ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hΛdef]
    nlinarith
  have e2 : 17 / (315 * Λ) = 16 / (63 * Λ) - 1 / (5 * Λ) := by field_simp; ring
  rw [hσdef] at h''
  linarith

/-- The zero-free region with constant `34.82`. -/
private lemma isAdmissibleConstant_3482 : IsAdmissibleConstant 34.82 := by
  refine ⟨by norm_num, fun s hs hζ => ?_⟩
  obtain ⟨h2, hlt⟩ := hs
  unfold classicalZeroFreeThreshold at hlt
  set t := s.im with ht
  set β := s.re with hβ
  set L := Real.log |t| with hLdef
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hLpos : 0 < L := by linarith
  have hβ1 : β < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hζ
  have hβ0 : 0 < β := by
    have : 1 / (34.82 * L) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hs_eq : s = (β : ℂ) + t * I := (Complex.re_add_im s).symm
  have hζ' : riemannZeta ((β : ℂ) + t * I) = 0 := by rw [← hs_eq]; exact hζ
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at h2; norm_num at h2
  have hl2t : Real.log |2 * t| = Real.log 2 + L := by
    rw [abs_mul, abs_two, Real.log_mul (by norm_num) (abs_ne_zero.mpr ht0)]
  have hl3t : Real.log |3 * t| = Real.log 3 + L := by
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num, Real.log_mul (by norm_num) (abs_ne_zero.mpr ht0)]
  have H : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → 8 / (σ - β) ≤ 5 / (σ - 1) + 13 / 2 * L + 15 / 4 := by
    intro σ hσ1 hσ2
    have h841 := five_eight_four_one (σ := σ) (t := t) hσ1
    have hr := neg_re_logDeriv_riemannZeta_real_le hσ1 hσ2
    have ht1 := (neg_re_logDeriv_riemannZeta_le (y := t) hσ1 hσ2 h2).2 β hβ0 hζ'
    have ht2 := (neg_re_logDeriv_riemannZeta_le (y := 2 * t) hσ1 hσ2
      (by rw [abs_mul, abs_two]; linarith)).1
    have ht3 := (neg_re_logDeriv_riemannZeta_le (y := 3 * t) hσ1 hσ2
      (by rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]; linarith)).1
    rw [hl2t] at ht2
    rw [hl3t] at ht3
    have e2 : ((2 * t : ℝ) : ℂ) = 2 * (t : ℂ) := by push_cast; ring
    have e3 : ((3 * t : ℝ) : ℂ) = 3 * (t : ℂ) := by push_cast; ring
    rw [e2] at ht2
    rw [e3] at ht3
    simp only [Complex.neg_re] at h841
    have hσβ : 0 < σ - β := by linarith
    have hσ1' : 0 < σ - 1 := by linarith
    have e5 : 5 * (1 / (σ - 1)) = 5 / (σ - 1) := by ring
    have e8 : 8 * (1 / (σ - β)) = 8 / (σ - β) := by ring
    nlinarith
  have hfin := final_arith hL hβ1 H
  linarith

/--
The statement that `classicalZeroFreeRegionConstant ≤ 34.82` (`upperBound_dlVP1899`).

Mossinghoff and Trudgian (2015, §1) write (reference number omitted) that "de la Vallée Poussin
established in 1899 that ζ(s) ≠ 0 in a region of the form σ > 1 − 1/(R₀ log|t|), where R₀ is a
particular constant and |t| is sufficiently large", and list his value as R₀ = 30.4679 (Table 1).
Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) show "that the zeta-function has
no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: C. J. de la Vallée Poussin, Sur la fonction ζ(s) de Riemann et le nombre des nombres
premiers inférieurs à une limite donnée, Mém. Couronnés Acad. Roy. Belgique 59 (1899), 1–74; M. J.
Mossinghoff and T. S. Trudgian, Nonnegative trigonometric polynomials and a zero-free region for the
Riemann zeta-function, J. Number Theory 157 (2015), 329–349,
https://doi.org/10.1016/j.jnt.2015.05.010, §1 and Table 1 (quoted from arXiv:1410.3926); M. J.
Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann zeta-function,
Res. Number Theory 10 (2024), no. 1, paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem upperBound_dlVP1899_holds : upperBound_dlVP1899 :=
  csInf_le ⟨0, fun _ hR => hR.1.le⟩ isAdmissibleConstant_3482

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
