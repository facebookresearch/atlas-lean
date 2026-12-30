/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ExplicitFormula
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.LeftIntegral
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.Rectangle
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.Horizontal
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.LeftLine
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The contour shift of the smoothed explicit formula

For `x > 1`, `δ > 0` and `k ≥ 1`, write `Φ = smoothKernel x δ k`. The integral of `-ζ'/ζ · Φ` over
the line `Re s = 2`, divided by `2π`, equals `Φ(1)` minus the sum of `m(ρ) Φ(ρ)` over the zeros
`ρ` of `ζ` with positive real part, counted with their orders `m(ρ)`, plus the same integral over
the line `Re s = -3 / 2` (`integral_smoothIntegrand_eq`). Consequently `smoothedPsi x δ k`
satisfies an explicit formula (`smoothedPsi_explicit_formula`) and differs from
`x (e ^ δ - 1) ^ (k + 1)` by at most `∑_ρ m(ρ) ‖Φ(ρ)‖ + 100 δ ^ k (1 + log (3 + 2 / δ)) / x`
(`abs_smoothedPsi_sub_le`).
-/

@[expose] public section

namespace MetaMathlibExt

open scoped ComplexConjugate

/-- For every complex `s`, the Lean derivative of zeta at `conj s` is the conjugate of
its derivative at `s`. This includes the totalized derivative at `s = 1`. -/
private theorem deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  have he : (conj ∘ riemannZeta ∘ conj) = riemannZeta := by
    funext w
    simp [riemannZeta_conj]
  have h := congrFun (deriv_conj_conj (f := riemannZeta)) (conj s)
  rw [he] at h
  simpa using h

/-- The zeros of `ζ` with positive real part and `|Im| < T`, as a finite set of the subtype. -/
private noncomputable def zerosBelow (T : ℝ) : Finset positiveReZetaZeros := by
  classical
  refine Set.Finite.toFinset (s := {ρ : positiveReZetaZeros | |(ρ : ℂ).im| < T}) ?_
  have hfin := (isCompact_closedBall (0 : ℂ) (T + 1)).inter_riemannZetaZeros_finite
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  have hle : (ρ : ℂ).re ≤ 1 :=
    le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h ρ.2.1
  refine ⟨?_, mem_riemannZetaZeros.mpr ρ.2.1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos ρ.2.2]
  have : |(ρ : ℂ).im| < T := hρ
  linarith

/-- A zeta zero `ρ` with positive real part belongs to `zerosBelow T` exactly when
`|Im ρ| < T`. -/
private theorem mem_zerosBelow {T : ℝ} {ρ : positiveReZetaZeros} :
    ρ ∈ zerosBelow T ↔ |(ρ : ℂ).im| < T := by
  unfold zerosBelow
  simp

/-- There are a constant `C > 0` and a nondecreasing sequence of heights `T m ≥ 2` tending
to infinity such that, for `-3/2 ≤ σ ≤ 2`, zeta does not vanish at `σ ± i T m` and
`‖ζ'/ζ‖` at both points is at most `C (log (T m)) ^ 2`. -/
private theorem exists_good_heights : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ → ℝ, Monotone T ∧
    Filter.Tendsto T Filter.atTop Filter.atTop ∧ (∀ m, 2 ≤ T m) ∧
    ∀ m, ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) 2,
      riemannZeta (σ + T m * Complex.I) ≠ 0 ∧ riemannZeta (σ - T m * Complex.I) ≠ 0 ∧
      ‖deriv riemannZeta (σ + T m * Complex.I) / riemannZeta (σ + T m * Complex.I)‖ ≤
        C * Real.log (T m) ^ 2 ∧
      ‖deriv riemannZeta (σ - T m * Complex.I) / riemannZeta (σ - T m * Complex.I)‖ ≤
        C * Real.log (T m) ^ 2 := by
  obtain ⟨C, hC, hgood⟩ := exists_good_height
  choose T' hT' hT'good using fun m : ℕ =>
    hgood ((m : ℝ) + 2) (by linarith [m.cast_nonneg (α := ℝ)])
  refine ⟨C, hC, T', ?_, ?_, ?_, ?_⟩
  · apply monotone_nat_of_le_succ
    intro m
    have h1 := (hT' m).2
    have h2 := (hT' (m + 1)).1
    push_cast at h2
    linarith
  · exact Filter.tendsto_atTop_mono (fun m => (hT' m).1)
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  · intro m
    have := (hT' m).1
    linarith [m.cast_nonneg (α := ℝ)]
  · intro m σ hσ
    obtain ⟨hne, hb⟩ := hT'good m σ hσ
    have hlog : Real.log ((m : ℝ) + 2) ^ 2 ≤ Real.log (T' m) ^ 2 := by
      have h0 : 0 ≤ Real.log ((m : ℝ) + 2) :=
        Real.log_nonneg (by linarith [m.cast_nonneg (α := ℝ)])
      have h1 : Real.log ((m : ℝ) + 2) ≤ Real.log (T' m) :=
        Real.log_le_log (by positivity) (hT' m).1
      exact pow_le_pow_left₀ h0 h1 2
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hlog hC.le)
    have hconj : (σ : ℂ) - T' m * Complex.I = conj ((σ : ℂ) + T' m * Complex.I) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hz2 : riemannZeta ((σ : ℂ) - T' m * Complex.I) ≠ 0 := by
      rw [hconj, riemannZeta_conj]
      exact (map_ne_zero _).mpr hne
    have hb2 : ‖deriv riemannZeta ((σ : ℂ) - T' m * Complex.I) /
        riemannZeta ((σ : ℂ) - T' m * Complex.I)‖ =
        ‖deriv riemannZeta ((σ : ℂ) + T' m * Complex.I) /
          riemannZeta ((σ : ℂ) + T' m * Complex.I)‖ := by
      rw [hconj, deriv_riemannZeta_conj, riemannZeta_conj, ← map_div₀, Complex.norm_conj]
    exact ⟨hne, hz2, hb', hb2 ▸ hb'⟩

/-- For `x > 1`, `δ > 0`, `k ≥ 1`, `s ≠ 0` and `Re s ≤ 2`, the norm of
`smoothKernel x δ k s` is at most `x ^ 2 D ^ (k + 1) / (1 + ‖s‖ ^ 2)`, where
`D = δ exp (2δ) + exp (2δ) + 1`. -/
private theorem norm_smoothKernel_le_inv_sq_of_re_le_two {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ}
    (hk : 1 ≤ k) {s : ℂ} (hs : s ≠ 0) (h2 : s.re ≤ 2) :
    ‖smoothKernel x δ k s‖ ≤ x ^ 2 *
      (δ * Real.exp (2 * δ) + Real.exp (2 * δ) + 1) ^ (k + 1) / (1 + ‖s‖ ^ 2) := by
  have h := norm_smoothKernel_le (by linarith : 0 < x) hδ k hs
  have hr : 0 < ‖s‖ := norm_pos_iff.mpr hs
  set a : ℝ := δ * Real.exp (2 * δ) with ha
  set b : ℝ := Real.exp (2 * δ) + 1 with hb
  set r : ℝ := ‖s‖ with hrdef
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hA : δ * Real.exp (max 0 (s.re * δ)) ≤ a := by
    rw [ha]
    gcongr
    exact max_le (by positivity) (by nlinarith)
  have hB : (Real.exp (s.re * δ) + 1) / r ≤ b / r := by
    rw [hb]
    gcongr
  have hxs : x ^ s.re ≤ x ^ 2 := by
    calc x ^ s.re ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le h2
      _ = x ^ 2 := Real.rpow_two x
  set m : ℝ := min a (b / r) with hm
  have hm0 : 0 ≤ m := le_min ha0 (by positivity)
  have hmin : min ((δ * Real.exp (max 0 (s.re * δ))) ^ (k + 1))
      (((Real.exp (s.re * δ) + 1) / r) ^ (k + 1)) ≤ m ^ (k + 1) := by
    rcases le_total a (b / r) with hab | hab
    · rw [show m = a from min_eq_left hab]
      exact (min_le_left _ _).trans (pow_le_pow_left₀ (by positivity) hA _)
    · rw [show m = b / r from min_eq_right hab]
      exact (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) hB _)
  have hsq : m ^ 2 ≤ (a + b) ^ 2 / (1 + r ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1' : m ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hm0 (min_le_left _ _) 2
    have h2' : r * m ≤ b := by
      have := mul_le_mul_of_nonneg_left (min_le_right a (b / r)) hr.le
      rwa [mul_div_cancel₀ _ hr.ne'] at this
    have h3' : (r * m) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) h2' 2
    nlinarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hmk : m ^ (j + 1 + 1) ≤ (a + b) ^ (j + 1 + 1) / (1 + r ^ 2) := by
    calc m ^ (j + 1 + 1) = m ^ j * m ^ 2 := by ring
      _ ≤ (a + b) ^ j * ((a + b) ^ 2 / (1 + r ^ 2)) := by
        gcongr
        exact (min_le_left _ _).trans (by linarith)
      _ = (a + b) ^ (j + 1 + 1) / (1 + r ^ 2) := by ring
  calc ‖smoothKernel x δ (j + 1) s‖
      ≤ x ^ s.re * min ((δ * Real.exp (max 0 (s.re * δ))) ^ (j + 1 + 1))
          (((Real.exp (s.re * δ) + 1) / ‖s‖) ^ (j + 1 + 1)) := h
    _ ≤ x ^ 2 * m ^ (j + 1 + 1) :=
        mul_le_mul hxs hmin (by positivity) (by positivity)
    _ ≤ x ^ 2 * ((a + b) ^ (j + 1 + 1) / (1 + r ^ 2)) := by gcongr
    _ = x ^ 2 * (δ * Real.exp (2 * δ) + Real.exp (2 * δ) + 1) ^ (j + 1 + 1) / (1 + ‖s‖ ^ 2) := by
        rw [ha, hb, hrdef]
        ring

/-- Let `x > 1`, `δ > 0`, `k ≥ 1` and `|T| ≥ 1`. Suppose `‖ζ'/ζ‖ ≤ B` at every point
`σ + iT` with `-3/2 ≤ σ ≤ 2`. The norm of the integral of `smoothIntegrand x δ k` along
this segment is at most `(7/2) B x ^ 2 D ^ (k + 1) / (1 + T ^ 2)`, where
`D = δ exp (2δ) + exp (2δ) + 1`. -/
private theorem norm_integral_horizontal_le {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    {T B : ℝ} (hT : 1 ≤ |T|)
    (hB : ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) 2,
      ‖deriv riemannZeta (σ + T * Complex.I) / riemannZeta (σ + T * Complex.I)‖ ≤ B) :
    ‖∫ σ in (-3 / 2 : ℝ)..2, smoothIntegrand x δ k (σ + T * Complex.I)‖ ≤
      7 / 2 * (B * (x ^ 2 * (δ * Real.exp (2 * δ) + Real.exp (2 * δ) + 1) ^ (k + 1) /
        (1 + T ^ 2))) := by
  set D : ℝ := x ^ 2 * (δ * Real.exp (2 * δ) + Real.exp (2 * δ) + 1) ^ (k + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have hpt : ∀ σ ∈ Set.uIoc (-3 / 2 : ℝ) 2,
      ‖smoothIntegrand x δ k (σ + T * Complex.I)‖ ≤ B * (D / (1 + T ^ 2)) := by
    intro σ hσ
    rw [Set.uIoc_of_le (by norm_num)] at hσ
    have hs : (σ : ℂ) + T * Complex.I ≠ 0 := by
      intro h
      have him : T = 0 := by simpa using congrArg Complex.im h
      rw [him, abs_zero] at hT
      linarith
    have hre : ((σ : ℂ) + T * Complex.I).re ≤ 2 := by simp; linarith [hσ.2]
    have hK := norm_smoothKernel_le_inv_sq_of_re_le_two hx hδ hk hs hre
    have hnorm : T ^ 2 ≤ ‖(σ : ℂ) + T * Complex.I‖ ^ 2 := by
      have h1 : |T| ≤ ‖(σ : ℂ) + T * Complex.I‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + T * Complex.I)
      have h2 := pow_le_pow_left₀ (abs_nonneg T) h1 2
      rwa [sq_abs] at h2
    have hB' := hB σ ⟨by linarith [hσ.1], hσ.2⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hB'
    unfold smoothIntegrand
    rw [norm_mul, norm_neg]
    calc ‖deriv riemannZeta (σ + T * Complex.I) / riemannZeta (σ + T * Complex.I)‖ *
          ‖smoothKernel x δ k (σ + T * Complex.I)‖
        ≤ B * (D / (1 + ‖(σ : ℂ) + T * Complex.I‖ ^ 2)) := by
          have hK' : ‖smoothKernel x δ k (σ + T * Complex.I)‖ ≤
              D / (1 + ‖(σ : ℂ) + T * Complex.I‖ ^ 2) := by rw [hD]; exact hK
          exact mul_le_mul hB' hK' (norm_nonneg _) hB0
      _ ≤ B * (D / (1 + T ^ 2)) := by
          gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  calc _ ≤ B * (D / (1 + T ^ 2)) * |2 - (-3 / 2 : ℝ)| := h
    _ = 7 / 2 * (B * (D / (1 + T ^ 2))) := by norm_num; ring

/-- Let `x > 1`, `δ > 0`, `k ≥ 1` and `|T| ≥ 1`. Suppose `‖ζ'/ζ‖ ≤ B` at every point
`σ - iT` with `-3/2 ≤ σ ≤ 2`. The norm of the integral of `smoothIntegrand x δ k` along
this segment is at most `(7/2) B x ^ 2 D ^ (k + 1) / (1 + T ^ 2)`, where
`D = δ exp (2δ) + exp (2δ) + 1`. -/
private theorem norm_integral_horizontal_le' {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k)
    {T B : ℝ} (hT : 1 ≤ |T|)
    (hB : ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) 2,
      ‖deriv riemannZeta (σ - T * Complex.I) / riemannZeta (σ - T * Complex.I)‖ ≤ B) :
    ‖∫ σ in (-3 / 2 : ℝ)..2, smoothIntegrand x δ k (σ - T * Complex.I)‖ ≤
      7 / 2 * (B * (x ^ 2 * (δ * Real.exp (2 * δ) + Real.exp (2 * δ) + 1) ^ (k + 1) /
        (1 + T ^ 2))) := by
  have h := norm_integral_horizontal_le hx hδ hk (T := -T) (B := B) (by rwa [abs_neg]) (by
    intro σ hσ
    have := hB σ hσ
    rwa [show (σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I = σ - T * Complex.I by push_cast; ring])
  rw [neg_sq] at h
  have he : (fun σ : ℝ => smoothIntegrand x δ k (σ + ((-T : ℝ) : ℂ) * Complex.I)) =
      fun σ : ℝ => smoothIntegrand x δ k (σ - T * Complex.I) := by
    funext σ
    rw [show (σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I = σ - T * Complex.I by push_cast; ring]
  rw [he] at h
  exact h

/-- For `x > 1`, `δ > 0` and `k ≥ 1`, the function `t ↦ smoothIntegrand x δ k (2 + it)`
is integrable on the real line. -/
private theorem integrable_smoothIntegrand_two {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ}
    (hk : 1 ≤ k) :
    MeasureTheory.Integrable (fun t : ℝ => smoothIntegrand x δ k (2 + t * Complex.I)) := by
  have hT := integrable_splineTransform_vertical hδ hk 2
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  simp only [h2] at hT
  have hx0 : 0 < x := by linarith
  set M : ℝ := ‖logDeriv riemannZeta 2‖ * x ^ (2 : ℝ) with hM
  have hγ : Continuous (fun t : ℝ => (2 : ℂ) + t * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hne1 : ∀ t : ℝ, (2 : ℂ) + t * Complex.I ≠ 1 := by
    intro t h
    have h' := congrArg Complex.re h
    norm_num at h'
  have hζc : Continuous (fun t : ℝ => riemannZeta (2 + t * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (differentiableAt_riemannZeta (hne1 t)).continuousAt.comp
      (f := fun t : ℝ => (2 : ℂ) + t * Complex.I) hγ.continuousAt
  have hdm : Measurable (fun t : ℝ => deriv riemannZeta (2 + t * Complex.I)) :=
    (measurable_deriv riemannZeta).comp hγ.measurable
  have hTc : Continuous (fun t : ℝ => splineTransform δ k (2 + t * Complex.I)) := by
    unfold splineTransform
    exact (continuous_const.mul (PerronKernel.E1_continuous.comp
      (hγ.mul continuous_const))).pow _
  have hxc : Continuous (fun t : ℝ => (x : ℂ) ^ ((2 : ℂ) + t * Complex.I)) :=
    hγ.const_cpow (Or.inl (by exact_mod_cast hx0.ne'))
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => smoothIntegrand x δ k (2 + t * Complex.I)) := by
    unfold smoothIntegrand smoothKernel
    exact ((hdm.div hζc.measurable).neg.mul
      (hxc.measurable.mul hTc.measurable)).aestronglyMeasurable
  refine (hT.norm.const_mul M).mono' hmeas (MeasureTheory.ae_of_all _ fun t => ?_)
  unfold smoothIntegrand smoothKernel
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : ((2 : ℂ) + t * Complex.I).re = 2 := by simp
  rw [hre]
  have hL := norm_logDeriv_riemannZeta_two_sub_le (-t)
  rw [show (2 : ℂ) - ((-t : ℝ) : ℂ) * Complex.I = 2 + t * Complex.I by push_cast; ring,
    logDeriv_apply] at hL
  rw [hM]
  calc ‖deriv riemannZeta (2 + t * Complex.I) / riemannZeta (2 + t * Complex.I)‖ *
        (x ^ (2 : ℝ) * ‖splineTransform δ k (2 + t * Complex.I)‖)
      ≤ ‖logDeriv riemannZeta 2‖ * (x ^ (2 : ℝ) * ‖splineTransform δ k (2 + t * Complex.I)‖) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = ‖logDeriv riemannZeta 2‖ * x ^ (2 : ℝ) * ‖splineTransform δ k (2 + t * Complex.I)‖ := by
        ring

/-- Let `x > 1`, `δ > 0` and `k ≥ 1`. For a nondecreasing sequence `T` tending to infinity,
the sums of `smoothKernel x δ k` over `zerosBelow (T m)` tend to the sum over all zeta zeros
with positive real part. Both sums count each zero with its multiplicity. -/
private theorem tendsto_zero_sums {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    {T : ℕ → ℝ} (hmono : Monotone T) (htop : Filter.Tendsto T Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m => ∑ ρ ∈ zerosBelow (T m),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * smoothKernel x δ k ρ) Filter.atTop
      (nhds (∑' ρ : positiveReZetaZeros,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * smoothKernel x δ k ρ)) := by
  have hS := summable_zeroTerms (x := x) (by linarith) hδ hk
  have hS' : Summable fun ρ : positiveReZetaZeros =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * smoothKernel x δ k ρ := by
    refine Summable.of_norm (hS.congr fun ρ => ?_)
    rw [norm_mul, Complex.norm_natCast]
  refine hS'.hasSum.comp (Filter.tendsto_atTop_finset_of_monotone ?_ ?_)
  · intro m n hmn ρ hρ
    rw [mem_zerosBelow] at hρ ⊢
    exact lt_of_lt_of_le hρ (hmono hmn)
  · intro ρ
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp htop (|(ρ : ℂ).im| + 1)).exists
    exact ⟨m, mem_zerosBelow.mpr (by linarith)⟩

/-- For `x > 1`, `δ > 0` and `k ≥ 1`, let `Φ = smoothKernel x δ k`. The integral of
`smoothIntegrand x δ k` at `2 + it` minus its integral at `-3/2 + it`, both with respect
to `dt/(2π)`, equals `Φ(1) - ∑_ρ m(ρ) Φ(ρ)`. The sum runs over zeta zeros with positive
real part, and `m(ρ)` denotes the multiplicity of `ρ`. -/
theorem integral_smoothIntegrand_eq {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, smoothIntegrand x δ k (2 + t * Complex.I) =
      smoothKernel x δ k 1 -
        ∑' ρ : positiveReZetaZeros,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * smoothKernel x δ k ρ +
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, smoothIntegrand x δ k (-3 / 2 + t * Complex.I) := by
  obtain ⟨C, hC, T, hmono, htop, hT2, hgood⟩ := exists_good_heights
  set D : ℝ := x ^ 2 * (δ * Real.exp (2 * δ) + Real.exp (2 * δ) + 1) ^ (k + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have hrect : ∀ m, (1 / (2 * Real.pi : ℂ)) *
      ((∫ t in (-T m)..T m, smoothIntegrand x δ k (2 + t * Complex.I)) -
        ∫ t in (-T m)..T m, smoothIntegrand x δ k (-3 / 2 + t * Complex.I)) +
      (1 / (2 * Real.pi * Complex.I)) *
        ((∫ σ in (-3 / 2 : ℝ)..2, smoothIntegrand x δ k (σ - T m * Complex.I)) -
          ∫ σ in (-3 / 2 : ℝ)..2, smoothIntegrand x δ k (σ + T m * Complex.I)) =
      smoothKernel x δ k 1 - ∑ ρ ∈ zerosBelow (T m),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * smoothKernel x δ k ρ := by
    intro m
    have h := rectangle_identity hx hδ hk (hT2 m)
      (fun σ hσ => ⟨(hgood m σ hσ).1, (hgood m σ hσ).2.1⟩)
      ((zerosBelow (T m)).map (Function.Embedding.subtype _)) (by
        intro z
        constructor
        · intro hz
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hz
          exact ⟨ρ.2.1, ρ.2.2, mem_zerosBelow.mp hρ⟩
        · rintro ⟨h1, h2, h3⟩
          exact Finset.mem_map.mpr ⟨⟨z, h1, h2⟩, mem_zerosBelow.mpr h3, rfl⟩)
    rw [Finset.sum_map] at h
    exact h
  have hI2 := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_smoothIntegrand_two hx hδ hk) (Filter.tendsto_neg_atTop_atBot.comp htop) htop
  have hIL := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_smoothIntegrand_left hx hδ hk) (Filter.tendsto_neg_atTop_atBot.comp htop) htop
  have hlog : Filter.Tendsto (fun m => 7 / 2 * (C * D) * (Real.log (T m) ^ 2 / (1 * T m + 0)))
      Filter.atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp htop).const_mul
      (7 / 2 * (C * D))
    rw [mul_zero] at h
    exact h
  have hbound : ∀ m, 7 / 2 * (C * Real.log (T m) ^ 2 * (D / (1 + T m ^ 2))) ≤
      7 / 2 * (C * D) * (Real.log (T m) ^ 2 / (1 * T m + 0)) := by
    intro m
    have hT0 : 0 < T m := by linarith [hT2 m]
    have hle : T m ≤ 1 + T m ^ 2 := by nlinarith
    have hfrac : D / (1 + T m ^ 2) ≤ D / T m := div_le_div_of_nonneg_left hD0 hT0 hle
    have hl2 : 0 ≤ C * Real.log (T m) ^ 2 := by positivity
    calc 7 / 2 * (C * Real.log (T m) ^ 2 * (D / (1 + T m ^ 2)))
        ≤ 7 / 2 * (C * Real.log (T m) ^ 2 * (D / T m)) := by gcongr
      _ = 7 / 2 * (C * D) * (Real.log (T m) ^ 2 / (1 * T m + 0)) := by ring
  have hT1 : ∀ m, 1 ≤ |T m| := fun m => by rw [abs_of_pos (by linarith [hT2 m])]; linarith [hT2 m]
  have hHt : Filter.Tendsto (fun m => ∫ σ in (-3 / 2 : ℝ)..2,
      smoothIntegrand x δ k (σ + T m * Complex.I)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun m => ?_) hlog
    refine (norm_integral_horizontal_le hx hδ hk (hT1 m)
      (fun σ hσ => (hgood m σ hσ).2.2.1)).trans ?_
    exact hbound m
  have hHb : Filter.Tendsto (fun m => ∫ σ in (-3 / 2 : ℝ)..2,
      smoothIntegrand x δ k (σ - T m * Complex.I)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun m => ?_) hlog
    refine (norm_integral_horizontal_le' hx hδ hk (hT1 m)
      (fun σ hσ => (hgood m σ hσ).2.2.2)).trans ?_
    exact hbound m
  have hZ := tendsto_zero_sums hx hδ hk hmono htop
  have hL := ((hI2.sub hIL).const_mul (1 / (2 * Real.pi : ℂ))).add
    ((hHb.sub hHt).const_mul (1 / (2 * Real.pi * Complex.I)))
  have hR := (tendsto_const_nhds (x := smoothKernel x δ k 1)).sub hZ
  have heq := tendsto_nhds_unique hL (hR.congr fun m => (hrect m).symm)
  rw [sub_self, mul_zero, add_zero] at heq
  rw [← heq]
  ring

/-- **Smoothed explicit formula.** For `x > 1`, `δ > 0` and `k ≥ 1`, let `Φ = smoothKernel x δ k`.
Then `smoothedPsi x δ k` equals `Φ(1) - ∑_ρ m(ρ) Φ(ρ)` plus the integral of `-ζ'/ζ(s) Φ(s)`
with `s = -3/2 + it` against `dt/(2π)`. The index `ρ` ranges over all zeta zeros with positive
real part, and `m(ρ)` is the multiplicity. -/
theorem smoothedPsi_explicit_formula {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    (smoothedPsi x δ k : ℂ) = smoothKernel x δ k 1 -
      ∑' ρ : positiveReZetaZeros,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * smoothKernel x δ k ρ +
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, smoothIntegrand x δ k (-3 / 2 + t * Complex.I) := by
  rw [smoothedPsi_eq_integral (x := x) (by linarith) hδ hk, integral_smoothIntegrand_eq hx hδ hk]

/-- **Smoothed explicit formula, error form.** For `x > 1`, `δ > 0` and `k ≥ 1`, the absolute
error in approximating `smoothedPsi x δ k` by `x (exp δ - 1) ^ (k + 1)` is at most
`100 δ ^ k (1 + log (3 + 2 / δ)) / x` plus the sum of the norms of `smoothKernel x δ k`
over zeta zeros with positive real part, counted with multiplicity. -/
theorem abs_smoothedPsi_sub_le {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    |smoothedPsi x δ k - x * (Real.exp δ - 1) ^ (k + 1)| ≤
      ∑' ρ : positiveReZetaZeros,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothKernel x δ k ρ‖ +
        100 * δ ^ k * (1 + Real.log (3 + 2 / δ)) / x := by
  have hS := summable_zeroTerms (x := x) (by linarith) hδ hk
  have hE := smoothedPsi_explicit_formula hx hδ hk
  rw [smoothKernel_one hδ] at hE
  set A := ∑' ρ : positiveReZetaZeros,
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * smoothKernel x δ k ρ
  set B := (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, smoothIntegrand x δ k (-3 / 2 + t * Complex.I)
  have hA : ‖A‖ ≤ ∑' ρ : positiveReZetaZeros,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothKernel x δ k ρ‖ := by
    have hn : (fun ρ : positiveReZetaZeros =>
        ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * smoothKernel x δ k ρ‖) =
        fun ρ : positiveReZetaZeros =>
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothKernel x δ k ρ‖ := by
      funext ρ
      rw [norm_mul, Complex.norm_natCast]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (by rw [hn]))
    rw [hn]
    exact hS
  have hB : ‖B‖ ≤ 100 * δ ^ k * (1 + Real.log (3 + 2 / δ)) / x := norm_leftIntegral_le hx hδ hk
  have hre : smoothedPsi x δ k - x * (Real.exp δ - 1) ^ (k + 1) = (-A + B).re := by
    have h := congrArg Complex.re hE
    rw [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h
    rw [Complex.add_re, Complex.neg_re, h]
    ring
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_neg]
  linarith

end MetaMathlibExt
