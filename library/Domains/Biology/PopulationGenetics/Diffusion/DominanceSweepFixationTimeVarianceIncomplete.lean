/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variance of the length of an incompletely dominant sweep

`fixationTime_variance_incomplete` proves the variance asymptotics of Theorem 3, item 1, of
Ewing, Hermisson, Pfaffelhuber and Rudolf (2011): there are constants `c', c'' > 0`, not
depending on `h`, such that for `0 < h < 1` the fixation time `T*` of the sweep conditioned to
fix satisfies `V_0[T*] ~ (c' / h² + c'' / (1 - h)²) / α²` as `α → ∞`.

The proof has two parts.

* From the martingale problem alone, smooth potentials of polynomial weights and Dynkin's
  formula give `E[(T* - s)⁺] = E[U(X_s)]` with `U(x) = E_x[T*]` and the occupation formula
  `E[∫₀^{T*} U(X_r) dr] = ∫₀¹ G*(0, ξ) U(ξ) dξ`. Tonelli then yields `E[T*²]` and
  `V_0[T*] = 8 ∫₀¹ A(ξ) ∫₀^ξ B(η) dη dξ` with
  `A(ξ) = (S(1) - S(ξ))² / (S(1)² ξ (1 - ξ) S'(ξ))` and `B(η) = S(η)² / (η (1 - η) S'(η))`.
* Rescaling this integral near `0` by `2 h α` and near `1` by `2 (1 - h) α`, dominated
  convergence gives `α² V_0[T*] → 2 J₀ / h² + 2 J₁ / (1 - h)²` for two positive integrals
  `J₀`, `J₁` that do not depend on `h`, so that `c' = 2 J₀` and `c'' = 2 J₁`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431,
doi:10.1007/s00285-010-0382-4; arXiv:1005.5536, Theorem 3, item 1 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb)

section Helpers

open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator)


/-- Integration along the segment from zero to `x`, with unit interval parameter. -/
private noncomputable def segmentAverage (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t in (0 : ℝ)..1, f (x * t)

private lemma contDiff_integral_unitInterval {n : ℕ∞} {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ n (Function.uncurry F)) :
    ContDiff ℝ n (fun x => ∫ t in (0 : ℝ)..1, F x t) := by
  have he : (fun x => ∫ t in (0 : ℝ)..1, F x t) =
      (fun x => ∫ t in Ioc (0 : ℝ) 1, F x t) :=
    funext fun _ => intervalIntegral.integral_of_le zero_le_one
  rw [he]
  exact hF.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne

private lemma contDiff_segmentAverage {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (segmentAverage f) := by
  apply contDiff_integral_unitInterval
  exact hf.comp (contDiff_fst.mul contDiff_snd)

private lemma mul_segmentAverage (f : ℝ → ℝ) (x : ℝ) :
    x * segmentAverage f x = ∫ t in (0 : ℝ)..x, f t := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [segmentAverage, intervalIntegral.integral_comp_mul_left f hx]
    simp [smul_eq_mul, mul_inv_cancel_left₀ hx]

private lemma hasDerivAt_scale (α h x : ℝ) :
    HasDerivAt (sweepScale α h) (sweepScaleDensity α h x) x :=
  ((continuous_sweepScaleDensity α h).integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma hasDerivAt_density (α h x : ℝ) :
    HasDerivAt (sweepScaleDensity α h)
      (-2 * α * (h + x * (1 - 2 * h)) * sweepScaleDensity α h x) x := by
  have hd : HasDerivAt (fun y : ℝ => 2 * h * α * y + α * (1 - 2 * h) * y ^ 2)
      (2 * h * α + 2 * α * (1 - 2 * h) * x) x := by
    convert ((hasDerivAt_id' x).const_mul (2 * h * α)).add
      ((hasDerivAt_pow 2 x).const_mul (α * (1 - 2 * h))) using 1
    push_cast
    ring
  refine hd.neg.exp.congr_deriv ?_
  change sweepScaleDensity α h x * -(2 * h * α + 2 * α * (1 - 2 * h) * x) = _
  ring

private noncomputable def scaleAverage (α h : ℝ) : ℝ → ℝ :=
  segmentAverage (sweepScaleDensity α h)

private lemma scaleAverage_pos (α h x : ℝ) : 0 < scaleAverage α h x := by
  have hc : Continuous (fun t => sweepScaleDensity α h (x * t)) :=
    (continuous_sweepScaleDensity α h).comp (by fun_prop)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable _ _) (fun _ _ => exp_pos _) zero_lt_one


/-! ### Smooth potentials with a weight -/

private noncomputable def weightIntegrand (α h : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  scaleAverage α h x ^ 2 * p x / sweepScaleDensity α h x

private noncomputable def weightAverage (α h : ℝ) (p : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t in (0 : ℝ)..1, t * weightIntegrand α h p (x * t)

private noncomputable def weightSlope (α h : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * sweepScaleDensity α h x / scaleAverage α h x ^ 2 * weightAverage α h p x

private noncomputable def potential (α h : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in x..1, weightSlope α h p z

private lemma contDiff_density (α h : ℝ) {n : ℕ∞} : ContDiff ℝ n (sweepScaleDensity α h) := by
  unfold sweepScaleDensity
  fun_prop

private lemma contDiff_scaleAverage (α h : ℝ) {n : ℕ∞} : ContDiff ℝ n (scaleAverage α h) :=
  contDiff_segmentAverage (contDiff_density α h)

private lemma contDiff_weightIntegrand (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (weightIntegrand α h p) := by
  unfold weightIntegrand
  exact (((contDiff_scaleAverage α h).pow 2).mul hp).div (contDiff_density α h)
    (fun _ => (exp_pos _).ne')

private lemma contDiff_weightAverage (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (weightAverage α h p) := by
  apply contDiff_integral_unitInterval
  exact contDiff_snd.mul ((contDiff_weightIntegrand α h hp).comp (contDiff_fst.mul contDiff_snd))

private lemma contDiff_weightSlope (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (weightSlope α h p) :=
  ((contDiff_const.mul (contDiff_density α h)).div ((contDiff_scaleAverage α h).pow 2)
    (fun x => pow_ne_zero _ (scaleAverage_pos α h x).ne')).mul
    (contDiff_weightAverage α h hp)

private lemma hasDerivAt_potential (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (x : ℝ) :
    HasDerivAt (potential α h p) (-weightSlope α h p x) x := by
  have hc := (contDiff_weightSlope α h hp).continuous
  exact (intervalIntegral.integral_hasStrictDerivAt_left (hc.intervalIntegrable x 1)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

private lemma contDiff_potential (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 2 (potential α h p) := by
  refine contDiff_succ_iff_deriv (n := 1) |>.mpr
    ⟨fun x => (hasDerivAt_potential α h hp x).differentiableAt, by simp, ?_⟩
  rw [show deriv (potential α h p) = -weightSlope α h p from
    funext (fun x => (hasDerivAt_potential α h hp x).deriv)]
  exact (contDiff_weightSlope α h hp).neg

private lemma sweepScale_eq_mul (α h x : ℝ) :
    sweepScale α h x = x * scaleAverage α h x :=
  (mul_segmentAverage _ _).symm

private lemma weightAverage_mul_sq (α h : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    x ^ 2 * weightAverage α h p x =
      ∫ y in (0 : ℝ)..x, y * weightIntegrand α h p y := by
  rw [← mul_segmentAverage (fun y => y * weightIntegrand α h p y) x]
  simp only [weightAverage, segmentAverage, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

private lemma weightSlope_eq (α h : ℝ) (p : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    weightSlope α h p x =
      2 * sweepScaleDensity α h x / sweepScale α h x ^ 2 *
        (∫ y in (0 : ℝ)..x, y * weightIntegrand α h p y) := by
  rw [weightSlope, sweepScale_eq_mul, ← weightAverage_mul_sq]
  field_simp [(scaleAverage_pos α h x).ne']

private lemma density_zero (α h : ℝ) : sweepScaleDensity α h 0 = 1 := by
  simp [sweepScaleDensity]

private lemma scaleAverage_zero (α h : ℝ) : scaleAverage α h 0 = 1 := by
  simp [scaleAverage, segmentAverage, density_zero]

private lemma weightSlope_zero (α h : ℝ) (p : ℝ → ℝ) :
    weightSlope α h p 0 = p 0 := by
  have hI : (∫ t in (0 : ℝ)..1, t * weightIntegrand α h p (0 * t)) = p 0 / 2 := by
    simp only [zero_mul, weightIntegrand, density_zero, scaleAverage_zero, one_pow, one_mul,
      div_one]
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  simp only [weightSlope, weightAverage, hI, density_zero, scaleAverage_zero]
  ring

private lemma generator_potential (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    diffusionGenerator (conditionedSweepDrift α h) (fun x => x * (1 - x))
      (potential α h p) x = -((1 - x) * p x) := by
  have hder : deriv (potential α h p) = fun x => -weightSlope α h p x :=
    funext fun x => (hasDerivAt_potential α h hp x).deriv
  rw [diffusionGenerator, hder]
  rcases hx.1.eq_or_lt with rfl | hx₀
  · simp [conditionedSweepDrift, weightSlope_zero]
  have hS := sweepScale_pos α h hx₀
  have hd : sweepScaleDensity α h x ≠ 0 := (exp_pos _).ne'
  have hAc : Continuous (fun y => y * weightIntegrand α h p y) :=
    continuous_id.mul (contDiff_weightIntegrand α h hp).continuous
  have hA := (hAc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hR := (((hasDerivAt_density α h x).const_mul 2).div
    ((hasDerivAt_scale α h x).pow 2) (pow_ne_zero _ hS.ne')).mul hA
  have hEq : weightSlope α h p =ᶠ[𝓝 x] fun z =>
      2 * sweepScaleDensity α h z / sweepScale α h z ^ 2 *
        (∫ y in (0 : ℝ)..z, y * weightIntegrand α h p y) := by
    filter_upwards [eventually_gt_nhds hx₀] with z hz
    exact weightSlope_eq α h p hz.ne'
  change x * (1 - x) / 2 * deriv (-weightSlope α h p) x +
    conditionedSweepDrift α h x * (-weightSlope α h p x) = _
  have hR' : HasDerivAt (fun z => 2 * sweepScaleDensity α h z / sweepScale α h z ^ 2 *
      (∫ y in (0 : ℝ)..z, y * weightIntegrand α h p y)) _ x := hR
  rw [deriv.neg, hEq.deriv_eq, hR'.deriv, weightSlope_eq α h p hx₀.ne',
    conditionedSweepDrift, ite_eq_right hx₀.ne', sweepDrift]
  dsimp only [weightIntegrand, id_eq, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  rw [show scaleAverage α h x = sweepScale α h x / x from
    (eq_div_iff hx₀.ne').2 (by rw [sweepScale_eq_mul, mul_comm])]
  field_simp [hx₀.ne', hd, hS.ne']
  ring

/-- The average scale density on the segment from `x` to one. -/
private noncomputable def tailAverage (α h : ℝ) : ℝ → ℝ :=
  fun x => ∫ t in (0 : ℝ)..1, sweepScaleDensity α h (x + (1 - x) * t)

private lemma continuous_tailAverage (α h : ℝ) : Continuous (tailAverage α h) := by
  have hc : ContDiff ℝ 1 (tailAverage α h) := by
    apply contDiff_integral_unitInterval
    change ContDiff ℝ 1 (fun p : ℝ × ℝ => sweepScaleDensity α h (p.1 + (1 - p.1) * p.2))
    exact (contDiff_density α h).comp (by fun_prop)
  exact hc.continuous

private lemma sweepScale_sub_eq_mul (α h x : ℝ) :
    sweepScale α h 1 - sweepScale α h x = (1 - x) * tailAverage α h x := by
  rw [show sweepScale α h 1 - sweepScale α h x =
    ∫ y in x..1, sweepScaleDensity α h y from ?_]
  · change _ = (1 - x) * segmentAverage (fun y => sweepScaleDensity α h (x + y)) (1 - x)
    rw [mul_segmentAverage]
    simpa only [add_comm x, zero_add, sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (sweepScaleDensity α h)
        (a := 0) (b := 1 - x) x).symm
  · simp only [sweepScale]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_sweepScaleDensity α h).intervalIntegrable 0 x)
      ((continuous_sweepScaleDensity α h).intervalIntegrable x 1), add_sub_cancel_left]

private noncomputable def greenDensity (α h x : ℝ) : ℝ :=
  2 * scaleAverage α h x * tailAverage α h x / (sweepScale α h 1 * sweepScaleDensity α h x)

private lemma continuous_greenDensity (α h : ℝ) : Continuous (greenDensity α h) :=
  ((continuous_const.mul (contDiff_scaleAverage α h (n := 1)).continuous).mul
    (continuous_tailAverage α h)).div (continuous_const.mul (continuous_sweepScaleDensity α h))
    (fun _ => mul_ne_zero (sweepScale_pos α h one_pos).ne' (exp_pos _).ne')

private lemma greenDensity_eq (α h : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    greenDensity α h x = sweepGreen α h 0 x := by
  rw [sweepGreen, ite_eq_left hx.1.le, sweepScale_sub_eq_mul, sweepScale_eq_mul α h x, greenDensity]
  have hS := (sweepScale_pos α h one_pos).ne'
  have hd : sweepScaleDensity α h x ≠ 0 := (exp_pos _).ne'
  field_simp [hx.1.ne', (sub_pos.2 hx.2).ne', hS, hd]

private lemma integral_greenDensity (α h : ℝ) :
    (∫ x in (0 : ℝ)..1, greenDensity α h x) = sweepMeanTime α h :=
  intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun _ hx => greenDensity_eq α h hx)

private lemma greenDensity_nonneg (α h x : ℝ) : 0 ≤ greenDensity α h x := by
  have hS := sweepScale_pos α h one_pos
  have ht : 0 ≤ tailAverage α h x :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => (exp_pos _).le
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (scaleAverage_pos α h x).le) ht)
    (mul_nonneg hS.le (exp_pos _).le)

/-- The potential of a weight `p` at `y` as a Green integral plus a boundary term. -/
private lemma potential_eq (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    potential α h p y = (∫ x in y..1, greenDensity α h x * ((1 - x) * p x)) +
      2 * (y / scaleAverage α h y - y ^ 2 / sweepScale α h 1) * weightAverage α h p y := by
  let C := fun x => (2 * (x ^ 2 / sweepScale α h 1 - x / scaleAverage α h x)) *
    weightAverage α h p x
  have hC : Continuous C := by
    exact (continuous_const.mul ((continuous_id.pow 2 |>.div_const _).sub
      (continuous_id.div (contDiff_scaleAverage α h (n := 1)).continuous
        (fun x => (scaleAverage_pos α h x).ne')))).mul
      (contDiff_weightAverage α h hp).continuous
  have h1 : C 1 = 0 := by
    have h := sweepScale_eq_mul α h 1
    simp only [one_mul] at h
    simp [C, h]
  have hc : ∀ x ∈ Ioo y 1, HasDerivAt C
      (weightSlope α h p x - greenDensity α h x * ((1 - x) * p x)) x := by
    intro x hxy
    have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.trans_lt hxy.1, hxy.2⟩
    have hCeq : C =ᶠ[𝓝 x] fun z => 2 * (1 / sweepScale α h 1 - 1 / sweepScale α h z) *
        (∫ y in (0 : ℝ)..z, y * weightIntegrand α h p y) := by
      filter_upwards [eventually_gt_nhds hx.1] with z hz
      rw [← weightAverage_mul_sq, sweepScale_eq_mul α h z]
      unfold C
      field_simp [hz.ne', (scaleAverage_pos α h z).ne', (sweepScale_pos α h one_pos).ne']
    have hAc : Continuous (fun y => y * weightIntegrand α h p y) :=
      continuous_id.mul (contDiff_weightIntegrand α h hp).continuous
    have hA := (hAc.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hS := (sweepScale_pos α h hx.1).ne'
    have hD := (((hasDerivAt_scale α h x).inv hS).const_sub
      (1 / sweepScale α h 1)).const_mul 2
    refine ((hD.mul hA).congr_of_eventuallyEq ?_).congr_deriv ?_
    · change C =ᶠ[𝓝 x] fun z => 2 * (1 / sweepScale α h 1 - (sweepScale α h z)⁻¹) *
        (∫ y in (0 : ℝ)..z, y * weightIntegrand α h p y)
      simpa only [one_div] using hCeq
    rw [weightSlope_eq α h p hx.1.ne', greenDensity_eq α h hx, sweepGreen,
      ite_eq_left hx.1.le]
    dsimp only [weightIntegrand, id_eq, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    rw [show scaleAverage α h x = sweepScale α h x / x from
      (eq_div_iff hx.1.ne').2 (by rw [sweepScale_eq_mul, mul_comm])]
    have hd : sweepScaleDensity α h x ≠ 0 := (exp_pos _).ne'
    simp only [Pi.inv_apply]
    field_simp [hS, hx.1.ne', (sub_pos.2 hx.2).ne', hd, (sweepScale_pos α h one_pos).ne']
    ring
  have hfi : IntervalIntegrable (weightSlope α h p) volume y 1 :=
    (contDiff_weightSlope α h hp).continuous.intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun x => greenDensity α h x * ((1 - x) * p x))
      volume y 1 :=
    ((continuous_greenDensity α h).mul
      ((continuous_const.sub continuous_id).mul hp.continuous)).intervalIntegrable _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
    hC.continuousOn hc (hfi.sub hgi)
  rw [h1, intervalIntegral.integral_sub hfi hgi] at key
  change (∫ z in y..1, weightSlope α h p z) = _
  simp only [C] at key
  linear_combination key

private lemma potential_zero (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) :
    potential α h p 0 = ∫ x in (0 : ℝ)..1, greenDensity α h x * ((1 - x) * p x) := by
  rw [potential_eq α h hp ⟨le_rfl, zero_le_one⟩]
  simp

private lemma potential_one (α h : ℝ) (p : ℝ → ℝ) : potential α h p 1 = 0 :=
  intervalIntegral.integral_same

private lemma weightAverage_mono (α h : ℝ) {p q : ℝ → ℝ} (hp : Continuous p)
    (hq : Continuous q) (hpq : ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ q x) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : weightAverage α h p x ≤ weightAverage α h q x := by
  have hc : ∀ r : ℝ → ℝ, Continuous r →
      Continuous (fun t => t * weightIntegrand α h r (x * t)) := by
    intro r hr
    unfold weightIntegrand
    exact continuous_id.mul ((((contDiff_scaleAverage α h (n := 1)).continuous.comp
      (by fun_prop)).pow 2 |>.mul (hr.comp (by fun_prop))).div
      ((continuous_sweepScaleDensity α h).comp (by fun_prop)) fun _ => (exp_pos _).ne')
  apply intervalIntegral.integral_mono_on zero_le_one ((hc p hp).intervalIntegrable _ _)
    ((hc q hq).intervalIntegrable _ _)
  intro t ht
  have hxt : x * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hx.1 ht.1, (mul_le_of_le_one_right hx.1 ht.2).trans hx.2⟩
  unfold weightIntegrand
  refine mul_le_mul_of_nonneg_left ?_ ht.1
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpq _ hxt) (sq_nonneg _)) (exp_pos _).le

private lemma weightSlope_mono (α h : ℝ) {p q : ℝ → ℝ} (hp : Continuous p)
    (hq : Continuous q) (hpq : ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ q x) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : weightSlope α h p x ≤ weightSlope α h q x :=
  mul_le_mul_of_nonneg_left (weightAverage_mono α h hp hq hpq hx)
    (div_nonneg (mul_nonneg zero_le_two (exp_pos _).le) (sq_nonneg _))

private lemma weightSlope_nonneg (α h : ℝ) {p : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ weightSlope α h p x := by
  have key := weightSlope_mono α h continuous_const hp hp0 hx
  have h0 : weightSlope α h (fun _ => (0 : ℝ)) x = 0 := by
    simp [weightSlope, weightAverage, weightIntegrand]
  linarith

private lemma potential_mono (α h : ℝ) {p q : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hq : ContDiff ℝ 1 q) (hpq : ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ q x) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : potential α h p x ≤ potential α h q x :=
  intervalIntegral.integral_mono_on hx.2
    ((contDiff_weightSlope α h hp).continuous.intervalIntegrable _ _)
    ((contDiff_weightSlope α h hq).continuous.intervalIntegrable _ _)
    fun _ hz => weightSlope_mono α h hp.continuous hq.continuous hpq
      ⟨hx.1.trans hz.1, hz.2⟩

private lemma potential_nonneg (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ potential α h p x :=
  intervalIntegral.integral_nonneg hx.2 fun _ hz =>
    weightSlope_nonneg α h hp.continuous hp0 ⟨hx.1.trans hz.1, hz.2⟩

private lemma potential_le_zero (α h : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    potential α h p x ≤ potential α h p 0 := by
  have hi := (contDiff_weightSlope α h hp).continuous
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) 0 x) (hi.intervalIntegrable x 1)
  have hn : 0 ≤ ∫ z in (0 : ℝ)..x, weightSlope α h p z :=
    intervalIntegral.integral_nonneg hx.1 fun z hz =>
      weightSlope_nonneg α h hp.continuous hp0 ⟨hz.1, hz.2.trans hx.2⟩
  change (∫ z in x..1, weightSlope α h p z) ≤ ∫ z in (0 : ℝ)..1, weightSlope α h p z
  linarith

/-! ### Occupation weights and the mean-time potential -/

private noncomputable def occPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), x ^ k

private lemma occPoly_mul (n : ℕ) (x : ℝ) : (1 - x) * occPoly n x = 1 - x ^ (n + 1) := by
  rw [occPoly, mul_comm, geom_sum_mul_neg]

private lemma contDiff_occPoly (n : ℕ) : ContDiff ℝ 1 (occPoly n) := by
  unfold occPoly
  fun_prop

private lemma occPoly_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ occPoly n x :=
  Finset.sum_nonneg fun k _ => pow_nonneg hx k

private lemma occPoly_le_succ (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    occPoly n x ≤ occPoly (n + 1) x := by
  rw [occPoly, occPoly, Finset.sum_range_succ _ (n + 1)]
  exact le_add_of_nonneg_right (pow_nonneg hx _)

private lemma occRate_mem (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - x ^ (n + 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (pow_le_one₀ hx.1 hx.2), sub_le_self _ (pow_nonneg hx.1 _)⟩

private lemma tendsto_occRate {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => 1 - x ^ (n + 1)) atTop (𝓝 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2
  simpa [pow_succ] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.mul_const x)

private lemma occPoly_le_inv (n : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hy : y < 1) :
    occPoly n z ≤ (1 - y)⁻¹ := by
  have h1 : occPoly n z * (1 - y) ≤ 1 := by
    calc occPoly n z * (1 - y) ≤ occPoly n z * (1 - z) :=
          mul_le_mul_of_nonneg_left (by linarith) (occPoly_nonneg n hz)
      _ = 1 - z ^ (n + 1) := by rw [mul_comm, occPoly_mul]
      _ ≤ 1 := sub_le_self _ (pow_nonneg hz _)
  rw [← one_div]
  exact (le_div_iff₀ (sub_pos.2 hy)).2 h1

private lemma tendsto_occPoly {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n => occPoly n z) atTop (𝓝 (1 - z)⁻¹) := by
  have hz1 : (1 - z) ≠ 0 := (sub_pos.2 hz.2).ne'
  have heq : ∀ n, occPoly n z = (1 - z ^ (n + 1)) / (1 - z) := fun n => by
    rw [eq_div_iff hz1, mul_comm, occPoly_mul]
  simp_rw [heq]
  simpa [one_div] using (tendsto_occRate hz).div_const (1 - z)

private noncomputable def occPot (α h : ℝ) (n : ℕ) : ℝ → ℝ :=
  potential α h (occPoly n)

private lemma contDiff_occPot (α h : ℝ) (n : ℕ) : ContDiff ℝ 2 (occPot α h n) :=
  contDiff_potential α h (contDiff_occPoly n)

private lemma occPot_zero_le (α h : ℝ) (n : ℕ) : occPot α h n 0 ≤ sweepMeanTime α h := by
  rw [occPot, potential_zero α h (contDiff_occPoly n), ← integral_greenDensity]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact ((continuous_greenDensity α h).mul ((continuous_const.sub continuous_id).mul
      (contDiff_occPoly n).continuous)).intervalIntegrable _ _
  · exact (continuous_greenDensity α h).intervalIntegrable _ _
  intro x hx
  rw [occPoly_mul]
  exact mul_le_of_le_one_right (greenDensity_nonneg α h x) (occRate_mem n hx).2

private lemma occPot_mem (α h : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    occPot α h n x ∈ Icc 0 (sweepMeanTime α h) :=
  ⟨potential_nonneg α h (contDiff_occPoly n) (fun _ hy => occPoly_nonneg n hy.1) hx,
    (potential_le_zero α h (contDiff_occPoly n) (fun _ hy => occPoly_nonneg n hy.1) hx).trans
      (occPot_zero_le α h n)⟩

private lemma occPot_mono (α h : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Monotone fun n => occPot α h n x :=
  monotone_nat_of_le_succ fun n => potential_mono α h (contDiff_occPoly n)
    (contDiff_occPoly (n + 1)) (fun _ hy => occPoly_le_succ n hy.1) hx

/-- The mean remaining time `E_y[T*]` as a function of the starting frequency `y`. -/
private noncomputable def meanPotential (α h y : ℝ) : ℝ :=
  (∫ x in y..1, greenDensity α h x) +
    2 * (y / scaleAverage α h y - y ^ 2 / sweepScale α h 1) *
      weightAverage α h (fun x => (1 - x)⁻¹) y

private lemma meanPotential_one (α h : ℝ) : meanPotential α h 1 = 0 := by
  have hS := sweepScale_eq_mul α h 1
  rw [one_mul] at hS
  rw [meanPotential, intervalIntegral.integral_same, hS]
  simp

private lemma tendsto_weightAverage_occPoly (α h : ℝ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n => weightAverage α h (occPoly n) y) atTop
      (𝓝 (weightAverage α h (fun x => (1 - x)⁻¹) y)) := by
  let K : ℝ → ℝ := fun t => t * scaleAverage α h (y * t) ^ 2 / sweepScaleDensity α h (y * t)
  have hK : Continuous K := by
    refine (continuous_id.mul (((contDiff_scaleAverage α h (n := 1)).continuous.comp
      (by fun_prop)).pow 2)).div ((continuous_sweepScaleDensity α h).comp (by fun_prop))
      fun _ => (exp_pos _).ne'
  have hFe : ∀ n t, t * weightIntegrand α h (occPoly n) (y * t) = K t * occPoly n (y * t) :=
    fun n t => by simp only [K, weightIntegrand]; ring
  have hfe : ∀ t, t * weightIntegrand α h (fun x => (1 - x)⁻¹) (y * t) =
      K t * (1 - y * t)⁻¹ := fun t => by simp only [K, weightIntegrand]; ring
  simp only [weightAverage, hFe, hfe]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => |K t| * (1 - y)⁻¹)
  · exact Eventually.of_forall fun n => (hK.mul ((contDiff_occPoly n).continuous.comp
      (by fun_prop))).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hyt0 : 0 ≤ y * t := mul_nonneg hy.1 ht.1.le
    have hyt : y * t ≤ y := mul_le_of_le_one_right hy.1 ht.2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (occPoly_nonneg n hyt0)]
    exact mul_le_mul_of_nonneg_left (occPoly_le_inv n hyt0 hyt hy.2) (abs_nonneg _)
  · exact (hK.abs.mul continuous_const).intervalIntegrable _ _
  · refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hyt0 : 0 ≤ y * t := mul_nonneg hy.1 ht.1.le
    have hyt : y * t < 1 := (mul_le_of_le_one_right hy.1 ht.2).trans_lt hy.2
    exact (tendsto_occPoly ⟨hyt0, hyt⟩).const_mul _

private lemma ae_ne_one : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
  rw [ae_iff]
  simp

private lemma tendsto_occPot (α h : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => occPot α h n y) atTop (𝓝 (meanPotential α h y)) := by
  rcases hy.2.eq_or_lt with rfl | hy1
  · simp only [occPot, potential_one, meanPotential_one]
    exact tendsto_const_nhds
  have heq : ∀ n, occPot α h n y =
      (∫ x in y..1, greenDensity α h x * (1 - x ^ (n + 1))) +
        2 * (y / scaleAverage α h y - y ^ 2 / sweepScale α h 1) *
          weightAverage α h (occPoly n) y := by
    intro n
    rw [occPot, potential_eq α h (contDiff_occPoly n) hy]
    simp_rw [occPoly_mul]
  simp_rw [heq]
  refine Tendsto.add ?_ (Tendsto.const_mul _ (tendsto_weightAverage_occPoly α h ⟨hy.1, hy1⟩))
  rw [show (∫ x in y..1, greenDensity α h x) = ∫ x in y..1, greenDensity α h x * 1 by simp]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => greenDensity α h x)
  · exact Eventually.of_forall fun n => ((continuous_greenDensity α h).mul
      (continuous_const.sub (continuous_pow _))).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hy.2] at hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hy.1.trans hx.1.le, hx.2⟩
    rw [norm_mul, Real.norm_of_nonneg (greenDensity_nonneg α h x),
      Real.norm_of_nonneg (occRate_mem n hxI).1]
    exact mul_le_of_le_one_right (greenDensity_nonneg α h x) (occRate_mem n hxI).2
  · exact (continuous_greenDensity α h).intervalIntegrable _ _
  · filter_upwards [ae_ne_one] with x hx1 hx
    rw [uIoc_of_le hy.2] at hx
    exact (tendsto_occRate ⟨hy.1.trans hx.1.le, lt_of_le_of_ne hx.2 hx1⟩).const_mul _

private lemma meanPotential_mem (α h : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    meanPotential α h y ∈ Icc 0 (sweepMeanTime α h) :=
  ⟨ge_of_tendsto' (tendsto_occPot α h hy) fun n => (occPot_mem α h n hy).1,
    le_of_tendsto' (tendsto_occPot α h hy) fun n => (occPot_mem α h n hy).2⟩

private lemma occPot_le_meanPotential (α h : ℝ) (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    occPot α h n y ≤ meanPotential α h y :=
  (occPot_mono α h hy).ge_of_tendsto (tendsto_occPot α h hy) n

private lemma aestronglyMeasurable_meanPotential (α h : ℝ) :
    AEStronglyMeasurable (meanPotential α h) (volume.restrict (Icc 0 1)) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (contDiff_occPot α h n).continuous.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun _ hy => tendsto_occPot α h hy))

/-- The weight of the second-moment potential. -/
private noncomputable def secondWeight (α h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  occPoly n x * occPot α h n x

private lemma contDiff_secondWeight (α h : ℝ) (n : ℕ) : ContDiff ℝ 1 (secondWeight α h n) :=
  (contDiff_occPoly n).mul ((contDiff_occPot α h n).of_le (by norm_num))

private lemma secondWeight_nonneg (α h : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ secondWeight α h n x :=
  mul_nonneg (occPoly_nonneg n hx.1) (occPot_mem α h n hx).1

private lemma secondRate_eq (α h : ℝ) (n : ℕ) (x : ℝ) :
    (1 - x) * secondWeight α h n x = (1 - x ^ (n + 1)) * occPot α h n x := by
  rw [secondWeight, ← mul_assoc, occPoly_mul]

private lemma secondRate_mem (α h : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - x) * secondWeight α h n x ∈ Icc 0 (sweepMeanTime α h) := by
  rw [secondRate_eq]
  exact ⟨mul_nonneg (occRate_mem n hx).1 (occPot_mem α h n hx).1,
    (mul_le_of_le_one_left (occPot_mem α h n hx).1 (occRate_mem n hx).2).trans
      (occPot_mem α h n hx).2⟩

private lemma tendsto_secondRate (α h : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => (1 - x) * secondWeight α h n x) atTop (𝓝 (meanPotential α h x)) := by
  rcases hx.2.eq_or_lt with rfl | hx1
  · simp only [sub_self, zero_mul, meanPotential_one]
    exact tendsto_const_nhds
  simp_rw [secondRate_eq]
  simpa using (tendsto_occRate ⟨hx.1, hx1⟩).mul (tendsto_occPot α h hx)

private lemma tendsto_secondPotential_zero (α h : ℝ) :
    Tendsto (fun n => potential α h (secondWeight α h n) 0) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, greenDensity α h x * meanPotential α h x)) := by
  simp_rw [potential_zero α h (contDiff_secondWeight α h _)]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => greenDensity α h x * sweepMeanTime α h)
  · exact Eventually.of_forall fun n => ((continuous_greenDensity α h).mul
      ((continuous_const.sub continuous_id).mul
        (contDiff_secondWeight α h n).continuous)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rw [norm_mul, Real.norm_of_nonneg (greenDensity_nonneg α h x),
      Real.norm_of_nonneg (secondRate_mem α h n hxI).1]
    exact mul_le_mul_of_nonneg_left (secondRate_mem α h n hxI).2 (greenDensity_nonneg α h x)
  · exact ((continuous_greenDensity α h).mul continuous_const).intervalIntegrable _ _
  · refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    exact (tendsto_secondRate α h ⟨hx.1.le, hx.2⟩).const_mul _

/-! ### The variance as a Green double integral -/

/-- The integrand of the variance of the fixation time. -/
private noncomputable def varianceDensity (α h ξ : ℝ) : ℝ :=
  (sweepScale α h 1 - sweepScale α h ξ) ^ 2 /
      (sweepScale α h 1 ^ 2 * (ξ * (1 - ξ)) * sweepScaleDensity α h ξ) *
    ∫ η in (0 : ℝ)..ξ, sweepScale α h η ^ 2 / (η * (1 - η) * sweepScaleDensity α h η)

private lemma weightIntegrand_inv (α h z : ℝ) :
    z * weightIntegrand α h (fun x => (1 - x)⁻¹) z =
      sweepScale α h z ^ 2 / (z * (1 - z) * sweepScaleDensity α h z) := by
  have hd : sweepScaleDensity α h z ≠ 0 := (exp_pos _).ne'
  rw [weightIntegrand, sweepScale_eq_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rcases eq_or_ne z 1 with rfl | hz1
  · simp
  have hz1' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  field_simp

private lemma green_mul_sub (α h : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    greenDensity α h y * (meanPotential α h y - ∫ x in y..1, greenDensity α h x) =
      4 * varianceDensity α h y := by
  have hS1 := (sweepScale_pos α h one_pos).ne'
  have hSy := (sweepScale_pos α h hy.1).ne'
  have hd : sweepScaleDensity α h y ≠ 0 := (exp_pos _).ne'
  have hy0 := hy.1.ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
  have hP := weightAverage_mul_sq α h (fun x => (1 - x)⁻¹) y
  simp_rw [weightIntegrand_inv] at hP
  have hW : weightAverage α h (fun x => (1 - x)⁻¹) y =
      (∫ η in (0 : ℝ)..y, sweepScale α h η ^ 2 / (η * (1 - η) * sweepScaleDensity α h η)) /
        y ^ 2 := by
    rw [← hP]
    field_simp
  rw [meanPotential, add_sub_cancel_left, hW, greenDensity_eq α h hy, sweepGreen,
    ite_eq_left hy.1.le, varianceDensity,
    show scaleAverage α h y = sweepScale α h y / y from
      (eq_div_iff hy0).2 (by rw [sweepScale_eq_mul, mul_comm])]
  field_simp
  ring

private lemma integral_green_mul_tail (α h : ℝ) :
    (∫ y in (0 : ℝ)..1, greenDensity α h y * ∫ x in y..1, greenDensity α h x) =
      sweepMeanTime α h ^ 2 / 2 := by
  have hc := continuous_greenDensity α h
  let F : ℝ → ℝ := fun y => ∫ x in y..1, greenDensity α h x
  have hF : ∀ y, HasDerivAt F (-greenDensity α h y) y := fun y =>
    (intervalIntegral.integral_hasStrictDerivAt_left (hc.intervalIntegrable y 1)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun y => (hF y).continuousAt
  have hd : ∀ y, HasDerivAt (fun y => F y ^ 2) (-(2 * (greenDensity α h y * F y))) y := by
    intro y
    convert (hF y).pow 2 using 1
    simp
    ring
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((continuous_const.mul (hc.mul hFc)).neg.intervalIntegrable 0 1)
  have h0 : F 0 = sweepMeanTime α h := integral_greenDensity α h
  have h1 : F 1 = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, h0, h1] at key
  change (∫ y in (0 : ℝ)..1, greenDensity α h y * F y) = _
  linarith

private lemma variance_identity (α h : ℝ) :
    IntervalIntegrable (varianceDensity α h) volume 0 1 ∧
      2 * (∫ x in (0 : ℝ)..1, greenDensity α h x * meanPotential α h x) -
          sweepMeanTime α h ^ 2 = 8 * ∫ x in (0 : ℝ)..1, varianceDensity α h x := by
  have hc := continuous_greenDensity α h
  have hFc : Continuous fun y => ∫ x in y..1, greenDensity α h x :=
    continuous_iff_continuousAt.2 fun y =>
      (intervalIntegral.integral_hasStrictDerivAt_left (hc.intervalIntegrable y 1)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt.continuousAt
  have hGU : IntervalIntegrable (fun x => greenDensity α h x * meanPotential α h x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    refine Integrable.mono' ((hc.mul (continuous_const :
      Continuous fun _ : ℝ => sweepMeanTime α h)).integrableOn_Icc)
      (hc.aestronglyMeasurable.restrict.mul
      (aestronglyMeasurable_meanPotential α h)) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
    rw [norm_mul, Real.norm_of_nonneg (greenDensity_nonneg α h x),
      Real.norm_of_nonneg (meanPotential_mem α h hx).1]
    exact mul_le_mul_of_nonneg_left (meanPotential_mem α h hx).2 (greenDensity_nonneg α h x)
  have hGF : IntervalIntegrable (fun y => greenDensity α h y * ∫ x in y..1, greenDensity α h x)
      volume 0 1 := (hc.mul hFc).intervalIntegrable _ _
  have hD := hGU.sub hGF
  have hEq : EqOn (fun y => greenDensity α h y * meanPotential α h y -
      greenDensity α h y * ∫ x in y..1, greenDensity α h x)
      (fun y => 4 * varianceDensity α h y) (Ioo 0 1) := by
    intro y hy
    simp only
    rw [← mul_sub, green_mul_sub α h hy]
  have hV4 : IntervalIntegrable (fun y => 4 * varianceDensity α h y) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hD ⊢
    exact hD.congr_fun hEq measurableSet_Ioo
  have hV : IntervalIntegrable (varianceDensity α h) volume 0 1 := by
    simpa using hV4.const_mul (1 / 4)
  refine ⟨hV, ?_⟩
  have hint : (∫ y in (0 : ℝ)..1, (greenDensity α h y * meanPotential α h y -
      greenDensity α h y * ∫ x in y..1, greenDensity α h x)) =
      ∫ y in (0 : ℝ)..1, 4 * varianceDensity α h y :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one hEq
  rw [intervalIntegral.integral_sub hGU hGF, integral_green_mul_tail,
    intervalIntegral.integral_const_mul] at hint
  linarith

/-! ### Absorption of the conditioned diffusion -/

-- The finite and countable hitting bounds follow the martingale argument in
-- `KimuraFixationProcess`, using the supermartingale inequality on each hitting event.

/-- For a supermartingale and finitely many times `r ≤ t`, the integral of `Y t` over the event that
`Y r ≤ δ` for one of them is at most that of the constant `δ`. -/
private theorem finite_hit_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ) (t : ℝ≥0) (δ : ℝ)
    (S : Finset ℝ≥0) (ht : ∀ r ∈ S, r ≤ t) :
    (∫ ω in {ω | ∃ r ∈ S, Y r ω ≤ δ}, Y t ω ∂μ) ≤
      ∫ _ in {ω | ∃ r ∈ S, Y r ω ≤ δ}, δ ∂μ := by
  classical
  revert ht
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a S hmax ih =>
    intro ht
    let E : Set Ω := {ω | ∃ r ∈ S, Y r ω ≤ δ}
    let A : Set Ω := {ω | Y a ω ≤ δ} \ E
    have hE : MeasurableSet[ℱ a] E := by
      have heq : E = ⋃ r ∈ S, {ω | Y r ω ≤ δ} := by
        ext ω
        simp [E]
      rw [heq]
      exact Finset.measurableSet_biUnion S fun r hr =>
        measurableSet_le ((hY.stronglyMeasurable r).mono
          (ℱ.mono (hmax r hr).le)).measurable measurable_const
    have hA : MeasurableSet[ℱ a] A :=
      (measurableSet_le (hY.stronglyMeasurable a).measurable measurable_const).diff hE
    have hA0 : MeasurableSet A := ℱ.le a A hA
    have hdis : Disjoint E A := by
      apply Set.disjoint_left.mpr
      intro ω hω hAω
      exact hAω.2 hω
    have heq : {ω | ∃ r ∈ insert a S, Y r ω ≤ δ} = E ∪ A := by
      ext ω
      simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
      change (Y a ω ≤ δ ∨ ω ∈ E) ↔ ω ∈ E ∨ (Y a ω ≤ δ ∧ ω ∉ E)
      tauto
    rw [heq, setIntegral_union hdis hA0 (hY.integrable t).integrableOn
      (hY.integrable t).integrableOn,
      setIntegral_union hdis hA0 (integrable_const δ).integrableOn
        (integrable_const δ).integrableOn]
    refine add_le_add (ih (fun r hr => ht r (Finset.mem_insert_of_mem hr))) ?_
    refine (hY.setIntegral_le (ht a (Finset.mem_insert_self a S)) hA).trans ?_
    exact setIntegral_mono_on (hY.integrable a).integrableOn
      (integrable_const δ).integrableOn hA0 fun ω hω => hω.1

/-- The countable version of `finite_hit_bound` along `min (u k) t`, for `0 ≤ δ`. -/
private theorem countable_hit_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (t : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ) (u : ℕ → ℝ≥0) :
    (∫ ω in {ω | ∃ k, Y (min (u k) t) ω ≤ δ}, Y t ω ∂μ) ≤ δ := by
  classical
  let S : ℕ → Finset ℝ≥0 := fun n => (Finset.range n).image (fun k => min (u k) t)
  let E : ℕ → Set Ω := fun n => {ω | ∃ r ∈ S n, Y r ω ≤ δ}
  have hE : ∀ n, MeasurableSet (E n) := by
    intro n
    have heq : E n = ⋃ r ∈ S n, {ω | Y r ω ≤ δ} := by
      ext ω
      simp [E]
    rw [heq]
    exact Finset.measurableSet_biUnion (S n) fun r _ =>
      measurableSet_le ((hY.stronglyMeasurable r).mono (ℱ.le r)).measurable
        measurable_const
  have hmono : Monotone E := by
    intro n m hnm ω hω
    rcases hω with ⟨r, hr, hYω⟩
    refine ⟨r, ?_, hYω⟩
    exact Finset.image_subset_image (Finset.range_mono hnm) hr
  have heq : (⋃ n, E n) = {ω | ∃ k, Y (min (u k) t) ω ≤ δ} := by
    ext ω
    simp only [mem_iUnion, E, mem_ofPred_eq, S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, r, ⟨k, _, rfl⟩, hω⟩
      exact ⟨k, hω⟩
    · rintro ⟨k, hω⟩
      exact ⟨k + 1, min (u k) t, ⟨k, Nat.lt_succ_self k, rfl⟩, hω⟩
  rw [← heq]
  apply le_of_tendsto (tendsto_setIntegral_of_monotone hE hmono
    (hY.integrable t).integrableOn)
  exact Eventually.of_forall fun n => (finite_hit_bound hY t δ (S n) (by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    exact min_le_right _ _)).trans (by
      calc (∫ _ in E n, δ ∂μ) ≤ ∫ _, δ ∂μ :=
             setIntegral_le_integral (integrable_const δ) (Eventually.of_forall fun _ => hδ)
           _ = δ := by simp)

/-- A continuous nonnegative supermartingale that is zero before a fixed time is zero
at that time almost surely. -/
private theorem fixed_time_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ) (hnn : ∀ t ω, 0 ≤ Y t ω)
    (hc : ∀ ω, Continuous fun t => Y t ω) (u : ℕ → ℝ≥0) (hu : DenseRange u)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ s, s < t → Y s ω = 0 → Y t ω = 0 := by
  let E : ℕ → Set Ω := fun m =>
    {ω | ∃ k, Y (min (u k) t) ω ≤ 1 / ((m : ℝ) + 1)}
  let D : Set Ω := ⋂ m, E m
  have hE : ∀ m, MeasurableSet (E m) := by
    intro m
    have heq : E m = ⋃ k, {ω | Y (min (u k) t) ω ≤ 1 / ((m : ℝ) + 1)} := by
      ext; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_le ((hY.stronglyMeasurable (min (u k) t)).mono
        (ℱ.le _)).measurable measurable_const
  have hD : MeasurableSet D := MeasurableSet.iInter hE
  have hbound : ∀ m : ℕ, (∫ ω in D, Y t ω ∂μ) ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    refine (setIntegral_mono_set (hY.integrable t).integrableOn
      (Eventually.of_forall fun ω => hnn t ω) ?_).trans
        (countable_hit_bound hY t _ (by positivity) u)
    exact Eventually.of_forall fun ω hω => mem_iInter.mp hω m
  have hzero : (∫ ω in D, Y t ω ∂μ) = 0 := by
    apply le_antisymm
    · exact ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall hbound)
    · exact integral_nonneg (hnn t)
  have hae : ∀ᵐ ω ∂μ, ω ∈ D → Y t ω = 0 := by
    apply (ae_restrict_iff' hD).mp
    exact (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω => hnn t ω) (hY.integrable t).integrableOn).mp hzero
  filter_upwards [hae] with ω hω
  intro s hst hs
  apply hω
  apply mem_iInter.mpr
  intro m
  have hδ : 0 < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨k, hr⟩ := hu.exists_mem_open
    ((isOpen_lt (hc ω) continuous_const).inter isOpen_Iio)
    (show ({r | Y r ω < 1 / ((m : ℝ) + 1)} ∩ Iio t).Nonempty from
      ⟨s, by simpa [hs] using hδ, hst⟩)
  refine ⟨k, ?_⟩
  rw [min_eq_left (show u k ≤ t from hr.2.le)]
  exact hr.1.le

/-- A nonnegative supermartingale with continuous paths stays at `0` once it hits `0`. -/
private theorem ae_stay_zero_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y ℱ μ)
    (hnn : ∀ t ω, 0 ≤ Y t ω) (hc : ∀ ω, Continuous fun t => Y t ω) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → Y s ω = 0 → Y t ω = 0 := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ s, s < u k → Y s ω = 0 → Y (u k) ω = 0 :=
    ae_all_iff.mpr fun k => fixed_time_zero hY hnn hc u hu (u k)
  filter_upwards [hall] with ω hω
  intro s t hst hs
  rcases hst.eq_or_lt with rfl | hst
  · exact hs
  · by_contra ht
    obtain ⟨k, hr⟩ := hu.exists_mem_open
      ((isOpen_ne_fun (hc ω) continuous_const).inter isOpen_Ioi)
      (show ({r | Y r ω ≠ 0} ∩ Ioi s).Nonempty from ⟨t, ht, hst⟩)
    exact hr.1 (hω k s hr.2 hs)


section Solution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {α h : ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}

private lemma integrable_solution_comp
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) μ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 1))
  have hm := hf.measurable.comp ((hX.2.2.1 t).mono (ℱ.le t)).measurable
  exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω => hB _ (hX.1 t ω))

private lemma conditionedDrift_eq (α h x : ℝ) :
    conditionedSweepDrift α h x = sweepDrift α h x +
      (1 - x) * sweepScaleDensity α h x / scaleAverage α h x := by
  by_cases hx : x = 0
  · have hd : sweepScaleDensity α h 0 = 1 := by simp [sweepScaleDensity]
    simp [hx, conditionedSweepDrift, sweepDrift, scaleAverage, segmentAverage, hd]
  simp only [conditionedSweepDrift, hx, ↓reduceIte, sweepScale_eq_mul α h x]
  field_simp [hx, (scaleAverage_pos α h x).ne']

private lemma continuous_conditionedDrift (α h : ℝ) : Continuous (conditionedSweepDrift α h) := by
  rw [show conditionedSweepDrift α h = (fun x => sweepDrift α h x +
    (1 - x) * sweepScaleDensity α h x / scaleAverage α h x) from
    funext (conditionedDrift_eq α h)]
  exact (by fun_prop : Continuous (fun x => α * (h + x * (1 - 2 * h)) * x * (1 - x))).add
    (((continuous_const.sub continuous_id).mul (continuous_sweepScaleDensity α h)).div
      (contDiff_scaleAverage α h (n := 1)).continuous (fun x => (scaleAverage_pos α h x).ne'))

private lemma one_sub_supermartingale (ha : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    Supermartingale (fun t ω => 1 - X t ω) ℱ μ := by
  let b := conditionedSweepDrift α h
  have hbc := continuous_conditionedDrift α h
  let A := fun (t : ℝ≥0) (ω : Ω) => ∫ s in (0 : ℝ)..(t : ℝ), b (X (Real.toNNReal s) ω)
  have hM : Martingale (fun t ω => X t ω - X 0 ω - A t ω) ℱ μ := by
    have heq : diffusionGenerator b (fun x => x * (1 - x)) id = b := by
      funext x
      simp [diffusionGenerator]
    simpa only [A, b, heq, id_eq] using hX.2.2.2 id contDiff_id
  have hI : ∀ t, Integrable (X t) μ := fun t => integrable_solution_comp hX continuous_id t
  have hIA : ∀ t, Integrable (A t) μ := by
    intro t
    convert ((hI t).sub (hI 0)).sub (hM.integrable t) using 1
    funext ω
    change _ = (X t ω - X 0 ω) - (X t ω - X 0 ω - A t ω)
    ring
  have hsub : Submartingale X ℱ μ := by
    refine submartingale_of_setIntegral_le hX.2.2.1 hI fun i j hij s hs => ?_
    have hsm := ℱ.le _ _ hs
    have hm := hM.setIntegral_eq hij hs
    have hA : ∀ t ω, IntervalIntegrable (fun z => b (X (Real.toNNReal z) ω)) volume 0 t :=
      fun t ω => (hbc.comp ((hX.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hmono : ∀ ω, A i ω ≤ A j ω := by
      intro ω
      have he := intervalIntegral.integral_add_adjacent_intervals (hA i ω)
        ((hbc.comp ((hX.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable (i : ℝ) (j : ℝ))
      have hpos : 0 ≤ ∫ z in (i : ℝ)..(j : ℝ), b (X (Real.toNNReal z) ω) := by
        apply intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hij)
        intro z _
        have hx := hX.1 (Real.toNNReal z) ω
        have hq : 0 ≤ h + X (Real.toNNReal z) ω * (1 - 2 * h) := by
          have hv := mul_nonneg hh.1.le (sub_nonneg.2 hx.2)
          have hw := mul_nonneg (sub_nonneg.2 hh.2.le) hx.1
          linarith
        unfold b
        rw [conditionedDrift_eq]
        exact add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg ha.le hq) hx.1) (sub_nonneg.2 hx.2))
          (div_nonneg (mul_nonneg (sub_nonneg.2 hx.2) (exp_pos _).le) (scaleAverage_pos ..).le)
      change A i ω + _ = A j ω at he
      linarith
    have hAint := setIntegral_mono_on (hIA i).integrableOn (hIA j).integrableOn hsm
      (fun ω _ => hmono ω)
    change (∫ ω in s, (X i - X 0 - A i) ω ∂μ) = (∫ ω in s, (X j - X 0 - A j) ω ∂μ) at hm
    rw [integral_sub' ((hI i).sub (hI 0)).integrableOn (hIA i).integrableOn,
      integral_sub' ((hI j).sub (hI 0)).integrableOn (hIA j).integrableOn,
      integral_sub' (hI i).integrableOn (hI 0).integrableOn,
      integral_sub' (hI j).integrableOn (hI 0).integrableOn] at hm
    linarith
  exact (martingale_const ℱ μ (1 : ℝ)).supermartingale.add hsub.neg

private lemma ae_stay_one (ha : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → X s ω = 1 → X t ω = 1 := by
  filter_upwards [ae_stay_zero_of_supermartingale (one_sub_supermartingale ha hh hX)
    (fun t ω => sub_nonneg.2 (hX.1 t ω).2) (fun ω => continuous_const.sub (hX.2.1 ω))]
    with ω hω s t hst hs
  exact (sub_eq_zero.mp (hω s t hst (by simp [hs]))).symm


private lemma tendsto_occupationRate (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => 1 - x ^ (n + 1)) atTop (𝓝 (if x = 1 then 0 else 1)) := by
  by_cases h : x = 1
  · simp [h]
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 (lt_of_le_of_ne hx.2 h)
  simpa [h, pow_succ] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.mul_const x)

omit [IsProbabilityMeasure μ] in
private lemma integral_lin (f g k : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hk : Integrable k μ) :
    ∫ ω, (f ω - g ω + k ω) ∂μ = (∫ ω, f ω ∂μ) - (∫ ω, g ω ∂μ) + ∫ ω, k ω ∂μ := by
  rw [integral_add (show Integrable (fun ω => f ω - g ω) μ from hf.sub hg) hk,
    integral_sub hf hg]

/-- Dynkin's formula for the potential of a weight between two times. -/
private lemma occupation_identity
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω => ∫ r in (s : ℝ)..(t : ℝ),
        (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) μ ∧
      ∫ ω, (∫ r in (s : ℝ)..(t : ℝ),
          (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) ∂μ =
        (∫ ω, potential α h p (X s ω) ∂μ) - ∫ ω, potential α h p (X t ω) ∂μ := by
  have hf := contDiff_potential α h hp
  have hi : ∀ r, Integrable (fun ω => potential α h p (X r ω)) μ :=
    fun r => integrable_solution_comp hX hf.continuous r
  have hmEq : (fun (r : ℝ≥0) (ω : Ω) => potential α h p (X r ω) - potential α h p (X 0 ω) -
      ∫ u in (0 : ℝ)..(r : ℝ),
        diffusionGenerator (conditionedSweepDrift α h) (fun x => x * (1 - x)) (potential α h p)
          (X (Real.toNNReal u) ω)) =
      fun r ω => potential α h p (X r ω) - potential α h p (X 0 ω) +
        ∫ u in (0 : ℝ)..(r : ℝ), (1 - X (Real.toNNReal u) ω) * p (X (Real.toNNReal u) ω) := by
    funext r ω
    simp_rw [generator_potential α h hp (hX.1 _ _), intervalIntegral.integral_neg,
      sub_neg_eq_add]
  have hM := hmEq ▸ hX.2.2.2 (potential α h p) hf
  have hA : ∀ r : ℝ≥0, Integrable (fun ω => ∫ u in (0 : ℝ)..(r : ℝ),
      (1 - X (Real.toNNReal u) ω) * p (X (Real.toNNReal u) ω)) μ := by
    intro r
    convert (hM.integrable r).sub ((hi r).sub (hi 0)) using 1
    funext ω
    simp only [Pi.sub_apply]
    ring
  have hpath : ∀ ω, Continuous fun u : ℝ =>
      (1 - X (Real.toNNReal u) ω) * p (X (Real.toNNReal u) ω) := fun ω =>
    (continuous_const.sub ((hX.2.1 ω).comp continuous_real_toNNReal)).mul
      (hp.continuous.comp ((hX.2.1 ω).comp continuous_real_toNNReal))
  have hsplit : ∀ ω, (∫ r in (s : ℝ)..(t : ℝ),
      (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) =
      (∫ u in (0 : ℝ)..(t : ℝ), (1 - X (Real.toNNReal u) ω) * p (X (Real.toNNReal u) ω)) -
        ∫ u in (0 : ℝ)..(s : ℝ), (1 - X (Real.toNNReal u) ω) * p (X (Real.toNNReal u) ω) :=
    fun ω => (intervalIntegral.integral_interval_sub_left ((hpath ω).intervalIntegrable _ _)
      ((hpath ω).intervalIntegrable _ _)).symm
  have hm := hM.setIntegral_eq hst MeasurableSet.univ
  simp only [setIntegral_univ] at hm
  rw [integral_lin _ _ _ (hi s) (hi 0) (hA s), integral_lin _ _ _ (hi t) (hi 0) (hA t)] at hm
  simp_rw [hsplit]
  refine ⟨(hA t).sub (hA s), ?_⟩
  rw [integral_sub (hA t) (hA s)]
  linarith

private lemma integral_occupation
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) (n : ℕ) (t : ℝ≥0) :
    let F := fun ω => ∫ s in (0 : ℝ)..(t : ℝ), 1 - X (Real.toNNReal s) ω ^ (n + 1)
    Integrable F μ ∧ ∫ ω, F ω ∂μ = occPot α h n 0 - ∫ ω, occPot α h n (X t ω) ∂μ := by
  obtain ⟨hI, hE⟩ := occupation_identity hX (contDiff_occPoly n) (zero_le (a := t))
  simp only [occPoly_mul, NNReal.coe_zero] at hI hE
  have hstart : (∫ ω, potential α h (occPoly n) (X 0 ω) ∂μ) = occPot α h n 0 := by
    rw [integral_congr_ae (hX0.mono fun ω hω => congrArg (potential α h (occPoly n)) hω)]
    simp [occPot]
  refine ⟨hI, ?_⟩
  rw [hE, hstart]
  rfl

private lemma fixation_facts (ha : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    (∀ᵐ ω ∂μ, ∀ s : ℝ≥0, X s ω = 1 ↔ fixationTime X ω ≤ s) ∧
      Integrable (fun ω => (fixationTime X ω : ℝ)) μ ∧
      ∫ ω, (fixationTime X ω : ℝ) ∂μ = sweepMeanTime α h := by
  let H := fun (t : ℝ≥0) (ω : Ω) =>
    ∫ s in (0 : ℝ)..(t : ℝ), if X (Real.toNNReal s) ω = 1 then (0 : ℝ) else 1
  let F := fun (n : ℕ) (t : ℝ≥0) (ω : Ω) =>
    ∫ s in (0 : ℝ)..(t : ℝ), 1 - X (Real.toNNReal s) ω ^ (n + 1)
  let U := occPot α h
  let T := sweepMeanTime α h
  have hD : ∀ n t, Integrable (F n t) μ ∧
      ∫ ω, F n t ω ∂μ = U n 0 - ∫ ω, U n (X t ω) ∂μ :=
    integral_occupation hX hX0
  have hUH : Tendsto (fun n => U n 0) atTop (𝓝 T) := by
    change Tendsto (fun n => occPot α h n 0) atTop (𝓝 (sweepMeanTime α h))
    simp_rw [occPot, potential_zero α h (contDiff_occPoly _), occPoly_mul, ← integral_greenDensity,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    let ν := volume.restrict (Ioo (0 : ℝ) 1)
    apply tendsto_integral_of_dominated_convergence (μ := ν) (fun x => ‖greenDensity α h x‖)
    · intro n
      exact ((continuous_greenDensity α h).mul
        (continuous_const.sub (continuous_id.pow _))).aestronglyMeasurable
    · exact ((continuous_greenDensity α h).norm.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · intro n
      refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
      rw [norm_mul, Real.norm_eq_abs (1 - x ^ (n + 1)),
        abs_of_nonneg (occRate_mem n ⟨hx.1.le, hx.2.le⟩).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (occRate_mem n ⟨hx.1.le, hx.2.le⟩).2
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
      simpa [hx.2.ne] using (tendsto_occupationRate x ⟨hx.1.le, hx.2.le⟩).const_mul
        (greenDensity α h x)
  have hlim : ∀ t ω, Tendsto (fun n => F n t ω) atTop (𝓝 (H t ω)) := by
    intro t ω
    simp only [F, H, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact (continuous_const.sub (((hX.2.1 ω).comp continuous_real_toNNReal).pow _))
        |>.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine ae_of_all _ fun s => ?_
      have h := occRate_mem n (hX.1 (Real.toNNReal s) ω)
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    · exact ae_of_all _ fun s => tendsto_occupationRate _ (hX.1 _ _)
  have hFbound : ∀ n t ω, ‖F n t ω‖ ≤ (t : ℝ) := by
    intro n t ω
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      fun s _ => ?_).trans (by simp)
    have h := occRate_mem n (hX.1 (Real.toNNReal s) ω)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hHm : ∀ t, AEStronglyMeasurable (H t) μ := fun t =>
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hD n t).1.aestronglyMeasurable)
      (ae_of_all _ (hlim t))
  have hHi : ∀ t, Integrable (H t) μ := fun t =>
    Integrable.of_bound (hHm t) t (ae_of_all _ fun ω =>
      le_of_tendsto' ((hlim t ω).norm) (fun n => hFbound n t ω))
  have hH0 : ∀ t ω, 0 ≤ H t ω := fun t ω =>
    intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun _ _ => by split_ifs <;> norm_num
  have hEF : ∀ t, Tendsto (fun n => ∫ ω, F n t ω ∂μ) atTop (𝓝 (∫ ω, H t ω ∂μ)) := fun t =>
    tendsto_integral_of_dominated_convergence (fun _ => (t : ℝ))
      (fun n => (hD n t).1.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hFbound n t)) (ae_of_all _ (hlim t))
  have hE : ∀ t, ∫ ω, H t ω ∂μ ≤ T := fun t =>
    le_of_tendsto_of_tendsto' (hEF t) hUH fun n => by
      rw [(hD n t).2]
      exact sub_le_self _ (integral_nonneg fun ω => (occPot_mem α h n (hX.1 t ω)).1)
  have hhit : ∀ᵐ ω ∂μ, ∃ t, X t ω = 1 := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    have hb : ∀ t : ℝ, 0 < t →
        μ {ω | ¬∃ s, X s ω = 1} ≤ ENNReal.ofReal (T / t) := by
      intro t ht
      let r := Real.toNNReal t
      have hsubset : {ω | ¬∃ s, X s ω = 1} ⊆ {ω | t ≤ H r ω} := by
        intro ω hω
        change t ≤ H r ω
        simp only [H, show ∀ s, X s ω ≠ 1 from fun s hs => hω ⟨s, hs⟩,
          ite_false, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
          r, Real.coe_toNNReal _ ht.le, le_rfl]
      refine (measure_mono hsubset).trans ?_
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ ht, mul_comm]
      exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hH0 r)) (hHi r) t).trans (hE r)
    have ht := ENNReal.tendsto_ofReal
      (tendsto_const_nhds (x := T).div_atTop (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
    exact ge_of_tendsto (by simpa using ht)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hb t ht)
  have hafter := ae_stay_one ha hh hX
  have hpaths : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, X s ω = 1 ↔ fixationTime X ω ≤ s := by
    filter_upwards [hhit, hafter] with ω ⟨r, hr⟩ hω s
    have hcl : IsClosed {t | X t ω = 1} := isClosed_eq (hX.2.1 ω) continuous_const
    have hfix : X (fixationTime X ω) ω = 1 := hcl.csInf_mem ⟨r, hr⟩ (OrderBot.bddBelow _)
    exact ⟨fun hs => csInf_le (OrderBot.bddBelow _) hs, fun hs => hω _ s hs hfix⟩
  have hH : ∀ t, H t =ᵐ[μ] fun ω => min (t : ℝ) (fixationTime X ω : ℝ) := by
    intro t
    filter_upwards [hpaths] with ω hω
    let τ := (fixationTime X ω : ℝ)
    rw [show H t ω = ∫ s in (0 : ℝ)..(t : ℝ), if X (Real.toNNReal s) ω = 1
        then (0 : ℝ) else 1 from rfl, intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      integral_Ioc_eq_integral_Ioo]
    suffices he : EqOn (fun s => if X (Real.toNNReal s) ω = 1 then (0 : ℝ) else 1)
        ((Ioo (0 : ℝ) τ).indicator (fun _ => (1 : ℝ))) (Ioo 0 t) by
      rw [setIntegral_congr_fun measurableSet_Ioo he, setIntegral_indicator measurableSet_Ioo]
      simp [Ioo_inter_Ioo, τ]
    intro s hs
    have hcond : X (Real.toNNReal s) ω = 1 ↔ τ ≤ s := by
      rw [hω, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1.le]
    by_cases h : s < τ
    · simp [indicator_of_mem (show s ∈ Ioo (0 : ℝ) τ from ⟨hs.1, h⟩), hcond, h.not_ge]
    · simp [hcond, le_of_not_gt h]
  let V := fun (k : ℕ) ω => min (k : ℝ) (fixationTime X ω : ℝ)
  have hVint : ∀ k, Integrable (V k) μ := fun k =>
    (hHi (k : ℝ≥0)).congr (by simpa [V] using hH (k : ℝ≥0))
  have hVlim : ∀ ω, Tendsto (fun k => V k ω) atTop (𝓝 (fixationTime X ω : ℝ)) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈(fixationTime X ω : ℝ)⌉₊] with k hk
    exact (min_eq_right ((Nat.le_ceil _).trans (by exact_mod_cast hk))).symm
  have hVm : AEMeasurable (fun ω => (fixationTime X ω : ℝ)) μ :=
    (aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hVint k).aestronglyMeasurable)
      (ae_of_all _ hVlim)).aemeasurable
  have hVmono : Monotone V := fun _ _ hab _ => min_le_min_right _ (by exact_mod_cast hab)
  have hVsup : ∀ ω, ⨆ k, ENNReal.ofReal (V k ω) = ENNReal.ofReal (fixationTime X ω : ℝ) :=
    fun ω => tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ hab => ENNReal.ofReal_le_ofReal
      (hVmono hab ω))) (ENNReal.tendsto_ofReal (hVlim ω))
  have hVI : (∫⁻ ω, ENNReal.ofReal (fixationTime X ω : ℝ) ∂μ) ≤ ENNReal.ofReal T := by
    simp_rw [← hVsup]
    rw [lintegral_iSup' (fun k => (hVint k).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun ω _ _ hab => ENNReal.ofReal_le_ofReal (hVmono hab ω))]
    refine iSup_le fun k => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hVint k) (ae_of_all _ fun ω =>
      le_min k.cast_nonneg (NNReal.coe_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    exact (integral_congr_ae (by simpa [V] using (hH (k : ℝ≥0)).symm)).trans_le (hE _)
  have hTfin : Integrable (fun ω => (fixationTime X ω : ℝ)) μ :=
    ⟨hVm.aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (NNReal.coe_nonneg _)] using
        hVI.trans_lt ENNReal.ofReal_lt_top⟩
  have hTV := integral_tendsto_of_tendsto_of_monotone hVint hTfin
    (ae_of_all _ fun ω a b hab => hVmono hab ω) (ae_of_all _ hVlim)
  have hHlim : Tendsto (fun k : ℕ => ∫ ω, H (k : ℝ≥0) ω ∂μ) atTop
      (𝓝 (∫ ω, (fixationTime X ω : ℝ) ∂μ)) :=
    hTV.congr fun k => integral_congr_ae (by simpa [V] using (hH (k : ℝ≥0)).symm)
  have hp : Tendsto (fun k : ℕ => ∫ ω, (if X (k : ℝ≥0) ω = 1 then (0 : ℝ) else 1) ∂μ)
      atTop (𝓝 0) := by
    have hm : ∀ k : ℕ, Measurable (fun ω => if X (k : ℝ≥0) ω = 1 then (0 : ℝ) else 1) :=
      fun k => Measurable.ite
        (measurableSet_eq_fun ((hX.2.2.1 _).mono (ℱ.le _)).measurable measurable_const)
        measurable_const measurable_const
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (hm k).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => by split_ifs <;> norm_num)
      (f := fun _ => (0 : ℝ)) (by
        filter_upwards [hpaths] with ω hω
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop ⌈(fixationTime X ω : ℝ)⌉₊] with k hk
        have hk' : fixationTime X ω ≤ (k : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
          exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
        simp [hω _ |>.2 hk'])
  have hLower : ∀ k : ℕ, T - T *
      (∫ ω, (if X (k : ℝ≥0) ω = 1 then (0 : ℝ) else 1) ∂μ) ≤ ∫ ω, H (k : ℝ≥0) ω ∂μ := by
    intro k
    let t : ℝ≥0 := k
    let J := fun ω => if X t ω = 1 then (0 : ℝ) else 1
    have hJi : Integrable J μ := by
      apply Integrable.of_bound (C := 1)
      · exact (Measurable.ite
          (measurableSet_eq_fun ((hX.2.2.1 t).mono (ℱ.le t)).measurable measurable_const)
          measurable_const measurable_const).aestronglyMeasurable
      · exact ae_of_all _ fun ω => by dsimp [J]; split_ifs <;> norm_num
    refine le_of_tendsto_of_tendsto' (hUH.sub (hUH.mul_const (∫ ω, J ω ∂μ))) (hEF t) fun n => ?_
    rw [(hD n t).2]
    apply sub_le_sub_left
    rw [← integral_const_mul]
    refine integral_mono
      (integrable_solution_comp hX (contDiff_occPot α h n).continuous t)
      (hJi.const_mul _) fun ω => ?_
    have hx := hX.1 t ω
    by_cases hw : X t ω = 1
    · simp [J, hw, U, occPot, potential_one]
    simp only [J, hw, ite_false, mul_one, U]
    exact potential_le_zero α h (contDiff_occPoly n) (fun _ hy => occPoly_nonneg n hy.1) hx
  refine ⟨hpaths, hTfin, le_antisymm (le_of_tendsto' hHlim fun k => hE _) ?_⟩
  exact le_of_tendsto_of_tendsto' (by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := T)).sub
      (hp.const_mul T)) hHlim hLower

private lemma real_le_of_toNNReal {r : ℝ} {T : ℝ≥0} (hr : (T : ℝ) ≤ r) : T ≤ Real.toNNReal r := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg _).trans hr)]
  exact hr

/-- Dynkin's formula for the potential of a weight from a fixed time until fixation. -/
private lemma occupation_tail
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hpaths : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, X s ω = 1 ↔ fixationTime X ω ≤ s)
    (hT : Integrable (fun ω => (fixationTime X ω : ℝ)) μ)
    {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (hp0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p x) (s : ℝ≥0) :
    Integrable (fun ω => ∫ r in (s : ℝ)..max (s : ℝ) (fixationTime X ω),
        (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) μ ∧
      ∫ ω, (∫ r in (s : ℝ)..max (s : ℝ) (fixationTime X ω),
          (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) ∂μ =
        ∫ ω, potential α h p (X s ω) ∂μ := by
  have hgc : Continuous fun x : ℝ => (1 - x) * p x :=
    (continuous_const.sub continuous_id).mul hp.continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgc.continuousOn (s := Icc 0 1))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hg0 : ∀ r : ℝ, ∀ ω, 0 ≤ (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω) :=
    fun r ω => mul_nonneg (sub_nonneg.2 (hX.1 _ ω).2) (hp0 _ (hX.1 _ ω))
  have hpath : ∀ ω, Continuous fun u : ℝ =>
      (1 - X (Real.toNNReal u) ω) * p (X (Real.toNNReal u) ω) := fun ω =>
    hgc.comp ((hX.2.1 ω).comp continuous_real_toNNReal)
  have hid := fun n : ℕ => occupation_identity hX hp (le_self_add : s ≤ s + (n : ℝ≥0))
  have hzero : ∀ᵐ ω ∂μ, ∀ r : ℝ, (fixationTime X ω : ℝ) ≤ r →
      (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω) = 0 := by
    filter_upwards [hpaths] with ω hω r hr
    rw [(hω _).2 (real_le_of_toNNReal hr)]
    ring
  have hlate : ∀ᵐ ω ∂μ, ∀ t : ℝ, max (s : ℝ) (fixationTime X ω) ≤ t →
      (∫ r in (s : ℝ)..t, (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) =
        ∫ r in (s : ℝ)..max (s : ℝ) (fixationTime X ω),
          (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω) := by
    filter_upwards [hzero] with ω hω t ht
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hpath ω).intervalIntegrable (s : ℝ) (max (s : ℝ) (fixationTime X ω)))
      ((hpath ω).intervalIntegrable (max (s : ℝ) (fixationTime X ω)) t)]
    have h0 : (∫ r in max (s : ℝ) (fixationTime X ω)..t,
        (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) = 0 := by
      have hc : EqOn (fun r => (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω))
          (fun _ => (0 : ℝ)) (uIcc (max (s : ℝ) (fixationTime X ω)) t) := fun r hr => by
        rw [uIcc_of_le ht] at hr
        exact hω r ((le_max_right _ _).trans hr.1)
      rw [intervalIntegral.integral_congr hc]
      simp
    rw [h0, add_zero]
  have hcoe : ∀ n : ℕ, ((s + (n : ℝ≥0) : ℝ≥0) : ℝ) = (s : ℝ) + n := fun n => by push_cast; rfl
  have hFG : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      0 ≤ (∫ r in (s : ℝ)..((s + (n : ℝ≥0) : ℝ≥0) : ℝ),
        (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) ∧
      (∫ r in (s : ℝ)..((s + (n : ℝ≥0) : ℝ≥0) : ℝ),
        (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) ≤
      ∫ r in (s : ℝ)..max (s : ℝ) (fixationTime X ω),
        (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω) := by
    filter_upwards [hlate] with ω hω n
    rw [hcoe]
    have hsn : (s : ℝ) ≤ s + n := le_add_of_nonneg_right n.cast_nonneg
    refine ⟨intervalIntegral.integral_nonneg hsn fun r _ => hg0 r ω, ?_⟩
    rcases le_total ((s : ℝ) + n) (max (s : ℝ) (fixationTime X ω)) with hle | hle
    · exact intervalIntegral.integral_mono_interval le_rfl hsn hle
        (ae_of_all _ fun r => hg0 r ω) ((hpath ω).intervalIntegrable _ _)
    · exact (hω _ hle).le
  have hFlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      ∫ r in (s : ℝ)..((s + (n : ℝ≥0) : ℝ≥0) : ℝ),
        (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) atTop
      (𝓝 (∫ r in (s : ℝ)..max (s : ℝ) (fixationTime X ω),
        (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω))) := by
    filter_upwards [hlate] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈max (s : ℝ) (fixationTime X ω)⌉₊] with n hn
    rw [hcoe]
    refine (hω _ ?_).symm
    have h1 : max (s : ℝ) (fixationTime X ω) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    linarith [NNReal.coe_nonneg s]
  have hGm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hid n).1.aestronglyMeasurable)
    hFlim
  have hGi : Integrable (fun ω => ∫ r in (s : ℝ)..max (s : ℝ) (fixationTime X ω),
      (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) μ := by
    refine (hT.const_mul B).mono' hGm (ae_of_all _ fun ω => ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hB _ (hX.1 _ ω)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB0
    rw [abs_of_nonneg (sub_nonneg.2 (le_max_left _ _))]
    rcases le_total (s : ℝ) (fixationTime X ω) with hle | hle
    · rw [max_eq_right hle]
      linarith [NNReal.coe_nonneg s]
    · rw [max_eq_left hle, sub_self]
      exact NNReal.coe_nonneg _
  have hEF := tendsto_integral_of_dominated_convergence _ (fun n => (hid n).1.aestronglyMeasurable)
    hGi.norm (fun n => by
      filter_upwards [hFG] with ω hω
      rw [Real.norm_of_nonneg (hω n).1, Real.norm_of_nonneg ((hω n).1.trans (hω n).2)]
      exact (hω n).2) hFlim
  have hP0 : ∀ x ∈ Icc (0 : ℝ) 1, ‖potential α h p x‖ ≤ potential α h p 0 := fun x hx => by
    rw [Real.norm_of_nonneg (potential_nonneg α h hp hp0 hx)]
    exact potential_le_zero α h hp hp0 hx
  have hEP : Tendsto (fun n : ℕ => ∫ ω, potential α h p (X (s + (n : ℝ≥0)) ω) ∂μ) atTop
      (𝓝 0) := by
    have key := tendsto_integral_of_dominated_convergence (fun _ => potential α h p 0)
      (fun n => (integrable_solution_comp hX (contDiff_potential α h hp).continuous
        (s + (n : ℝ≥0))).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => hP0 _ (hX.1 _ ω)) (f := fun _ => (0 : ℝ)) (by
        filter_upwards [hpaths] with ω hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈(fixationTime X ω : ℝ)⌉₊] with n hn
        have hle : fixationTime X ω ≤ s + (n : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, hcoe]
          have h1 : (fixationTime X ω : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
          linarith [NNReal.coe_nonneg s]
        rw [(hω _).2 hle, potential_one])
    simpa using key
  refine ⟨hGi, tendsto_nhds_unique hEF ?_⟩
  have heq : ∀ n : ℕ, (∫ ω, (∫ r in (s : ℝ)..((s + (n : ℝ≥0) : ℝ≥0) : ℝ),
      (1 - X (Real.toNNReal r) ω) * p (X (Real.toNNReal r) ω)) ∂μ) =
      (∫ ω, potential α h p (X s ω) ∂μ) - ∫ ω, potential α h p (X (s + (n : ℝ≥0)) ω) ∂μ :=
    fun n => (hid n).2
  simp_rw [heq]
  simpa using (tendsto_const_nhds (x := ∫ ω, potential α h p (X s ω) ∂μ)).sub hEP

/-- The remaining time after `s` has mean `E[U(X_s)]`. -/
private lemma tail_mean
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hpaths : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, X s ω = 1 ↔ fixationTime X ω ≤ s)
    (hT : Integrable (fun ω => (fixationTime X ω : ℝ)) μ) (s : ℝ≥0) :
    ∫ ω, (max (s : ℝ) (fixationTime X ω) - s) ∂μ =
      ∫ ω, meanPotential α h (X s ω) ∂μ := by
  have hG := fun n : ℕ => occupation_tail hX hpaths hT (contDiff_occPoly n)
    (fun x hx => occPoly_nonneg n hx.1) s
  have hL : Tendsto (fun n : ℕ => ∫ ω, (∫ r in (s : ℝ)..max (s : ℝ) (fixationTime X ω),
      (1 - X (Real.toNNReal r) ω) * occPoly n (X (Real.toNNReal r) ω)) ∂μ) atTop
      (𝓝 (∫ ω, (max (s : ℝ) (fixationTime X ω) - s) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (fixationTime X ω : ℝ))
      (fun n => (hG n).1.aestronglyMeasurable) hT (fun n => ae_of_all _ fun ω => ?_) ?_
    · simp_rw [occPoly_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun r _ => ?_).trans ?_
      · rw [Real.norm_of_nonneg (occRate_mem n (hX.1 _ ω)).1]
        exact (occRate_mem n (hX.1 _ ω)).2
      rw [one_mul, abs_of_nonneg (sub_nonneg.2 (le_max_left _ _))]
      rcases le_total (s : ℝ) (fixationTime X ω) with hle | hle
      · rw [max_eq_right hle]
        linarith [NNReal.coe_nonneg s]
      · rw [max_eq_left hle, sub_self]
        exact NNReal.coe_nonneg _
    · filter_upwards [hpaths] with ω hω
      simp_rw [occPoly_mul]
      have hc : (max (s : ℝ) (fixationTime X ω) - s) =
          ∫ _ in (s : ℝ)..max (s : ℝ) (fixationTime X ω), (1 : ℝ) := by simp
      rw [hc]
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      · exact Eventually.of_forall fun n => (continuous_const.sub
          ((((hX.2.1 ω).comp continuous_real_toNNReal)).pow _)).aestronglyMeasurable
      · refine Eventually.of_forall fun n => ae_of_all _ fun r _ => ?_
        rw [Real.norm_of_nonneg (occRate_mem n (hX.1 _ ω)).1]
        exact (occRate_mem n (hX.1 _ ω)).2
      · exact intervalIntegrable_const
      · have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ max (s : ℝ) (fixationTime X ω) := by
          rw [ae_iff]
          simp
        filter_upwards [hne] with r hr hrI
        rw [uIoc_of_le (le_max_left _ _)] at hrI
        have hrT : r < fixationTime X ω := by
          rcases lt_max_iff.1 (lt_of_le_of_ne hrI.2 hr) with h1 | h1
          · exact absurd h1 (not_lt.2 hrI.1.le)
          · exact h1
        have hX1 : X (Real.toNNReal r) ω ≠ 1 := by
          intro h1
          have h2 := (hω _).1 h1
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _
            ((NNReal.coe_nonneg s).trans hrI.1.le)] at h2
          linarith
        exact tendsto_occRate ⟨(hX.1 _ ω).1, lt_of_le_of_ne (hX.1 _ ω).2 hX1⟩
  have hR : Tendsto (fun n : ℕ => ∫ ω, potential α h (occPoly n) (X s ω) ∂μ) atTop
      (𝓝 (∫ ω, meanPotential α h (X s ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => sweepMeanTime α h)
      (fun n => (integrable_solution_comp hX (contDiff_occPot α h n).continuous
        s).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun ω => by
        change ‖occPot α h n (X s ω)‖ ≤ _
        rw [Real.norm_of_nonneg (occPot_mem α h n (hX.1 s ω)).1]
        exact (occPot_mem α h n (hX.1 s ω)).2)
      (ae_of_all _ fun ω => tendsto_occPot α h (hX.1 s ω))
  exact tendsto_nhds_unique (hL.congr fun n => (hG n).2) hR

/-- The occupation integral of the mean potential until fixation. -/
private lemma occupation_meanPotential
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hpaths : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, X s ω = 1 ↔ fixationTime X ω ≤ s)
    (hT : Integrable (fun ω => (fixationTime X ω : ℝ)) μ) :
    Integrable (fun ω => ∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
        meanPotential α h (X (Real.toNNReal r) ω)) μ ∧
      ∫ ω, (∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
          meanPotential α h (X (Real.toNNReal r) ω)) ∂μ =
        ∫ x in (0 : ℝ)..1, greenDensity α h x * meanPotential α h x := by
  have hG := fun n : ℕ => occupation_tail hX hpaths hT (contDiff_secondWeight α h n)
    (fun x hx => secondWeight_nonneg α h n hx) 0
  simp only [NNReal.coe_zero, max_eq_right (NNReal.coe_nonneg _)] at hG
  have hstart : ∀ n : ℕ, (∫ ω, potential α h (secondWeight α h n) (X 0 ω) ∂μ) =
      potential α h (secondWeight α h n) 0 := fun n => by
    rw [integral_congr_ae (hX0.mono fun ω hω =>
      congrArg (potential α h (secondWeight α h n)) hω)]
    simp
  have hpw : ∀ ω, Tendsto (fun n : ℕ => ∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
      (1 - X (Real.toNNReal r) ω) * secondWeight α h n (X (Real.toNNReal r) ω)) atTop
      (𝓝 (∫ r in (0 : ℝ)..(fixationTime X ω : ℝ), meanPotential α h (X (Real.toNNReal r) ω))) := by
    intro ω
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => sweepMeanTime α h)
    · exact Eventually.of_forall fun n => (((continuous_const.sub continuous_id).mul
        (contDiff_secondWeight α h n).continuous).comp
          ((hX.2.1 ω).comp continuous_real_toNNReal)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ae_of_all _ fun r _ => ?_
      rw [Real.norm_of_nonneg (secondRate_mem α h n (hX.1 _ ω)).1]
      exact (secondRate_mem α h n (hX.1 _ ω)).2
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun r _ => tendsto_secondRate α h (hX.1 _ ω)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hG n).1.aestronglyMeasurable)
    (ae_of_all _ hpw)
  have hint : Integrable (fun ω => ∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
      meanPotential α h (X (Real.toNNReal r) ω)) μ := by
    refine (hT.const_mul (sweepMeanTime α h)).mono' hm (ae_of_all _ fun ω => ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := sweepMeanTime α h)
      fun r _ => ?_).trans ?_
    · rw [Real.norm_of_nonneg (meanPotential_mem α h (hX.1 _ ω)).1]
      exact (meanPotential_mem α h (hX.1 _ ω)).2
    · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
  have hL := tendsto_integral_of_dominated_convergence
    (fun ω => sweepMeanTime α h * (fixationTime X ω : ℝ))
    (fun n => (hG n).1.aestronglyMeasurable) (hT.const_mul _)
    (fun n => ae_of_all _ fun ω => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := sweepMeanTime α h)
        fun r _ => ?_).trans ?_
      · rw [Real.norm_of_nonneg (secondRate_mem α h n (hX.1 _ ω)).1]
        exact (secondRate_mem α h n (hX.1 _ ω)).2
      · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)])
    (ae_of_all _ hpw)
  refine ⟨hint, tendsto_nhds_unique hL ?_⟩
  exact (tendsto_secondPotential_zero α h).congr fun n => ((hG n).2.trans (hstart n)).symm

private lemma lintegral_tail (τ : ℝ) (hτ : 0 ≤ τ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (τ - r) = ENNReal.ofReal (τ ^ 2 / 2) := by
  rw [← Ioc_union_Ioi_eq_Ioi hτ, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h2 : ∫⁻ r in Ioi τ, ENNReal.ofReal (τ - r) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
      (fun r hr => ENNReal.ofReal_of_nonpos (by linarith [mem_Ioi.1 hr]))]
    simp
  have hi : IntegrableOn (fun r => τ - r) (Ioc 0 τ) :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [h2, add_zero, ← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => sub_nonneg.2 hr.2))]
  congr 1
  rw [← intervalIntegral.integral_of_le hτ]
  have hs : (∫ x in (0 : ℝ)..τ, (τ - x)) = (∫ _ in (0 : ℝ)..τ, τ) - ∫ x in (0 : ℝ)..τ, x :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _)
  rw [hs, integral_id]
  simp
  ring

omit [IsProbabilityMeasure μ] in
private lemma measurable_path_comp
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    Measurable (fun q : Ω × ℝ => X (Real.toNNReal q.2) q.1) := by
  have hu : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => hX.2.1 ω)
      (fun t => ((hX.2.2.1 t).mono (ℱ.le t)).measurable)
  exact hu.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

omit [IsProbabilityMeasure μ] in
private lemma measurable_meanPotential_comp
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    Measurable (fun q : Ω × ℝ => meanPotential α h (X (Real.toNNReal q.2) q.1)) :=
  measurable_of_tendsto_metrizable
    (fun n => (contDiff_occPot α h n).continuous.measurable.comp (measurable_path_comp hX))
    (tendsto_pi_nhds.2 fun _ => tendsto_occPot α h (hX.1 _ _))

omit [IsProbabilityMeasure μ] in
private lemma lintegral_meanPotential_path
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) {ω : Ω}
    (hω : ∀ s : ℝ≥0, X s ω = 1 ↔ fixationTime X ω ≤ s) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (meanPotential α h (X (Real.toNNReal r) ω)) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
        meanPotential α h (X (Real.toNNReal r) ω)) := by
  have hτ := NNReal.coe_nonneg (fixationTime X ω)
  have hm : Measurable fun r : ℝ => meanPotential α h (X (Real.toNNReal r) ω) :=
    (measurable_meanPotential_comp hX).comp (measurable_const.prodMk measurable_id)
  rw [← Ioc_union_Ioi_eq_Ioi hτ, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h2 : ∫⁻ r in Ioi (fixationTime X ω : ℝ),
      ENNReal.ofReal (meanPotential α h (X (Real.toNNReal r) ω)) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun r hr => by
      simp only
      rw [(hω _).2 (real_le_of_toNNReal (le_of_lt hr)), meanPotential_one, ENNReal.ofReal_zero])]
    simp
  have hi : IntegrableOn (fun r => meanPotential α h (X (Real.toNNReal r) ω))
      (Ioc 0 (fixationTime X ω : ℝ)) :=
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (M := sweepMeanTime α h) (ae_of_all _ fun r => by
        rw [Real.norm_of_nonneg (meanPotential_mem α h (hX.1 _ ω)).1]
        exact (meanPotential_mem α h (hX.1 _ ω)).2)
  rw [h2, add_zero, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun r => (meanPotential_mem α h (hX.1 _ ω)).1),
    intervalIntegral.integral_of_le hτ]

/-- `E[T²] = 2 E[∫₀ᵀ U(X_r) dr]`, from `E[(T - r)⁺] = E[U(X_r)]` and Tonelli. -/
private lemma sq_fixationTime
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hpaths : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, X s ω = 1 ↔ fixationTime X ω ≤ s)
    (hT : Integrable (fun ω => (fixationTime X ω : ℝ)) μ)
    (hU : Integrable (fun ω => ∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
        meanPotential α h (X (Real.toNNReal r) ω)) μ) :
    Integrable (fun ω => (fixationTime X ω : ℝ) ^ 2) μ ∧
      ∫ ω, (fixationTime X ω : ℝ) ^ 2 ∂μ =
        2 * ∫ ω, (∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
          meanPotential α h (X (Real.toNNReal r) ω)) ∂μ := by
  have hUm := measurable_meanPotential_comp hX
  have hτm : AEStronglyMeasurable (fun ω => (fixationTime X ω : ℝ)) μ := hT.aestronglyMeasurable
  have hUnn : ∀ q : Ω × ℝ, 0 ≤ meanPotential α h (X (Real.toNNReal q.2) q.1) :=
    fun q => (meanPotential_mem α h (hX.1 _ _)).1
  have hA : ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (meanPotential α h (X (Real.toNNReal r) ω))) ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω,
        ENNReal.ofReal (meanPotential α h (X (Real.toNNReal r) ω)) ∂μ :=
    lintegral_lintegral_swap hUm.ennreal_ofReal.aemeasurable
  have hB : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω,
      ENNReal.ofReal (meanPotential α h (X (Real.toNNReal r) ω)) ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal ((fixationTime X ω : ℝ) - r) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    have hmax : Integrable (fun ω => max r (fixationTime X ω : ℝ) - r) μ :=
      ((integrable_const r).sup hT).sub (integrable_const r)
    have hUi : Integrable (fun ω => meanPotential α h (X (Real.toNNReal r) ω)) μ :=
      Integrable.of_bound (hUm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (sweepMeanTime α h) (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (meanPotential_mem α h (hX.1 _ ω)).1]
          exact (meanPotential_mem α h (hX.1 _ ω)).2)
    have key := tail_mean hX hpaths hT (Real.toNNReal r)
    rw [Real.coe_toNNReal _ hr0] at key
    rw [← ofReal_integral_eq_lintegral_ofReal hUi
      (ae_of_all _ fun ω => (meanPotential_mem α h (hX.1 _ _)).1), ← key,
      ofReal_integral_eq_lintegral_ofReal hmax
        (ae_of_all _ fun ω => sub_nonneg.2 (le_max_left _ _))]
    refine lintegral_congr fun ω => ?_
    rcases le_total r (fixationTime X ω : ℝ) with hle | hle
    · rw [max_eq_right hle]
    · rw [max_eq_left hle, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (by linarith)]
  have hC : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal ((fixationTime X ω : ℝ) - r) ∂μ =
      ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((fixationTime X ω : ℝ) - r)) ∂μ :=
    (lintegral_lintegral_swap
      ((hτm.comp_fst.aemeasurable.sub measurable_snd.aemeasurable).ennreal_ofReal)).symm
  have hD2 : ∀ᵐ ω ∂μ, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (meanPotential α h (X (Real.toNNReal r) ω)) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
        meanPotential α h (X (Real.toNNReal r) ω)) := by
    filter_upwards [hpaths] with ω hω
    exact lintegral_meanPotential_path hX hω
  have hUnn' : 0 ≤ᵐ[μ] fun ω => ∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
      meanPotential α h (X (Real.toNNReal r) ω) :=
    ae_of_all _ fun ω => intervalIntegral.integral_nonneg (NNReal.coe_nonneg _)
      fun r _ => hUnn (ω, r)
  have hchain : ∫⁻ ω, ENNReal.ofReal ((fixationTime X ω : ℝ) ^ 2 / 2) ∂μ =
      ENNReal.ofReal (∫ ω, (∫ r in (0 : ℝ)..(fixationTime X ω : ℝ),
        meanPotential α h (X (Real.toNNReal r) ω)) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hU hUnn', ← lintegral_congr_ae hD2, hA, hB, hC]
    exact lintegral_congr fun ω => (lintegral_tail _ (NNReal.coe_nonneg _)).symm
  have hsqm : AEStronglyMeasurable (fun ω => (fixationTime X ω : ℝ) ^ 2 / 2) μ :=
    ((hτm.aemeasurable.pow_const 2).div_const 2).aestronglyMeasurable
  have hfin : ∫⁻ ω, ENNReal.ofReal ((fixationTime X ω : ℝ) ^ 2 / 2) ∂μ ≠ ⊤ := by
    rw [hchain]
    exact ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun ω => (fixationTime X ω : ℝ) ^ 2 / 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hsqm (ae_of_all _ fun ω => by positivity)).1 hfin
  have hsq : Integrable (fun ω => (fixationTime X ω : ℝ) ^ 2) μ :=
    (hint2.const_mul 2).congr (ae_of_all _ fun ω => by beta_reduce; ring)
  refine ⟨hsq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun ω => by positivity),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω => by positivity)
      (integral_nonneg_of_ae hUnn'), integral_div] at hchain
  linarith

private lemma variance_fixationTime (ha : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    variance (fun ω => (fixationTime X ω : ℝ)) μ =
      8 * ∫ x in (0 : ℝ)..1, varianceDensity α h x := by
  obtain ⟨hpaths, hT, hET⟩ := fixation_facts ha hh hX hX0
  obtain ⟨hUi, hUE⟩ := occupation_meanPotential hX hX0 hpaths hT
  obtain ⟨hsq, hsqE⟩ := sq_fixationTime hX hpaths hT hUi
  have hmem : MemLp (fun ω => (fixationTime X ω : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq hT.aestronglyMeasurable).2 hsq
  rw [variance_eq_sub hmem]
  have e1 : μ[(fun ω => (fixationTime X ω : ℝ)) ^ 2] = ∫ ω, (fixationTime X ω : ℝ) ^ 2 ∂μ := rfl
  rw [e1, hsqE, hUE, hET]
  linarith [(variance_identity α h).2]

end Solution

/-! ### Elementary estimates on the scale function -/

private lemma density_div (α h x y : ℝ) :
    sweepScaleDensity α h x / sweepScaleDensity α h y =
      exp (-(α * ((x - y) * (2 * h + (1 - 2 * h) * (x + y))))) := by
  rw [sweepScaleDensity, sweepScaleDensity, ← exp_sub]
  congr 1
  ring

private lemma slope_bounds {h s : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 2) :
    2 * min h (1 - h) ≤ 2 * h + (1 - 2 * h) * s ∧ 2 * h + (1 - 2 * h) * s ≤ 2 := by
  have h1 := hs.1
  have h2 := hs.2
  have h3 := hh.1
  have h4 := hh.2
  rcases le_total h (1 - h) with hle | hle
  · rw [min_eq_left hle]
    have hk : 0 ≤ 1 - 2 * h := by linarith
    constructor <;> nlinarith [mul_nonneg hk h1, mul_nonneg hk (sub_nonneg.2 h2)]
  · rw [min_eq_right hle]
    have hk : 0 ≤ 2 * h - 1 := by linarith
    constructor <;> nlinarith [mul_nonneg hk h1, mul_nonneg hk (sub_nonneg.2 h2)]

private lemma density_pos (α h x : ℝ) : 0 < sweepScaleDensity α h x := exp_pos _

private lemma density_ratio_le {α h x y : ℝ} (hα : 0 ≤ α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    sweepScaleDensity α h x ≤
      sweepScaleDensity α h y * exp (-(2 * min h (1 - h) * α * (x - y))) := by
  rw [← div_le_iff₀' (density_pos α h y), density_div, exp_le_exp, neg_le_neg_iff]
  have hb := (slope_bounds hh (s := x + y) ⟨by linarith, by linarith⟩).1
  have hxy : 0 ≤ α * (x - y) := mul_nonneg hα (sub_nonneg.2 hyx)
  nlinarith [mul_le_mul_of_nonneg_left hb hxy]

private lemma density_ratio_ge {α h x y : ℝ} (hα : 0 ≤ α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    sweepScaleDensity α h y * exp (-(2 * α * (x - y))) ≤ sweepScaleDensity α h x := by
  rw [← le_div_iff₀' (density_pos α h y), density_div, exp_le_exp, neg_le_neg_iff]
  have hb := (slope_bounds hh (s := x + y) ⟨by linarith, by linarith⟩).2
  have hxy : 0 ≤ α * (x - y) := mul_nonneg hα (sub_nonneg.2 hyx)
  nlinarith [mul_le_mul_of_nonneg_left hb hxy]

private lemma density_le_one {α h x : ℝ} (hα : 0 ≤ α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : sweepScaleDensity α h x ≤ 1 := by
  have key := density_ratio_le hα hh le_rfl hx.1 hx.2
  rw [density_zero, one_mul] at key
  refine key.trans (exp_le_one_iff.2 ?_)
  have : 0 ≤ min h (1 - h) := le_min hh.1.le (sub_nonneg.2 hh.2.le)
  have : 0 ≤ 2 * min h (1 - h) * α * (x - 0) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two this) hα) hx.1
    simpa using this
  linarith

private lemma integral_exp_neg_le {k a b : ℝ} (hk : 0 < k) :
    ∫ y in a..b, exp (-(k * (y - a))) ≤ 1 / k := by
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun y => -exp (-(k * (y - a))) / k)
      (exp (-(k * (y - a)))) y := by
    intro y _
    have h1 : HasDerivAt (fun y => -(k * (y - a))) (-(k * 1)) y :=
      (((hasDerivAt_id y).sub_const a).const_mul k).neg
    convert (h1.exp.neg).div_const k using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y => exp (-(k * (y - a)))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, neg_zero, exp_zero]
  have := exp_pos (-(k * (b - a)))
  rw [div_sub_div_same, div_le_div_iff_of_pos_right hk]
  linarith

private lemma sub_scale_eq (α h x : ℝ) :
    sweepScale α h 1 - sweepScale α h x = ∫ y in x..1, sweepScaleDensity α h y := by
  simp only [sweepScale]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_sweepScaleDensity α h).intervalIntegrable 0 x)
    ((continuous_sweepScaleDensity α h).intervalIntegrable x 1), add_sub_cancel_left]

/-- The tail `S(1) - S(ξ)` is at most `S'(ξ) / (2 min(h, 1 - h) α)`. -/
private lemma tail_le {α h ξ : ℝ} (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    sweepScale α h 1 - sweepScale α h ξ ≤
      sweepScaleDensity α h ξ / (2 * min h (1 - h) * α) := by
  have hκ : 0 < min h (1 - h) := lt_min hh.1 (sub_pos.2 hh.2)
  have hk : 0 < 2 * min h (1 - h) * α := by positivity
  rw [sub_scale_eq]
  calc (∫ y in ξ..1, sweepScaleDensity α h y)
      ≤ ∫ y in ξ..1, sweepScaleDensity α h ξ *
          exp (-(2 * min h (1 - h) * α * (y - ξ))) := by
        apply intervalIntegral.integral_mono_on hξ.2
          ((continuous_sweepScaleDensity α h).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun y => sweepScaleDensity α h ξ *
            exp (-(2 * min h (1 - h) * α * (y - ξ)))).intervalIntegrable _ _)
        intro y hy
        exact density_ratio_le hα.le hh hξ.1 hy.1 hy.2
    _ = sweepScaleDensity α h ξ * ∫ y in ξ..1, exp (-(2 * min h (1 - h) * α * (y - ξ))) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ sweepScaleDensity α h ξ * (1 / (2 * min h (1 - h) * α)) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_le hk) (density_pos α h ξ).le
    _ = _ := by ring

/-- The tail `S(1) - S(ξ)` is at most `S'(ξ) (1 - ξ)`. -/
private lemma tail_le' {α h ξ : ℝ} (hα : 0 ≤ α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    sweepScale α h 1 - sweepScale α h ξ ≤ sweepScaleDensity α h ξ * (1 - ξ) := by
  have hκ : 0 ≤ min h (1 - h) := le_min hh.1.le (sub_nonneg.2 hh.2.le)
  rw [sub_scale_eq]
  calc (∫ y in ξ..1, sweepScaleDensity α h y) ≤ ∫ _ in ξ..1, sweepScaleDensity α h ξ := by
        apply intervalIntegral.integral_mono_on hξ.2
          ((continuous_sweepScaleDensity α h).intervalIntegrable _ _) intervalIntegrable_const
        intro y hy
        refine (density_ratio_le hα hh hξ.1 hy.1 hy.2).trans ?_
        refine mul_le_of_le_one_right (density_pos α h ξ).le (exp_le_one_iff.2 ?_)
        have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ) hα) (sub_nonneg.2 hy.1)
        linarith
    _ = _ := by simp [intervalIntegral.integral_const, mul_comm]

private lemma scale_le {α h x : ℝ} (hα : 0 ≤ α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : sweepScale α h x ≤ x := by
  calc sweepScale α h x ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on hx.1
          ((continuous_sweepScaleDensity α h).intervalIntegrable _ _) intervalIntegrable_const
        intro y hy
        exact density_le_one hα hh ⟨hy.1, hy.2.trans hx.2⟩
    _ = x := by simp

private lemma scale_nonneg (α h : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sweepScale α h x :=
  intervalIntegral.integral_nonneg hx fun _ _ => (density_pos α h _).le

private lemma scale_le_one_scale (α h : ℝ) {x : ℝ} (hx : x ≤ 1) :
    sweepScale α h x ≤ sweepScale α h 1 :=
  sweepScale_mono α h hx

/-- `c S(v / c) = ∫₀ᵛ S'(w / c) dw`. -/
private lemma mul_scale_div (α h c v : ℝ) (hc : c ≠ 0) :
    c * sweepScale α h (v / c) = ∫ w in (0 : ℝ)..v, sweepScaleDensity α h (w / c) := by
  rw [intervalIntegral.integral_comp_div _ hc, zero_div, smul_eq_mul]
  rfl

/-! ### Dominated convergence on growing intervals -/

private lemma tendsto_integral_growing {F : ℝ → ℝ → ℝ} {f bound L : ℝ → ℝ} {a : ℝ}
    (hL : Tendsto L atTop atTop)
    (hmeas : ∀ᶠ α in atTop, AEStronglyMeasurable (F α) (volume.restrict (Ioo a (L α))))
    (hbi : IntegrableOn bound (Ioi a))
    (hbound : ∀ᶠ α in atTop, ∀ w ∈ Ioo a (L α), ‖F α w‖ ≤ bound w)
    (hb0 : ∀ w ∈ Ioi a, 0 ≤ bound w)
    (hlim : ∀ w ∈ Ioi a, Tendsto (fun α => F α w) atTop (𝓝 (f w))) :
    Tendsto (fun α => ∫ w in a..L α, F α w) atTop (𝓝 (∫ w in Ioi a, f w)) ∧
      IntegrableOn f (Ioi a) := by
  have heq : ∀ᶠ α in atTop, (∫ w in a..L α, F α w) =
      ∫ w in Ioi a, (Iio (L α)).indicator (F α) w := by
    filter_upwards [hL.eventually_ge_atTop a] with α hα
    rw [intervalIntegral.integral_of_le hα, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  have hm : ∀ᶠ α in atTop, AEStronglyMeasurable ((Iio (L α)).indicator (F α))
      (volume.restrict (Ioi a)) := by
    filter_upwards [hmeas] with α hα
    rw [aestronglyMeasurable_indicator_iff measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact hα
  have hb : ∀ᶠ α in atTop, ∀ᵐ w ∂(volume.restrict (Ioi a)),
      ‖(Iio (L α)).indicator (F α) w‖ ≤ bound w := by
    filter_upwards [hbound] with α hα
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun w hw => ?_)
    by_cases hwL : w < L α
    · rw [indicator_of_mem (show w ∈ Iio (L α) from hwL)]
      exact hα w ⟨hw, hwL⟩
    · rw [indicator_of_notMem (show w ∉ Iio (L α) from hwL), norm_zero]
      exact hb0 w hw
  have hl : ∀ᵐ w ∂(volume.restrict (Ioi a)),
      Tendsto (fun α => (Iio (L α)).indicator (F α) w) atTop (𝓝 (f w)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun w hw => ?_)
    refine (hlim w hw).congr' ?_
    filter_upwards [hL.eventually_gt_atTop w] with α hα
    rw [indicator_of_mem (show w ∈ Iio (L α) from hα)]
  obtain ⟨α₁, hα₁⟩ := eventually_atTop.1 (hm.and hb)
  have hs : Tendsto (fun n : ℕ => max α₁ (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) tendsto_natCast_atTop_atTop
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi a)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ => (hα₁ (max α₁ n) (le_max_left _ _)).1)
      (hl.mono fun w hw => by have h' := hw.comp hs; exact h')
  have hall : ∀ᵐ w ∂(volume.restrict (Ioi a)), ∀ n : ℕ,
      ‖(Iio (L (max α₁ n))).indicator (F (max α₁ n)) w‖ ≤ bound w :=
    ae_all_iff.2 fun n => (hα₁ (max α₁ n) (le_max_left _ _)).2
  refine ⟨Tendsto.congr' (EventuallyEq.symm heq)
    (tendsto_integral_filter_of_dominated_convergence bound hm hb hbi hl),
    Integrable.mono' hbi hfm ?_⟩
  filter_upwards [hl, hall] with w hw hwb
  have h' := (hw.comp hs).norm
  exact le_of_tendsto' h' hwb

/-! ### Limits of the scale function near the origin -/

private lemma integral_exp_neg_interval (v : ℝ) :
    ∫ w in (0 : ℝ)..v, exp (-w) = 1 - exp (-v) := by
  have hd : ∀ w ∈ uIcc (0 : ℝ) v, HasDerivAt (fun w => -exp (-w)) (exp (-w)) w := fun w _ => by
    simpa using ((hasDerivAt_neg w).exp).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun w : ℝ => exp (-w)).intervalIntegrable _ _)]
  simp
  ring

private lemma density_scaled {α h : ℝ} (hh : h ≠ 0) (hα : α ≠ 0) (w : ℝ) :
    sweepScaleDensity α h (w / (2 * h * α)) =
      exp (-(w + (1 - 2 * h) * w ^ 2 / (4 * h ^ 2) * α⁻¹)) := by
  rw [sweepScaleDensity]
  congr 1
  field_simp
  ring

private lemma tendsto_density_scaled {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    Tendsto (fun α => sweepScaleDensity α h (w / (2 * h * α))) atTop (𝓝 (exp (-w))) := by
  have hc : Tendsto (fun α : ℝ => exp (-(w + (1 - 2 * h) * w ^ 2 / (4 * h ^ 2) * α⁻¹))) atTop
      (𝓝 (exp (-(w + (1 - 2 * h) * w ^ 2 / (4 * h ^ 2) * 0)))) :=
    ((continuous_exp.comp (by fun_prop : Continuous fun t : ℝ =>
      -(w + (1 - 2 * h) * w ^ 2 / (4 * h ^ 2) * t))).tendsto 0).comp tendsto_inv_atTop_zero
  simp only [mul_zero, add_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [density_scaled hh.1.ne' hα.ne']

/-- `c S(v / c) → 1 - e^{-v}` for `c = 2 h α`. -/
private lemma tendsto_mul_scale_scaled {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun α => 2 * h * α * sweepScale α h (v / (2 * h * α))) atTop
      (𝓝 (1 - exp (-v))) := by
  rw [← integral_exp_neg_interval]
  have heq : ∀ᶠ α in atTop, 2 * h * α * sweepScale α h (v / (2 * h * α)) =
      ∫ w in (0 : ℝ)..v, sweepScaleDensity α h (w / (2 * h * α)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact mul_scale_div α h _ v (by have := hh.1; positivity)
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun α => ((continuous_sweepScaleDensity α h).comp
      (continuous_id.div_const _)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (v / (2 * h)), eventually_gt_atTop (0 : ℝ)]
      with α hα hα0
    refine ae_of_all _ fun w hw => ?_
    rw [uIoc_of_le hv] at hw
    have hc : 0 < 2 * h * α := by have := hh.1; positivity
    have hw1 : w / (2 * h * α) ≤ 1 := by
      rw [div_le_one hc]
      have := (div_le_iff₀ (by have := hh.1; positivity : (0 : ℝ) < 2 * h)).1 hα
      nlinarith [hw.2]
    rw [Real.norm_of_nonneg (density_pos _ _ _).le]
    exact density_le_one hα0.le hh ⟨div_nonneg hw.1.le hc.le, hw1⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun w _ => tendsto_density_scaled hh w

/-- `c S(1) → 1` for `c = 2 h α`. -/
private lemma tendsto_mul_scale_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun α => 2 * h * α * sweepScale α h 1) atTop (𝓝 1) := by
  have hκ : 0 < min h (1 - h) := lt_min hh.1 (sub_pos.2 hh.2)
  have hlam : 0 < min h (1 - h) / h := div_pos hκ hh.1
  suffices key : Tendsto (fun α => 2 * h * α * sweepScale α h 1) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), exp (-x))) by
    rwa [integral_exp_neg_Ioi_zero] at key
  have heq : ∀ᶠ α in atTop, 2 * h * α * sweepScale α h 1 =
      ∫ w in (0 : ℝ)..2 * h * α, sweepScaleDensity α h (w / (2 * h * α)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have hc : 2 * h * α ≠ 0 := by have := hh.1; positivity
    rw [← mul_scale_div α h _ _ hc, div_self hc]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  refine (tendsto_integral_growing (bound := fun w => exp (-(min h (1 - h) / h) * w))
    (F := fun α w => sweepScaleDensity α h (w / (2 * h * α))) (L := fun α => 2 * h * α)
    (tendsto_id.const_mul_atTop (by have := hh.1; positivity))
    (Eventually.of_forall fun α => ((continuous_sweepScaleDensity α h).comp
      (continuous_id.div_const _)).aestronglyMeasurable)
    (exp_neg_integrableOn_Ioi 0 hlam) ?_ (fun w _ => (exp_pos _).le)
    (fun w _ => tendsto_density_scaled hh w)).1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα w hw
  have hc : 0 < 2 * h * α := by have := hh.1; positivity
  have hw1 : w / (2 * h * α) ≤ 1 := (div_le_one hc).2 hw.2.le
  rw [Real.norm_of_nonneg (density_pos _ _ _).le]
  refine (density_ratio_le hα.le hh le_rfl (div_nonneg hw.1.le hc.le) hw1).trans (le_of_eq ?_)
  rw [density_zero, one_mul]
  congr 1
  field_simp
  ring

/-! ### The variance integrand -/

private noncomputable def varianceInner (α h η : ℝ) : ℝ :=
  sweepScale α h η ^ 2 / (η * (1 - η) * sweepScaleDensity α h η)

private lemma varianceInner_eq (α h η : ℝ) :
    varianceInner α h η =
      η * scaleAverage α h η ^ 2 / ((1 - η) * sweepScaleDensity α h η) := by
  rw [varianceInner, sweepScale_eq_mul]
  have hd := (density_pos α h η).ne'
  rcases eq_or_ne η 0 with rfl | h0
  · simp
  rcases eq_or_ne η 1 with rfl | h1
  · simp
  have h1' : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  field_simp

private lemma continuousOn_varianceInner (α h : ℝ) :
    ContinuousOn (varianceInner α h) (Iio 1) := by
  have he : varianceInner α h = fun η =>
      η * scaleAverage α h η ^ 2 / ((1 - η) * sweepScaleDensity α h η) :=
    funext (varianceInner_eq α h)
  rw [he]
  exact (continuous_id.mul ((contDiff_scaleAverage α h (n := 1)).continuous.pow 2)).continuousOn.div
    ((continuous_const.sub continuous_id).mul (continuous_sweepScaleDensity α h)).continuousOn
    fun η hη => mul_ne_zero (sub_ne_zero.2 (ne_of_gt hη)) (density_pos α h η).ne'

private lemma varianceDensity_eq (α h ξ : ℝ) :
    varianceDensity α h ξ =
      (sweepScale α h 1 - sweepScale α h ξ) ^ 2 /
          (sweepScale α h 1 ^ 2 * (ξ * (1 - ξ)) * sweepScaleDensity α h ξ) *
        ∫ η in (0 : ℝ)..ξ, varianceInner α h η := rfl

private lemma continuousOn_varianceDensity (α h : ℝ) :
    ContinuousOn (varianceDensity α h) (Ioo 0 1) := by
  have hB := continuousOn_varianceInner α h
  have hP : ContinuousOn (fun ξ => ∫ η in (0 : ℝ)..ξ, varianceInner α h η) (Ioo 0 1) := by
    intro ξ hξ
    have hint : IntervalIntegrable (varianceInner α h) volume 0 ξ :=
      (hB.mono fun η hη => by
        rw [uIcc_of_le hξ.1.le] at hη
        exact hη.2.trans_lt hξ.2).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (hB.stronglyMeasurableAtFilter isOpen_Iio ξ hξ.2)
      (hB.continuousAt (Iio_mem_nhds hξ.2))).continuousAt.continuousWithinAt
  have hS : Continuous (sweepScale α h) := by
    unfold sweepScale
    exact intervalIntegral.continuous_primitive
      (fun a b => (continuous_sweepScaleDensity α h).intervalIntegrable a b) 0
  have hA : ContinuousOn (fun ξ => (sweepScale α h 1 - sweepScale α h ξ) ^ 2 /
      (sweepScale α h 1 ^ 2 * (ξ * (1 - ξ)) * sweepScaleDensity α h ξ)) (Ioo 0 1) := by
    refine ((continuous_const.sub hS).pow 2).continuousOn.div
      ((continuous_const.mul (continuous_id.mul (continuous_const.sub continuous_id))).mul
        (continuous_sweepScaleDensity α h)).continuousOn fun ξ hξ => ?_
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sweepScale_pos α h one_pos).ne')
      (mul_ne_zero hξ.1.ne' (sub_ne_zero.2 (ne_of_gt hξ.2)))) (density_pos α h ξ).ne'
  exact (hA.mul hP).congr fun ξ _ => varianceDensity_eq α h ξ

private lemma div_aux (X v Y c : ℝ) : X / (v / c * Y) = c * X / (v * Y) := by
  rw [div_mul_eq_mul_div, div_div_eq_mul_div]
  ring

/-! ### The boundary layer at the origin -/

private noncomputable def nearA (α h u : ℝ) : ℝ :=
  (sweepScale α h 1 - sweepScale α h (u / (2 * h * α))) ^ 2 /
    (sweepScale α h 1 ^ 2 * (u * (1 - u / (2 * h * α))) *
      sweepScaleDensity α h (u / (2 * h * α)))

private noncomputable def nearB (α h v : ℝ) : ℝ :=
  (2 * h * α * sweepScale α h (v / (2 * h * α))) ^ 2 /
    (v * (1 - v / (2 * h * α)) * sweepScaleDensity α h (v / (2 * h * α)))

private lemma near_eq {α h : ℝ} (hc : 2 * h * α ≠ 0) (u : ℝ) :
    2 * h * α * varianceDensity α h (u / (2 * h * α)) =
      nearA α h u * ∫ v in (0 : ℝ)..u, nearB α h v := by
  set c := 2 * h * α with hcdef
  have hB : ∀ v, nearB α h v = c * varianceInner α h (v / c) := by
    intro v
    rw [nearB, varianceInner, ← hcdef,
      show v / c * (1 - v / c) * sweepScaleDensity α h (v / c) =
        v / c * ((1 - v / c) * sweepScaleDensity α h (v / c)) by ring, div_aux _ _ _ _]
    ring
  have hP : (∫ v in (0 : ℝ)..u, nearB α h v) =
      c ^ 2 * ∫ η in (0 : ℝ)..u / c, varianceInner α h η := by
    simp_rw [hB]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hc, zero_div,
      smul_eq_mul]
    ring
  have hA : (sweepScale α h 1 - sweepScale α h (u / c)) ^ 2 /
      (sweepScale α h 1 ^ 2 * (u / c * (1 - u / c)) * sweepScaleDensity α h (u / c)) =
      c * nearA α h u := by
    rw [nearA, ← hcdef,
      show sweepScale α h 1 ^ 2 * (u / c * (1 - u / c)) * sweepScaleDensity α h (u / c) =
        u / c * (sweepScale α h 1 ^ 2 * (1 - u / c) * sweepScaleDensity α h (u / c)) by ring,
      div_aux _ _ _ _,
      show sweepScale α h 1 ^ 2 * (u * (1 - u / c)) * sweepScaleDensity α h (u / c) =
        u * (sweepScale α h 1 ^ 2 * (1 - u / c) * sweepScaleDensity α h (u / c)) by ring]
    ring
  rw [varianceDensity_eq, hA, hP]
  field_simp

private lemma tendsto_div_scaled {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    Tendsto (fun α => u / (2 * h * α)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by have := hh.1; positivity))

private lemma tendsto_nearA {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun α => nearA α h u) atTop (𝓝 (exp (-u) / u)) := by
  have hq := (tendsto_mul_scale_scaled hh hu.le).div (tendsto_mul_scale_one hh) one_ne_zero
  have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).pow 2
  have hden := ((tendsto_const_nhds (x := u)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_div_scaled hh u))).mul (tendsto_density_scaled hh u)
  have hlim := hnum.div hden (by simp [hu.ne', (exp_pos _).ne'])
  have hval : (1 - (1 - exp (-u)) / 1) ^ 2 / (u * (1 - 0) * exp (-u)) = exp (-u) / u := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hc : 2 * h * α ≠ 0 := by have := hh.1; positivity
  have hS := (sweepScale_pos α h one_pos).ne'
  have hh0 : h ≠ 0 := hh.1.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have e1 : 1 - 2 * h * α * sweepScale α h (u / (2 * h * α)) / (2 * h * α * sweepScale α h 1) =
      (sweepScale α h 1 - sweepScale α h (u / (2 * h * α))) / sweepScale α h 1 := by
    field_simp
  simp only [Pi.div_apply]
  rw [e1, div_pow, div_div, nearA]
  ring

private lemma tendsto_nearB {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun α => nearB α h v) atTop (𝓝 ((1 - exp (-v)) ^ 2 / (v * exp (-v)))) := by
  have hnum := (tendsto_mul_scale_scaled hh hv.le).pow 2
  have hden := ((tendsto_const_nhds (x := v)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_div_scaled hh v))).mul (tendsto_density_scaled hh v)
  have hlim := hnum.div hden (by simp [hv.ne', (exp_pos _).ne'])
  simp only [sub_zero, mul_one] at hlim
  exact hlim

private noncomputable def nearLimitInner (v : ℝ) : ℝ := (1 - exp (-v)) ^ 2 / (v * exp (-v))

/-- `nearB α h v ≤ 2 v e^{v / h}` once `2 h α ≥ 2 v`. -/
private lemma nearB_le {α h v : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hα : 0 < α) (hv : 0 < v)
    (hvc : 2 * v ≤ 2 * h * α) : nearB α h v ≤ 2 * v * exp (v / h) := by
  have hc : 0 < 2 * h * α := by have := hh.1; positivity
  have hh0 : h ≠ 0 := hh.1.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hx0 : 0 ≤ v / (2 * h * α) := div_nonneg hv.le hc.le
  have hx1 : v / (2 * h * α) ≤ 1 / 2 := by
    rw [div_le_iff₀ hc]
    linarith
  have hS0 := scale_nonneg α h hx0
  have hS1 := scale_le hα.le hh ⟨hx0, by linarith⟩
  have hnum : (2 * h * α * sweepScale α h (v / (2 * h * α))) ^ 2 ≤ v ^ 2 := by
    have : 2 * h * α * sweepScale α h (v / (2 * h * α)) ≤ v := by
      calc 2 * h * α * sweepScale α h (v / (2 * h * α)) ≤ 2 * h * α * (v / (2 * h * α)) :=
            mul_le_mul_of_nonneg_left hS1 hc.le
        _ = v := by field_simp
    exact pow_le_pow_left₀ (mul_nonneg hc.le hS0) this 2
  have hdens := density_ratio_ge hα.le hh le_rfl hx0 (by linarith)
  rw [density_zero, one_mul, sub_zero] at hdens
  have he : exp (-(2 * α * (v / (2 * h * α)))) = exp (-(v / h)) := by
    congr 1
    field_simp
  rw [he] at hdens
  have hden : v * (1 / 2) * exp (-(v / h)) ≤
      v * (1 - v / (2 * h * α)) * sweepScaleDensity α h (v / (2 * h * α)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hv.le) hdens (exp_pos _).le
    exact mul_nonneg hv.le (by linarith)
  calc nearB α h v ≤ v ^ 2 / (v * (1 / 2) * exp (-(v / h))) :=
        div_le_div₀ (sq_nonneg _) hnum (by positivity) hden
    _ = 2 * v * exp (v / h) := by
        rw [exp_neg]
        field_simp

private lemma tendsto_integral_nearB {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun α => ∫ v in (0 : ℝ)..u, nearB α h v) atTop
      (𝓝 (∫ v in (0 : ℝ)..u, nearLimitInner v)) := by
  have hev : ∀ᶠ α in atTop, 0 < α ∧ 2 * u ≤ 2 * h * α := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (u / h)] with α hα hαu
    refine ⟨hα, ?_⟩
    have := (div_le_iff₀ hh.1).1 hαu
    linarith
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * u * exp (u / h))
  · filter_upwards [hev] with α ⟨hα, hαu⟩
    have hc : 0 < 2 * h * α := by have := hh.1; positivity
    have hS : Continuous (sweepScale α h) := by
      unfold sweepScale
      exact intervalIntegral.continuous_primitive
        (fun a b => (continuous_sweepScaleDensity α h).intervalIntegrable a b) 0
    have hcont : ContinuousOn (nearB α h) (Ioo 0 (2 * h * α)) := by
      refine ((continuous_const.mul (hS.comp (continuous_id.div_const _))).pow 2).continuousOn.div
        ((continuous_id.mul (continuous_const.sub (continuous_id.div_const _))).mul
          ((continuous_sweepScaleDensity α h).comp (continuous_id.div_const _))).continuousOn
        fun v hv => ?_
      refine mul_ne_zero (mul_ne_zero hv.1.ne' ?_) (density_pos _ _ _).ne'
      have : v / (2 * h * α) < 1 := (div_lt_one hc).2 hv.2
      linarith
    rw [uIoc_of_le hu.le]
    exact (hcont.mono (show Ioc 0 u ⊆ Ioo 0 (2 * h * α) from
      fun v hv => ⟨hv.1, by linarith [hv.2]⟩)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hev] with α ⟨hα, hαu⟩
    refine ae_of_all _ fun v hv => ?_
    rw [uIoc_of_le hu.le] at hv
    have hc : 0 < 2 * h * α := by have := hh.1; positivity
    have hv1 : v / (2 * h * α) < 1 := (div_lt_one hc).2 (by linarith [hv.2])
    have hnn : 0 ≤ nearB α h v :=
      div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hv.1.le (by linarith))
        (density_pos _ _ _).le)
    rw [Real.norm_of_nonneg hnn]
    refine (nearB_le hh hα hv.1 (by linarith [hv.2])).trans ?_
    have := exp_le_exp.2 (div_le_div_of_nonneg_right hv.2 hh.1.le)
    have := exp_pos (v / h)
    nlinarith [hv.2, hv.1]
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun v hv => ?_
    rw [uIoc_of_le hu.le] at hv
    exact tendsto_nearB hh hv.1

private lemma nearB_eq {α h : ℝ} (hc : 2 * h * α ≠ 0) (v : ℝ) :
    nearB α h v = 2 * h * α * varianceInner α h (v / (2 * h * α)) := by
  rw [nearB, varianceInner,
    show v / (2 * h * α) * (1 - v / (2 * h * α)) * sweepScaleDensity α h (v / (2 * h * α)) =
      v / (2 * h * α) * ((1 - v / (2 * h * α)) * sweepScaleDensity α h (v / (2 * h * α))) by
      ring, div_aux]
  have := hc
  ring

private lemma continuousOn_nearB {α h : ℝ} (hc : 0 < 2 * h * α) :
    ContinuousOn (nearB α h) (Iio (2 * h * α)) := by
  rw [show nearB α h = fun v => 2 * h * α * varianceInner α h (v / (2 * h * α)) from
    funext (nearB_eq hc.ne')]
  refine continuousOn_const.mul ((continuousOn_varianceInner α h).comp
    (continuous_id.div_const _).continuousOn fun v hv => ?_)
  exact (div_lt_one hc).2 hv

private lemma nearB_nonneg {α h v : ℝ} (hc : 0 < 2 * h * α) (hv : v ∈ Ico 0 (2 * h * α)) :
    0 ≤ nearB α h v := by
  rcases hv.1.eq_or_lt with rfl | hv0
  · simp [nearB]
  have : v / (2 * h * α) < 1 := (div_lt_one hc).2 hv.2
  exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hv0.le (by linarith))
    (density_pos _ _ _).le)

private lemma nearA_nonneg {α h u : ℝ} (hc : 0 < 2 * h * α) (hu : u ∈ Ioo 0 (2 * h * α)) :
    0 ≤ nearA α h u := by
  have : u / (2 * h * α) < 1 := (div_lt_one hc).2 hu.2
  exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _)
    (mul_nonneg hu.1.le (by linarith))) (density_pos _ _ _).le)

private lemma integral_exp_neg_le' {k a b : ℝ} (hk : 0 < k) :
    ∫ v in a..b, exp (-(k * (b - v))) ≤ 1 / k := by
  have hd : ∀ v ∈ uIcc a b, HasDerivAt (fun v => exp (-(k * (b - v))) / k)
      (exp (-(k * (b - v)))) v := by
    intro v _
    have h1 : HasDerivAt (fun v => -(k * (b - v))) (-(k * (0 - 1))) v :=
      (((hasDerivAt_const v b).sub (hasDerivAt_id v)).const_mul k).neg
    convert h1.exp.div_const k using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun v => exp (-(k * (b - v)))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, neg_zero, exp_zero]
  have := exp_pos (-(k * (b - a)))
  rw [div_sub_div_same, div_le_div_iff_of_pos_right hk]
  linarith

private lemma near_product_eq {α h u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    nearA α h u * nearB α h v =
      (2 * h * α * (sweepScale α h 1 - sweepScale α h (u / (2 * h * α))) /
          sweepScaleDensity α h (u / (2 * h * α))) ^ 2 *
        (sweepScaleDensity α h (u / (2 * h * α)) / sweepScaleDensity α h (v / (2 * h * α))) *
        (sweepScale α h (v / (2 * h * α)) / sweepScale α h 1) ^ 2 /
        (u * v * ((1 - u / (2 * h * α)) * (1 - v / (2 * h * α)))) := by
  have hS1 := (sweepScale_pos α h one_pos).ne'
  have hDu := (density_pos α h (u / (2 * h * α))).ne'
  have hDv := (density_pos α h (v / (2 * h * α))).ne'
  rw [nearA, nearB]
  field_simp

/-- The product of the two boundary-layer factors at the origin. -/
private lemma near_product_le {α h u v : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hS1 : 1 / 2 ≤ 2 * h * α * sweepScale α h 1) (hv : 0 < v) (hvu : v ≤ u)
    (huc : 2 * u ≤ 2 * h * α) :
    nearA α h u * nearB α h v ≤
      4 * exp (-(min h (1 - h) / h * (u - v))) * min 1 (2 * v) ^ 2 /
        ((min h (1 - h) / h) ^ 2 * (u * v)) := by
  set c := 2 * h * α with hcdef
  set lam := min h (1 - h) / h with hlamdef
  have hc : 0 < c := by have := hh.1; positivity
  have hκ : 0 < min h (1 - h) := lt_min hh.1 (sub_pos.2 hh.2)
  have hlam : 0 < lam := div_pos hκ hh.1
  have hu : 0 < u := hv.trans_le hvu
  have hxu : u / c ≤ 1 / 2 := by rw [div_le_iff₀ hc]; linarith
  have hxv : v / c ≤ u / c := div_le_div_of_nonneg_right hvu hc.le
  have hxv0 : 0 ≤ v / c := div_nonneg hv.le hc.le
  have hxu0 : 0 ≤ u / c := div_nonneg hu.le hc.le
  set S1 := sweepScale α h 1
  set T := S1 - sweepScale α h (u / c) with hTdef
  set Du := sweepScaleDensity α h (u / c)
  set Dv := sweepScaleDensity α h (v / c)
  set Sv := sweepScale α h (v / c)
  have hS1pos : 0 < S1 := sweepScale_pos α h one_pos
  have hDu : 0 < Du := density_pos _ _ _
  have hDv : 0 < Dv := density_pos _ _ _
  have hT0 : 0 ≤ T := sub_nonneg.2 (sweepScale_mono α h (by linarith))
  have hT : T ≤ Du / (2 * min h (1 - h) * α) := tail_le hα hh ⟨hxu0, by linarith⟩
  have hX1 : c * T / Du ≤ 1 / lam := by
    rw [div_le_iff₀ hDu]
    calc c * T ≤ c * (Du / (2 * min h (1 - h) * α)) := mul_le_mul_of_nonneg_left hT hc.le
      _ = 1 / lam * Du := by
        rw [hcdef, hlamdef]
        field_simp
  have hX10 : 0 ≤ c * T / Du := div_nonneg (mul_nonneg hc.le hT0) hDu.le
  have hX2 : Du / Dv ≤ exp (-(lam * (u - v))) := by
    rw [div_le_iff₀ hDv]
    have key := density_ratio_le hα.le hh hxv0 hxv (by linarith)
    have he : 2 * min h (1 - h) * α * (u / c - v / c) = lam * (u - v) := by
      rw [hcdef, hlamdef]
      field_simp
    rw [he] at key
    linarith
  have hX20 : 0 ≤ Du / Dv := div_nonneg hDu.le hDv.le
  have hSv0 : 0 ≤ Sv := scale_nonneg α h hxv0
  have hX3 : Sv / S1 ≤ min 1 (2 * v) := by
    refine le_min ((div_le_one hS1pos).2 (sweepScale_mono α h (by linarith))) ?_
    rw [div_le_iff₀ hS1pos]
    have h1 : Sv ≤ v / c := scale_le hα.le hh ⟨hxv0, by linarith⟩
    have h2 : v / c ≤ 2 * v * S1 := by
      rw [div_le_iff₀ hc]
      nlinarith
    linarith
  have hX30 : 0 ≤ Sv / S1 := div_nonneg hSv0 hS1pos.le
  have hX4 : 1 / 4 ≤ (1 - u / c) * (1 - v / c) := by nlinarith
  have hid : nearA α h u * nearB α h v =
      (c * T / Du) ^ 2 * (Du / Dv) * (Sv / S1) ^ 2 / (u * v * ((1 - u / c) * (1 - v / c))) :=
    near_product_eq hu.ne' hv.ne'
  rw [hid]
  calc (c * T / Du) ^ 2 * (Du / Dv) * (Sv / S1) ^ 2 / (u * v * ((1 - u / c) * (1 - v / c)))
      ≤ (1 / lam) ^ 2 * exp (-(lam * (u - v))) * min 1 (2 * v) ^ 2 / (u * v * (1 / 4)) := by
        gcongr
    _ = _ := by
        field_simp

private noncomputable def nearBound (lam u : ℝ) : ℝ :=
  if u ≤ 1 then 16 / lam ^ 2 else 4 * exp (-(lam / 2) * u) / lam ^ 2 + 8 / (lam ^ 3 * u ^ 2)

private lemma nearBound_nonneg {lam u : ℝ} (hlam : 0 < lam) (hu : 0 < u) :
    0 ≤ nearBound lam u := by
  unfold nearBound
  split_ifs <;> positivity

private lemma integrableOn_nearBound {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (nearBound lam) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · refine ((continuous_const (y := 16 / lam ^ 2)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun u hu => ?_) measurableSet_Ioc
    simp [nearBound, hu.2]
  · have h1 := (exp_neg_integrableOn_Ioi 1 (half_pos hlam)).const_mul (4 / lam ^ 2)
    have h2 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul
      (8 / lam ^ 3)
    refine IntegrableOn.congr_fun (h1.add h2) (fun u hu => ?_) measurableSet_Ioi
    have hu1 : ¬ u ≤ 1 := not_le.2 hu
    have hu0 : 0 < u := one_pos.trans hu
    change 4 / lam ^ 2 * exp (-(lam / 2) * u) + 8 / lam ^ 3 * u ^ (-2 : ℝ) = nearBound lam u
    rw [Real.rpow_neg hu0.le, Real.rpow_two]
    simp only [nearBound, hu1, ite_false]
    field_simp

private lemma near_bound {α h u : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hS1 : 1 / 2 ≤ 2 * h * α * sweepScale α h 1) (hu : u ∈ Ioo 0 (h * α)) :
    ‖2 * h * α * varianceDensity α h (u / (2 * h * α))‖ ≤ nearBound (min h (1 - h) / h) u := by
  set lam := min h (1 - h) / h with hlamdef
  have hκ : 0 < min h (1 - h) := lt_min hh.1 (sub_pos.2 hh.2)
  have hlam : 0 < lam := div_pos hκ hh.1
  have hc : 0 < 2 * h * α := by have := hh.1; positivity
  have hu0 := hu.1
  have hu2 : 2 * u ≤ 2 * h * α := by linarith [hu.2]
  rw [near_eq hc.ne', ← intervalIntegral.integral_const_mul]
  have hGi : ∀ a b, 0 ≤ a → a ≤ u → 0 ≤ b → b ≤ u →
      IntervalIntegrable (fun v => nearA α h u * nearB α h v) volume a b :=
    fun a b _ ha2 _ hb => (((continuousOn_nearB hc).mono fun v hv => by
        rw [mem_Iio]
        rcases le_total a b with hab | hab
        · rw [uIcc_of_le hab] at hv; linarith [hv.2]
        · rw [uIcc_of_ge hab] at hv; linarith [hv.2]).intervalIntegrable).const_mul _
  have hA0 : 0 ≤ nearA α h u := nearA_nonneg hc ⟨hu0, by linarith⟩
  have hG0 : ∀ v ∈ Icc 0 u, 0 ≤ nearA α h u * nearB α h v := fun v hv =>
    mul_nonneg hA0 (nearB_nonneg hc ⟨hv.1, by linarith [hv.2]⟩)
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hu0.le hG0)]
  have hP := fun v (hv : 0 < v) (hvu : v ≤ u) => near_product_le hh hα hS1 hv hvu hu2
  have hzero : nearA α h u * nearB α h 0 = 0 := by simp [nearB]
  unfold nearBound
  split_ifs with hu1
  · calc (∫ v in (0 : ℝ)..u, nearA α h u * nearB α h v) ≤ ∫ _ in (0 : ℝ)..u, 16 / lam ^ 2 := by
          refine intervalIntegral.integral_mono_on hu0.le (hGi 0 u le_rfl hu0.le hu0.le le_rfl)
            intervalIntegrable_const fun v hv => ?_
          rcases hv.1.eq_or_lt with rfl | hv0
          · rw [hzero]; positivity
          refine (hP v hv0 hv.2).trans ?_
          have hm : min 1 (2 * v) ^ 2 ≤ (2 * v) ^ 2 :=
            pow_le_pow_left₀ (le_min zero_le_one (by linarith)) (min_le_right _ _) 2
          have he : exp (-(lam * (u - v))) ≤ 1 :=
            exp_le_one_iff.2 (by nlinarith [hv.2])
          calc 4 * exp (-(lam * (u - v))) * min 1 (2 * v) ^ 2 / (lam ^ 2 * (u * v))
              ≤ 4 * 1 * (2 * v) ^ 2 / (lam ^ 2 * (u * v)) := by gcongr
            _ = 16 / lam ^ 2 * (v / u) := by field_simp; ring
            _ ≤ 16 / lam ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one hu0).2 hv.2) (by positivity)
            _ = 16 / lam ^ 2 := mul_one _
      _ = u * (16 / lam ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ 16 / lam ^ 2 := by
          have : 0 < 16 / lam ^ 2 := by positivity
          nlinarith
  · have hI1 := hGi 0 (u / 2) le_rfl hu0.le (by linarith) (by linarith)
    have hI2 := hGi (u / 2) u (by linarith) (by linarith) hu0.le le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    have h1 : (∫ v in (0 : ℝ)..u / 2, nearA α h u * nearB α h v) ≤
        ∫ _ in (0 : ℝ)..u / 2, 8 * exp (-(lam / 2) * u) / (lam ^ 2 * u) := by
      refine intervalIntegral.integral_mono_on (by linarith) hI1
        intervalIntegrable_const fun v hv => ?_
      rcases hv.1.eq_or_lt with rfl | hv0
      · rw [hzero]; positivity
      refine (hP v hv0 (by linarith [hv.2])).trans ?_
      have hm1 : min 1 (2 * v) ≤ 1 := min_le_left _ _
      have hm2 : min 1 (2 * v) ≤ 2 * v := min_le_right _ _
      have hm0 : 0 ≤ min 1 (2 * v) := le_min zero_le_one (by linarith)
      have hm : min 1 (2 * v) ^ 2 ≤ 2 * v := by nlinarith
      have he : exp (-(lam * (u - v))) ≤ exp (-(lam / 2) * u) :=
        exp_le_exp.2 (by nlinarith [hv.2])
      calc 4 * exp (-(lam * (u - v))) * min 1 (2 * v) ^ 2 / (lam ^ 2 * (u * v))
          ≤ 4 * exp (-(lam / 2) * u) * (2 * v) / (lam ^ 2 * (u * v)) := by gcongr
        _ = 8 * exp (-(lam / 2) * u) / (lam ^ 2 * u) := by field_simp; ring
    have h2 : (∫ v in u / 2..u, nearA α h u * nearB α h v) ≤
        ∫ v in u / 2..u, 8 / (lam ^ 2 * u ^ 2) * exp (-(lam * (u - v))) := by
      refine intervalIntegral.integral_mono_on (by linarith) hI2
        ((by fun_prop : Continuous fun v =>
          8 / (lam ^ 2 * u ^ 2) * exp (-(lam * (u - v)))).intervalIntegrable _ _) fun v hv => ?_
      have hv0 : 0 < v := by linarith [hv.1]
      refine (hP v hv0 hv.2).trans ?_
      have hm : min 1 (2 * v) ^ 2 ≤ 1 :=
        pow_le_one₀ (le_min zero_le_one (by linarith)) (min_le_left _ _)
      have huv : u ^ 2 / 2 ≤ u * v := by nlinarith [hv.1]
      calc 4 * exp (-(lam * (u - v))) * min 1 (2 * v) ^ 2 / (lam ^ 2 * (u * v))
          ≤ 4 * exp (-(lam * (u - v))) * 1 / (lam ^ 2 * (u ^ 2 / 2)) := by gcongr
        _ = 8 / (lam ^ 2 * u ^ 2) * exp (-(lam * (u - v))) := by field_simp; ring
    have h3 : (∫ v in u / 2..u, 8 / (lam ^ 2 * u ^ 2) * exp (-(lam * (u - v)))) ≤
        8 / (lam ^ 3 * u ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
      calc 8 / (lam ^ 2 * u ^ 2) * ∫ v in u / 2..u, exp (-(lam * (u - v)))
          ≤ 8 / (lam ^ 2 * u ^ 2) * (1 / lam) :=
            mul_le_mul_of_nonneg_left (integral_exp_neg_le' hlam) (by positivity)
        _ = 8 / (lam ^ 3 * u ^ 2) := by field_simp
    have h4 : (∫ _ in (0 : ℝ)..u / 2, 8 * exp (-(lam / 2) * u) / (lam ^ 2 * u)) =
        4 * exp (-(lam / 2) * u) / lam ^ 2 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp
      ring
    linarith

private noncomputable def nearLimit (u : ℝ) : ℝ :=
  exp (-u) / u * ∫ v in (0 : ℝ)..u, nearLimitInner v

private lemma tendsto_near_integral {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun α => ∫ u in (0 : ℝ)..h * α,
        2 * h * α * varianceDensity α h (u / (2 * h * α))) atTop
      (𝓝 (∫ u in Ioi 0, nearLimit u)) ∧ IntegrableOn nearLimit (Ioi 0) := by
  have hκ : 0 < min h (1 - h) := lt_min hh.1 (sub_pos.2 hh.2)
  have hlam : 0 < min h (1 - h) / h := div_pos hκ hh.1
  have hev : ∀ᶠ α in atTop, 0 < α ∧ 1 / 2 ≤ 2 * h * α * sweepScale α h 1 :=
    (eventually_gt_atTop 0).and (((tendsto_mul_scale_one hh).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h => h.le)
  refine tendsto_integral_growing
    (F := fun α u => 2 * h * α * varianceDensity α h (u / (2 * h * α)))
    (L := fun α => h * α) (bound := nearBound (min h (1 - h) / h))
    (tendsto_id.const_mul_atTop hh.1) ?_ (integrableOn_nearBound hlam) ?_
    (fun u hu => nearBound_nonneg hlam hu) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have hc : 0 < 2 * h * α := by have := hh.1; positivity
    refine (continuousOn_const.mul ((continuousOn_varianceDensity α h).comp
      (continuous_id.div_const _).continuousOn fun u hu => ?_)).aestronglyMeasurable
      measurableSet_Ioo
    refine ⟨div_pos hu.1 hc, (div_lt_one hc).2 ?_⟩
    change u < 2 * h * α
    have := hu.2
    have : 0 < h * α := mul_pos hh.1 hα
    linarith
  · filter_upwards [hev] with α ⟨hα, hS1⟩ u hu
    exact near_bound hh hα hS1 hu
  · intro u hu
    refine ((tendsto_nearA hh hu).mul (tendsto_integral_nearB hh hu)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact (near_eq (by have := hh.1; positivity) u).symm

/-! ### The boundary layer at fixation -/

private lemma tendsto_density_ratio_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (p q : ℝ) :
    Tendsto (fun α => sweepScaleDensity α h (1 - p / (2 * (1 - h) * α)) /
      sweepScaleDensity α h (1 - q / (2 * (1 - h) * α))) atTop (𝓝 (exp (-(q - p)))) := by
  have h1 : (1 - h) ≠ 0 := (sub_pos.2 hh.2).ne'
  let g : ℝ → ℝ := fun t => exp (-((q - p) / (2 * (1 - h)) *
      (2 * h + (1 - 2 * h) * (2 - (p + q) / (2 * (1 - h)) * t))))
  have hg : Continuous g := by fun_prop
  have hv : g 0 = exp (-(q - p)) := by
    simp only [g]
    congr 2
    field_simp
    ring
  have hc := (hv ▸ hg.tendsto 0).comp tendsto_inv_atTop_zero
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [density_div]
  simp only [Function.comp, g]
  congr 2
  field_simp
  ring

private lemma integral_exp_neg_sub (u : ℝ) :
    ∫ w in (0 : ℝ)..u, exp (-(u - w)) = 1 - exp (-u) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => exp (-x)) u, sub_self, sub_zero,
    integral_exp_neg_interval]

private noncomputable def tailScaled (α h u : ℝ) : ℝ :=
  2 * (1 - h) * α * (sweepScale α h 1 - sweepScale α h (1 - u / (2 * (1 - h) * α))) /
    sweepScaleDensity α h (1 - u / (2 * (1 - h) * α))

private lemma tailScaled_eq {α h : ℝ} (hd : 2 * (1 - h) * α ≠ 0) (u : ℝ) :
    tailScaled α h u = ∫ w in (0 : ℝ)..u, sweepScaleDensity α h (1 - w / (2 * (1 - h) * α)) /
      sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_div _ hd, zero_div,
    sub_zero, smul_eq_mul, ← sub_scale_eq, tailScaled]

private lemma tendsto_tailScaled {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun α => tailScaled α h u) atTop (𝓝 (1 - exp (-u))) := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  rw [← integral_exp_neg_sub]
  have heq : ∀ᶠ α in atTop, tailScaled α h u =
      ∫ w in (0 : ℝ)..u, sweepScaleDensity α h (1 - w / (2 * (1 - h) * α)) /
        sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact tailScaled_eq (by positivity) u
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun α => (((continuous_sweepScaleDensity α h).comp
      (continuous_const.sub (continuous_id.div_const _))).div_const _).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (u / (2 * (1 - h)))]
      with α hα hαu
    refine ae_of_all _ fun w hw => ?_
    rw [uIoc_of_le hu] at hw
    have hd : 0 < 2 * (1 - h) * α := by positivity
    have hud : u ≤ 2 * (1 - h) * α := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - h))).1 hαu
      linarith
    have hy0 : 0 ≤ 1 - u / (2 * (1 - h) * α) := sub_nonneg.2 ((div_le_one hd).2 hud)
    have hyx : 1 - u / (2 * (1 - h) * α) ≤ 1 - w / (2 * (1 - h) * α) :=
      sub_le_sub_left (div_le_div_of_nonneg_right hw.2 hd.le) _
    have hx1 : 1 - w / (2 * (1 - h) * α) ≤ 1 := sub_le_self _ (div_nonneg hw.1.le hd.le)
    have key := density_ratio_le hα.le hh hy0 hyx hx1
    have hκ : 0 ≤ min h (1 - h) := le_min hh.1.le h1.le
    have he : exp (-(2 * min h (1 - h) * α * ((1 - w / (2 * (1 - h) * α)) -
        (1 - u / (2 * (1 - h) * α))))) ≤ 1 :=
      exp_le_one_iff.2 (by nlinarith [mul_nonneg (mul_nonneg hκ hα.le) (sub_nonneg.2 hyx)])
    rw [Real.norm_of_nonneg (div_nonneg (density_pos _ _ _).le (density_pos _ _ _).le),
      div_le_one (density_pos _ _ _)]
    nlinarith [density_pos α h (1 - u / (2 * (1 - h) * α))]
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun w _ => tendsto_density_ratio_one hh w u

private lemma tailScaled_le {α h u : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hα : 0 < α) (hu : 0 ≤ u)
    (hud : u ≤ 2 * (1 - h) * α) :
    tailScaled α h u ≤ min u ((1 - h) / min h (1 - h)) := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hκ : 0 < min h (1 - h) := lt_min hh.1 h1
  have hd : 0 < 2 * (1 - h) * α := by positivity
  have hx : 1 - u / (2 * (1 - h) * α) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 ((div_le_one hd).2 hud), sub_le_self _ (div_nonneg hu hd.le)⟩
  have hD := density_pos α h (1 - u / (2 * (1 - h) * α))
  refine le_min ?_ ?_
  · rw [tailScaled, div_le_iff₀ hD]
    have key := tail_le' hα.le hh hx
    rw [sub_sub_cancel] at key
    calc 2 * (1 - h) * α * (sweepScale α h 1 - sweepScale α h (1 - u / (2 * (1 - h) * α)))
        ≤ 2 * (1 - h) * α * (sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) *
          (u / (2 * (1 - h) * α))) := mul_le_mul_of_nonneg_left key hd.le
      _ = u * sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) := by field_simp
  · rw [tailScaled, div_le_iff₀ hD]
    have key := tail_le hα hh hx
    calc 2 * (1 - h) * α * (sweepScale α h 1 - sweepScale α h (1 - u / (2 * (1 - h) * α)))
        ≤ 2 * (1 - h) * α * (sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) /
          (2 * min h (1 - h) * α)) := mul_le_mul_of_nonneg_left key hd.le
      _ = (1 - h) / min h (1 - h) * sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) := by
          field_simp

private lemma tailScaled_nonneg {α h u : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hα : 0 < α) (hu : 0 ≤ u) :
    0 ≤ tailScaled α h u := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hd : 0 < 2 * (1 - h) * α := by positivity
  exact div_nonneg (mul_nonneg hd.le (sub_nonneg.2 (sweepScale_mono α h
    (sub_le_self _ (div_nonneg hu hd.le))))) (density_pos _ _ _).le

private noncomputable def farOuter (α h u : ℝ) : ℝ :=
  tailScaled α h u ^ 2 / (u * (1 - u / (2 * (1 - h) * α)))

private noncomputable def farInner (α h u v : ℝ) : ℝ :=
  (sweepScale α h (1 - v / (2 * (1 - h) * α)) / sweepScale α h 1) ^ 2 *
    (sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) /
      sweepScaleDensity α h (1 - v / (2 * (1 - h) * α))) /
    (v * (1 - v / (2 * (1 - h) * α)))

private lemma farInner_eq {α h : ℝ} (hd : 2 * (1 - h) * α ≠ 0) (u v : ℝ) :
    farInner α h u v = varianceInner α h (1 - v / (2 * (1 - h) * α)) *
      sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) /
        (2 * (1 - h) * α * sweepScale α h 1 ^ 2) := by
  have hS1 := (sweepScale_pos α h one_pos).ne'
  have hDu := (density_pos α h (1 - u / (2 * (1 - h) * α))).ne'
  have hDv := (density_pos α h (1 - v / (2 * (1 - h) * α))).ne'
  have hα0 : α ≠ 0 := by rintro rfl; simp at hd
  have h10 : 1 - h ≠ 0 := by intro h0; rw [h0] at hd; simp at hd
  rw [farInner, varianceInner, show 1 - (1 - v / (2 * (1 - h) * α)) = v / (2 * (1 - h) * α) by
    ring, show (1 - v / (2 * (1 - h) * α)) * (v / (2 * (1 - h) * α)) *
      sweepScaleDensity α h (1 - v / (2 * (1 - h) * α)) = v / (2 * (1 - h) * α) *
        ((1 - v / (2 * (1 - h) * α)) * sweepScaleDensity α h (1 - v / (2 * (1 - h) * α))) by
    ring, div_aux]
  field_simp

private lemma far_eq {α h u : ℝ} (hd : 0 < 2 * (1 - h) * α) (hu : u ∈ Ioo 0 (2 * (1 - h) * α)) :
    2 * (1 - h) * α * varianceDensity α h (1 - u / (2 * (1 - h) * α)) =
      farOuter α h u * ∫ v in u..2 * (1 - h) * α, farInner α h u v := by
  have hS1 := (sweepScale_pos α h one_pos).ne'
  have hD := (density_pos α h (1 - u / (2 * (1 - h) * α))).ne'
  have hξ1 : u / (2 * (1 - h) * α) < 1 := (div_lt_one hd).2 hu.2
  have hξ : 1 - u / (2 * (1 - h) * α) ≠ 0 := by linarith
  have hα0 : α ≠ 0 := by rintro rfl; simp at hd
  have h10 : 1 - h ≠ 0 := by intro h0; rw [h0] at hd; simp at hd
  have hI : (∫ v in u..2 * (1 - h) * α, farInner α h u v) =
      sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) / sweepScale α h 1 ^ 2 *
        ∫ η in (0 : ℝ)..1 - u / (2 * (1 - h) * α), varianceInner α h η := by
    simp_rw [farInner_eq hd.ne' u]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_div _ hd.ne', div_self hd.ne', sub_self, smul_eq_mul]
    field_simp
  rw [hI, varianceDensity_eq, farOuter, tailScaled,
    show 1 - (1 - u / (2 * (1 - h) * α)) = u / (2 * (1 - h) * α) by ring]
  field_simp [hu.1.ne']

private lemma tendsto_scale_one_sub {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun α => sweepScale α h (1 - v / (2 * (1 - h) * α)) / sweepScale α h 1) atTop
      (𝓝 1) := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hκ : 0 < min h (1 - h) := lt_min hh.1 h1
  -- `1 - S(1 - v/d)/S(1) = tailScaled * S'(1 - v/d) / (d S(1))`
  have hD : Tendsto (fun α => sweepScaleDensity α h (1 - v / (2 * (1 - h) * α))) atTop (𝓝 0) := by
    have hup : Tendsto (fun α : ℝ => exp (-(min h (1 - h) * α))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun α => (density_pos _ _ _).le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (v / (1 - h))]
      with α hα hαv
    have hd : 0 < 2 * (1 - h) * α := by positivity
    have hvd : v / (2 * (1 - h) * α) ≤ 1 / 2 := by
      rw [div_le_iff₀ hd]
      have := (div_le_iff₀ h1).1 hαv
      linarith
    have hx0 : 0 ≤ 1 - v / (2 * (1 - h) * α) := by linarith
    have key := density_ratio_le hα.le hh le_rfl hx0 (sub_le_self _ (div_nonneg hv hd.le))
    rw [density_zero, one_mul, sub_zero] at key
    refine key.trans (exp_le_exp.2 ?_)
    nlinarith [mul_pos hκ hα]
  have hdS : Tendsto (fun α => 2 * (1 - h) * α * sweepScale α h 1) atTop (𝓝 ((1 - h) / h)) := by
    have := (tendsto_mul_scale_one hh).const_mul ((1 - h) / h)
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards with α
    have hh0 : h ≠ 0 := hh.1.ne'
    field_simp
  have hlim := ((tendsto_tailScaled hh hv).mul hD).div hdS (div_pos h1 hh.1).ne'
  rw [mul_zero, zero_div] at hlim
  have hlim' := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rw [sub_zero] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hd : 0 < 2 * (1 - h) * α := by positivity
  have hS1 := (sweepScale_pos α h one_pos).ne'
  have hDv := (density_pos α h (1 - v / (2 * (1 - h) * α))).ne'
  have hT : tailScaled α h v * sweepScaleDensity α h (1 - v / (2 * (1 - h) * α)) =
      2 * (1 - h) * α * (sweepScale α h 1 - sweepScale α h (1 - v / (2 * (1 - h) * α))) := by
    rw [tailScaled, div_mul_cancel₀ _ hDv]
  simp only [Pi.div_apply]
  rw [hT]
  field_simp
  ring

private lemma tendsto_farOuter {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun α => farOuter α h u) atTop (𝓝 ((1 - exp (-u)) ^ 2 / u)) := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hden : Tendsto (fun α => u * (1 - u / (2 * (1 - h) * α))) atTop (𝓝 (u * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by positivity))))
  have := ((tendsto_tailScaled hh hu.le).pow 2).div hden (by simp [hu.ne'])
  rw [sub_zero, mul_one] at this
  exact this.congr fun α => rfl

private lemma tendsto_farInner {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {u v : ℝ} (hv : 0 < v) :
    Tendsto (fun α => farInner α h u v) atTop (𝓝 (exp (-(v - u)) / v)) := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hden : Tendsto (fun α => v * (1 - v / (2 * (1 - h) * α))) atTop (𝓝 (v * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by positivity))))
  have := (((tendsto_scale_one_sub hh hv.le).pow 2).mul (tendsto_density_ratio_one hh u v)).div
    hden (by simp [hv.ne'])
  rw [sub_zero, mul_one, one_pow, one_mul] at this
  exact this.congr fun α => rfl

private lemma mul_exp_neg_le_one (x : ℝ) : x * exp (-x) ≤ 1 := by
  have h1 := add_one_le_exp x
  have h2 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 := exp_pos (-x)
  nlinarith

private noncomputable def farConst (h : ℝ) : ℝ :=
  4 + 16 * h / ((1 - h) * (min h (1 - h) / (1 - h)))

private lemma farInner_le {α h u v : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hS1 : 1 / 2 ≤ 2 * h * α * sweepScale α h 1) (hu : 0 < u) (hud : 2 * u ≤ 2 * (1 - h) * α)
    (hv : v ∈ Ico u (2 * (1 - h) * α)) :
    farInner α h u v ≤
      farConst h * exp (-(min h (1 - h) / (1 - h) / 2 * (v - u))) / v := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hκ : 0 < min h (1 - h) := lt_min hh.1 h1
  set lam := min h (1 - h) / (1 - h) with hlamdef
  have hlam : 0 < lam := div_pos hκ h1
  set d := 2 * (1 - h) * α with hddef
  have hd : 0 < d := by positivity
  have hv0 : 0 < v := hu.trans_le hv.1
  have hvd : v / d < 1 := (div_lt_one hd).2 hv.2
  have hud' : u / d ≤ 1 / 2 := by rw [div_le_iff₀ hd]; linarith
  have huv : u / d ≤ v / d := div_le_div_of_nonneg_right hv.1 hd.le
  have hu0 : 0 ≤ u / d := div_nonneg hu.le hd.le
  have hη0 : 0 < 1 - v / d := by linarith
  have hηξ : 1 - v / d ≤ 1 - u / d := by linarith
  have hξ1 : 1 - u / d ≤ 1 := by linarith
  have hS1pos := sweepScale_pos α h one_pos
  set X := exp (-(lam / 2 * (v - u))) with hXdef
  set E := sweepScaleDensity α h (1 - u / d) / sweepScaleDensity α h (1 - v / d) with hEdef
  set b := sweepScale α h (1 - v / d) / sweepScale α h 1 with hbdef
  have hE : E ≤ exp (-(lam * (v - u))) := by
    rw [hEdef, div_le_iff₀ (density_pos _ _ _)]
    have key := density_ratio_le hα.le hh hη0.le hηξ hξ1
    have he : 2 * min h (1 - h) * α * ((1 - u / d) - (1 - v / d)) = lam * (v - u) := by
      rw [hddef, hlamdef]
      field_simp
      ring
    rw [he] at key
    linarith
  have hE0 : 0 ≤ E := div_nonneg (density_pos _ _ _).le (density_pos _ _ _).le
  have hb0 : 0 ≤ b := div_nonneg (scale_nonneg α h hη0.le) hS1pos.le
  have hb1 : b ≤ 1 := (div_le_one hS1pos).2 (sweepScale_mono α h (by linarith))
  have hexp : exp (-(lam * (v - u))) ≤ X := exp_le_exp.2 (by nlinarith [hv.1])
  have hX0 : 0 < X := exp_pos _
  have hC : 0 ≤ 16 * h / ((1 - h) * lam) := by have := hh.1; positivity
  have hF : farInner α h u v = b ^ 2 * E / (v * (1 - v / d)) := rfl
  rw [hF]
  rcases le_or_gt (1 / 4) (1 - v / d) with hη | hη
  · calc b ^ 2 * E / (v * (1 - v / d)) ≤ 1 * X / (v * (1 / 4)) :=
          div_le_div₀ (by positivity) (mul_le_mul (pow_le_one₀ hb0 hb1) (hE.trans hexp) hE0
            zero_le_one) (by positivity) (mul_le_mul_of_nonneg_left hη hv0.le)
      _ = 4 * X / v := by field_simp
      _ ≤ farConst h * X / v := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hX0.le) hv0.le
          rw [farConst]
          linarith
  · have hSη : sweepScale α h (1 - v / d) ≤ 1 - v / d := scale_le hα.le hh ⟨hη0.le, by linarith⟩
    have hb2 : b ^ 2 ≤ (1 - v / d) / sweepScale α h 1 := by
      have : b ≤ (1 - v / d) / sweepScale α h 1 := div_le_div_of_nonneg_right hSη hS1pos.le
      nlinarith
    have hinv : 1 / sweepScale α h 1 ≤ 2 * (2 * h * α) := by
      rw [div_le_iff₀ hS1pos]
      nlinarith
    have hvu : d / 4 ≤ v - u := by
      have : 3 / 4 * d < v := by
        have := (lt_div_iff₀ hd).1 (show 3 / 4 < v / d by linarith)
        linarith
      linarith
    have hE2 : E ≤ X * exp (-(lam * d / 8)) := by
      refine hE.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (exp_le_exp.2 (show -(lam / 2 * (v - u)) ≤ -(lam * d / 8) by nlinarith)) hX0.le))
      rw [hXdef, ← exp_add]
      ring_nf
    have hcd : 2 * h * α * exp (-(lam * d / 8)) ≤ 8 * h / ((1 - h) * lam) := by
      have hm := mul_exp_neg_le_one (lam * d / 8)
      have hc : 2 * h * α = h / (1 - h) * d := by rw [hddef]; field_simp
      rw [hc]
      have hle : d * exp (-(lam * d / 8)) ≤ 8 / lam := by
        rw [le_div_iff₀ hlam]
        nlinarith
      calc h / (1 - h) * d * exp (-(lam * d / 8)) = h / (1 - h) * (d * exp (-(lam * d / 8))) :=
            by ring
        _ ≤ h / (1 - h) * (8 / lam) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg hh.1.le h1.le)
        _ = 8 * h / ((1 - h) * lam) := by field_simp
    have hdv : d - v ≠ 0 := by linarith [hv.2]
    have hη0' := hη0.ne'
    calc b ^ 2 * E / (v * (1 - v / d)) ≤ (1 - v / d) / sweepScale α h 1 * E / (v * (1 - v / d)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hE0)
            (mul_nonneg hv0.le hη0.le)
      _ = 1 / sweepScale α h 1 * E / v := by field_simp
      _ ≤ 2 * (2 * h * α) * (X * exp (-(lam * d / 8))) / v :=
          div_le_div_of_nonneg_right (mul_le_mul hinv hE2 hE0 (by have := hh.1; positivity))
            hv0.le
      _ = 2 * (2 * h * α * exp (-(lam * d / 8))) * X / v := by ring
      _ ≤ 2 * (8 * h / ((1 - h) * lam)) * X / v := by gcongr
      _ ≤ farConst h * X / v := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hX0.le) hv0.le
          rw [farConst]
          have : 2 * (8 * h / ((1 - h) * lam)) = 16 * h / ((1 - h) * lam) := by ring
          linarith

private lemma farConst_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < farConst h := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hκ : 0 < min h (1 - h) := lt_min hh.1 h1
  have := hh.1
  unfold farConst
  positivity

private lemma continuousOn_farInner {α h u : ℝ} (hd : 0 < 2 * (1 - h) * α) :
    ContinuousOn (farInner α h u) (Ioi 0) := by
  rw [show farInner α h u = fun v => varianceInner α h (1 - v / (2 * (1 - h) * α)) *
      sweepScaleDensity α h (1 - u / (2 * (1 - h) * α)) /
        (2 * (1 - h) * α * sweepScale α h 1 ^ 2) from funext (farInner_eq hd.ne' u)]
  refine (((continuousOn_varianceInner α h).comp (continuous_const.sub
    (continuous_id.div_const _)).continuousOn fun v hv => ?_).mul continuousOn_const).div_const _
  change 1 - v / (2 * (1 - h) * α) < 1
  have := div_pos (mem_Ioi.1 hv) hd
  linarith

private lemma farInner_nonneg {α h u v : ℝ} (hd : 0 < 2 * (1 - h) * α) (hv : 0 < v)
    (hvd : v ≤ 2 * (1 - h) * α) : 0 ≤ farInner α h u v := by
  have : v / (2 * (1 - h) * α) ≤ 1 := (div_le_one hd).2 hvd
  exact div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (density_pos _ _ _).le
    (density_pos _ _ _).le)) (mul_nonneg hv.le (by linarith))

private noncomputable def farInnerLimit (u v : ℝ) : ℝ := exp (-(v - u)) / v

private lemma tendsto_farInner_integral {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun α => ∫ v in u..2 * (1 - h) * α, farInner α h u v) atTop
      (𝓝 (∫ v in Ioi u, farInnerLimit u v)) ∧ IntegrableOn (farInnerLimit u) (Ioi u) := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hκ : 0 < min h (1 - h) := lt_min hh.1 h1
  have hlam : 0 < min h (1 - h) / (1 - h) / 2 := by positivity
  have hC := farConst_pos hh
  have hev : ∀ᶠ α in atTop, 0 < α ∧ 1 / 2 ≤ 2 * h * α * sweepScale α h 1 ∧
      2 * u ≤ 2 * (1 - h) * α := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), ((tendsto_mul_scale_one hh).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))), eventually_ge_atTop (u / (1 - h))]
      with α hα hS hαu
    refine ⟨hα, hS.le, ?_⟩
    have := (div_le_iff₀ h1).1 hαu
    linarith
  have hbi : IntegrableOn (fun v => farConst h *
      exp (-(min h (1 - h) / (1 - h) / 2 * (v - u))) / v) (Ioi u) := by
    have hI := (exp_neg_integrableOn_Ioi u hlam).const_mul
      (farConst h * exp (min h (1 - h) / (1 - h) / 2 * u) / u)
    refine Integrable.mono' hI ?_ ?_
    · exact ((continuous_const.mul (by fun_prop : Continuous fun v : ℝ =>
        exp (-(min h (1 - h) / (1 - h) / 2 * (v - u))))).continuousOn.div continuousOn_id
        fun v hv => (hu.trans (mem_Ioi.1 hv)).ne').aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_)
      have hv0 : 0 < v := hu.trans hv
      rw [Real.norm_of_nonneg (by positivity)]
      have he : exp (-(min h (1 - h) / (1 - h) / 2 * (v - u))) =
          exp (min h (1 - h) / (1 - h) / 2 * u) * exp (-(min h (1 - h) / (1 - h) / 2) * v) := by
        rw [← exp_add]
        ring_nf
      rw [he, div_le_iff₀ hv0]
      have hle : farConst h * exp (min h (1 - h) / (1 - h) / 2 * u) *
          exp (-(min h (1 - h) / (1 - h) / 2) * v) * 1 ≤
          farConst h * exp (min h (1 - h) / (1 - h) / 2 * u) *
            exp (-(min h (1 - h) / (1 - h) / 2) * v) * (v / u) :=
        mul_le_mul_of_nonneg_left ((one_le_div hu).2 hv.le) (by positivity)
      calc farConst h * (exp (min h (1 - h) / (1 - h) / 2 * u) *
            exp (-(min h (1 - h) / (1 - h) / 2) * v))
          = farConst h * exp (min h (1 - h) / (1 - h) / 2 * u) *
            exp (-(min h (1 - h) / (1 - h) / 2) * v) * 1 := by ring
        _ ≤ _ := hle
        _ = farConst h * exp (min h (1 - h) / (1 - h) / 2 * u) / u *
            exp (-(min h (1 - h) / (1 - h) / 2) * v) * v := by field_simp
  refine tendsto_integral_growing (F := fun α v => farInner α h u v)
    (L := fun α => 2 * (1 - h) * α) (f := farInnerLimit u) (a := u)
    (tendsto_id.const_mul_atTop (by positivity)) ?_ hbi ?_
    (fun v hv => by have := hu.trans hv; positivity) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact ((continuousOn_farInner (by positivity)).mono (show Ioo u (2 * (1 - h) * α) ⊆ Ioi 0
      from fun v hv => hu.trans hv.1)).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hev] with α ⟨hα, hS, hud⟩ v hv
    rw [Real.norm_of_nonneg (farInner_nonneg (by positivity) (hu.trans hv.1) hv.2.le)]
    exact farInner_le hh hα hS hu hud ⟨hv.1.le, hv.2⟩
  · intro v hv
    exact tendsto_farInner hh (hu.trans hv)

private noncomputable def farBound (lam C u : ℝ) : ℝ :=
  4 * C / lam * (if u ≤ 1 then 1 else 1 / (lam ^ 2 * u ^ 2))

private lemma farBound_nonneg {lam C u : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hu : 0 < u) :
    0 ≤ farBound lam C u := by
  unfold farBound
  split_ifs <;> positivity

private lemma integrableOn_farBound {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    IntegrableOn (farBound lam C) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · refine ((continuous_const (y := 4 * C / lam * 1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun u hu => ?_) measurableSet_Ioc
    simp [farBound, hu.2]
  · have h2 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul
      (4 * C / lam * (1 / lam ^ 2))
    refine IntegrableOn.congr_fun h2 (fun u hu => ?_) measurableSet_Ioi
    have hu1 : ¬ u ≤ 1 := not_le.2 hu
    have hu0 : 0 < u := one_pos.trans hu
    change 4 * C / lam * (1 / lam ^ 2) * u ^ (-2 : ℝ) = farBound lam C u
    rw [Real.rpow_neg hu0.le, Real.rpow_two]
    simp only [farBound, hu1, ite_false]
    field_simp

private lemma far_bound {α h u : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hS1 : 1 / 2 ≤ 2 * h * α * sweepScale α h 1) (hu : u ∈ Ioo 0 ((1 - h) * α)) :
    ‖2 * (1 - h) * α * varianceDensity α h (1 - u / (2 * (1 - h) * α))‖ ≤
      farBound (min h (1 - h) / (1 - h)) (farConst h) u := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hκ : 0 < min h (1 - h) := lt_min hh.1 h1
  set lam := min h (1 - h) / (1 - h) with hlamdef
  have hlam : 0 < lam := div_pos hκ h1
  have hC := farConst_pos hh
  have hd : 0 < 2 * (1 - h) * α := by positivity
  have hu0 := hu.1
  have hud : 2 * u ≤ 2 * (1 - h) * α := by linarith [hu.2]
  rw [far_eq hd ⟨hu0, by linarith⟩]
  have hFi : IntervalIntegrable (farInner α h u) volume u (2 * (1 - h) * α) :=
    ((continuousOn_farInner hd).mono fun v hv => by
      rw [uIcc_of_le (by linarith)] at hv
      exact hu0.trans_le hv.1).intervalIntegrable
  have hI0 : 0 ≤ ∫ v in u..2 * (1 - h) * α, farInner α h u v :=
    intervalIntegral.integral_nonneg (by linarith) fun v hv =>
      farInner_nonneg hd (hu0.trans_le hv.1) hv.2
  have hI : (∫ v in u..2 * (1 - h) * α, farInner α h u v) ≤ farConst h / u * (2 / lam) := by
    calc (∫ v in u..2 * (1 - h) * α, farInner α h u v)
        ≤ ∫ v in u..2 * (1 - h) * α, farConst h / u * exp (-(lam / 2 * (v - u))) := by
          refine intervalIntegral.integral_mono_on (by linarith) hFi
            ((by fun_prop : Continuous fun v => farConst h / u *
              exp (-(lam / 2 * (v - u)))).intervalIntegrable _ _) fun v hv => ?_
          rcases hv.2.eq_or_lt with hve | hvlt
          · rw [hve]
            have h0 : 1 - 2 * (1 - h) * α / (2 * (1 - h) * α) = 0 := by
              rw [div_self hd.ne', sub_self]
            have : farInner α h u (2 * (1 - h) * α) = 0 := by simp [farInner, h0]
            rw [this]
            positivity
          refine (farInner_le hh hα hS1 hu0 hud ⟨hv.1, hvlt⟩).trans ?_
          rw [div_le_iff₀ (hu0.trans_le hv.1)]
          calc farConst h * exp (-(lam / 2 * (v - u))) =
              farConst h / u * exp (-(lam / 2 * (v - u))) * u := by field_simp
            _ ≤ farConst h / u * exp (-(lam / 2 * (v - u))) * v :=
              mul_le_mul_of_nonneg_left hv.1 (by positivity)
      _ = farConst h / u * ∫ v in u..2 * (1 - h) * α, exp (-(lam / 2 * (v - u))) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ farConst h / u * (1 / (lam / 2)) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_le (half_pos hlam)) (by positivity)
      _ = farConst h / u * (2 / lam) := by field_simp
  have hT := tailScaled_le hh hα hu0.le (by linarith)
  have hT0 := tailScaled_nonneg hh hα hu0.le
  have hlam' : (1 - h) / min h (1 - h) = 1 / lam := by rw [hlamdef]; field_simp
  rw [hlam'] at hT
  have hO : farOuter α h u ≤ 2 * (min u (1 / lam) / u) ^ 2 * u := by
    have h12 : 1 / 2 ≤ 1 - u / (2 * (1 - h) * α) := by
      rw [le_sub_comm, div_le_iff₀ hd]
      linarith
    rw [farOuter]
    calc tailScaled α h u ^ 2 / (u * (1 - u / (2 * (1 - h) * α)))
        ≤ min u (1 / lam) ^ 2 / (u * (1 / 2)) :=
          div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hT0 hT 2) (by positivity)
            (mul_le_mul_of_nonneg_left h12 hu0.le)
      _ = 2 * (min u (1 / lam) / u) ^ 2 * u := by field_simp
  have hO0 : 0 ≤ farOuter α h u :=
    div_nonneg (sq_nonneg _) (mul_nonneg hu0.le (by
      have : u / (2 * (1 - h) * α) ≤ 1 := (div_le_one hd).2 (by linarith)
      linarith))
  rw [Real.norm_of_nonneg (mul_nonneg hO0 hI0)]
  have hm1 : min u (1 / lam) / u ≤ 1 := (div_le_one hu0).2 (min_le_left _ _)
  have hm2 : min u (1 / lam) / u ≤ 1 / lam / u :=
    div_le_div_of_nonneg_right (min_le_right _ _) hu0.le
  have hm0 : 0 ≤ min u (1 / lam) / u := div_nonneg (le_min hu0.le (by positivity)) hu0.le
  calc farOuter α h u * ∫ v in u..2 * (1 - h) * α, farInner α h u v
      ≤ 2 * (min u (1 / lam) / u) ^ 2 * u * (farConst h / u * (2 / lam)) :=
        mul_le_mul hO hI hI0 (by positivity)
    _ = 4 * farConst h / lam * (min u (1 / lam) / u) ^ 2 := by field_simp; norm_num
    _ ≤ farBound lam (farConst h) u := by
        unfold farBound
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        split_ifs
        · exact pow_le_one₀ hm0 hm1
        · calc (min u (1 / lam) / u) ^ 2 ≤ (1 / lam / u) ^ 2 := pow_le_pow_left₀ hm0 hm2 2
            _ = 1 / (lam ^ 2 * u ^ 2) := by field_simp

private noncomputable def farLimit (u : ℝ) : ℝ :=
  (1 - exp (-u)) ^ 2 / u * ∫ v in Ioi u, farInnerLimit u v

private lemma tendsto_far_integral {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun α => ∫ u in (0 : ℝ)..(1 - h) * α,
        2 * (1 - h) * α * varianceDensity α h (1 - u / (2 * (1 - h) * α))) atTop
      (𝓝 (∫ u in Ioi 0, farLimit u)) ∧ IntegrableOn farLimit (Ioi 0) := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hκ : 0 < min h (1 - h) := lt_min hh.1 h1
  have hlam : 0 < min h (1 - h) / (1 - h) := div_pos hκ h1
  have hev : ∀ᶠ α in atTop, 0 < α ∧ 1 / 2 ≤ 2 * h * α * sweepScale α h 1 :=
    (eventually_gt_atTop 0).and (((tendsto_mul_scale_one hh).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h => h.le)
  refine tendsto_integral_growing
    (F := fun α u => 2 * (1 - h) * α * varianceDensity α h (1 - u / (2 * (1 - h) * α)))
    (L := fun α => (1 - h) * α) (bound := farBound (min h (1 - h) / (1 - h)) (farConst h))
    (tendsto_id.const_mul_atTop h1) ?_ (integrableOn_farBound hlam _)
    ?_ (fun u hu => farBound_nonneg hlam (farConst_pos hh) hu) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have hd : 0 < 2 * (1 - h) * α := by positivity
    refine (continuousOn_const.mul ((continuousOn_varianceDensity α h).comp
      (continuous_const.sub (continuous_id.div_const _)).continuousOn
        fun u hu => ?_)).aestronglyMeasurable measurableSet_Ioo
    change 1 - u / (2 * (1 - h) * α) ∈ Ioo 0 1
    have h2 := hu.2
    have h3 : u / (2 * (1 - h) * α) < 1 := (div_lt_one hd).2 (by nlinarith [mul_pos h1 hα])
    exact ⟨by linarith, by linarith [div_pos hu.1 hd]⟩
  · filter_upwards [hev] with α ⟨hα, hS1⟩ u hu
    exact far_bound hh hα hS1 hu
  · intro u hu
    refine ((tendsto_farOuter hh hu).mul (tendsto_farInner_integral hh hu).1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (u / (2 * (1 - h)))]
      with α hα hαu
    have hd : 0 < 2 * (1 - h) * α := by positivity
    have hud : u < 2 * (1 - h) * α := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - h))).1 hαu
      linarith
    exact (far_eq hd ⟨hu, hud⟩).symm

/-! ### The limiting constants -/

private lemma one_sub_exp_neg_pos {v : ℝ} (hv : 0 < v) : 0 < 1 - exp (-v) := by
  have := exp_lt_one_iff.2 (neg_lt_zero.2 hv)
  linarith

private lemma nearLimitInner_pos {v : ℝ} (hv : 0 < v) : 0 < nearLimitInner v :=
  div_pos (pow_pos (one_sub_exp_neg_pos hv) 2) (mul_pos hv (exp_pos _))

private lemma intervalIntegrable_nearLimitInner {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable nearLimitInner volume 0 u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
  have hm : Measurable nearLimitInner := by
    unfold nearLimitInner
    fun_prop
  refine Measure.integrableOn_of_bounded (M := u * exp u) measure_Ioc_lt_top.ne
    hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun v hv => ?_))
  have hv0 := hv.1
  rw [Real.norm_of_nonneg (nearLimitInner_pos hv0).le, nearLimitInner]
  have h1 : 1 - exp (-v) ≤ v := by linarith [add_one_le_exp (-v)]
  have h2 := (one_sub_exp_neg_pos hv0).le
  calc (1 - exp (-v)) ^ 2 / (v * exp (-v)) ≤ v ^ 2 / (v * exp (-v)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h2 h1 2) (by positivity)
    _ = v * exp v := by rw [exp_neg]; field_simp
    _ ≤ u * exp u := mul_le_mul hv.2 (exp_le_exp.2 hv.2) (exp_pos _).le hu

private lemma nearLimit_pos {u : ℝ} (hu : 0 < u) : 0 < nearLimit u :=
  mul_pos (div_pos (exp_pos _) hu) (intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_nearLimitInner hu.le) (fun _ hv => nearLimitInner_pos hv.1) hu)

private lemma farLimit_pos {u : ℝ} (hu : 0 < u) : 0 < farLimit u := by
  have hI := (tendsto_farInner_integral (h := 1 / 2) ⟨by norm_num, by norm_num⟩ hu).2
  have hpos : 0 < ∫ v in Ioi u, farInnerLimit u v := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (f := farInnerLimit u)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv =>
        (div_pos (exp_pos _) (hu.trans hv)).le)) hI).2 ?_
    have hsub : Ioi u ⊆ Function.support (farInnerLimit u) ∩ Ioi u := fun v hv =>
      ⟨(div_pos (exp_pos _) (hu.trans hv)).ne', hv⟩
    exact (measure_mono hsub).trans_lt' (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top)
  exact mul_pos (div_pos (pow_pos (one_sub_exp_neg_pos hu) 2) hu) hpos

private lemma integral_pos_of_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 < f u) : 0 < ∫ u in Ioi 0, f u := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => (hpos u hu).le)) hf]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 := fun u hu => ⟨(hpos u hu).ne', hu⟩
  exact (measure_mono hsub).trans_lt' (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top)

/-- `α² Var[T*] → 2 J₀ / h² + 2 J₁ / (1 - h)²`. -/
private lemma tendsto_variance_integral {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun α => α ^ 2 * (8 * ∫ x in (0 : ℝ)..1, varianceDensity α h x)) atTop
      (𝓝 (2 * (∫ u in Ioi 0, nearLimit u) / h ^ 2 +
        2 * (∫ u in Ioi 0, farLimit u) / (1 - h) ^ 2)) := by
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  have hlim := ((tendsto_near_integral hh).1.const_mul (2 / h ^ 2)).add
    ((tendsto_far_integral hh).1.const_mul (2 / (1 - h) ^ 2))
  have hv : 2 / h ^ 2 * (∫ u in Ioi 0, nearLimit u) +
      2 / (1 - h) ^ 2 * (∫ u in Ioi 0, farLimit u) =
      2 * (∫ u in Ioi 0, nearLimit u) / h ^ 2 + 2 * (∫ u in Ioi 0, farLimit u) / (1 - h) ^ 2 := by
    ring
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hh0 : h ≠ 0 := hh.1.ne'
  have h10 : 1 - h ≠ 0 := h1.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hc : 2 * h * α ≠ 0 := by positivity
  have hd : 2 * (1 - h) * α ≠ 0 := by positivity
  have hint := (variance_identity α h).1
  have hi1 : IntervalIntegrable (varianceDensity α h) volume 0 (1 / 2) :=
    hint.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable (varianceDensity α h) volume (1 / 2) 1 :=
    hint.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hN : (∫ u in (0 : ℝ)..h * α, 2 * h * α * varianceDensity α h (u / (2 * h * α))) =
      (2 * h * α) ^ 2 * ∫ x in (0 : ℝ)..1 / 2, varianceDensity α h x := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hc, zero_div,
      smul_eq_mul, show h * α / (2 * h * α) = 1 / 2 by field_simp]
    ring
  have hF : (∫ u in (0 : ℝ)..(1 - h) * α,
      2 * (1 - h) * α * varianceDensity α h (1 - u / (2 * (1 - h) * α))) =
      (2 * (1 - h) * α) ^ 2 * ∫ x in (1 / 2 : ℝ)..1, varianceDensity α h x := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_div _ hd,
      zero_div, sub_zero, smul_eq_mul,
      show 1 - (1 - h) * α / (2 * (1 - h) * α) = 1 / 2 by field_simp; ring]
    ring
  rw [hN, hF, hsplit]
  field_simp
  ring

end Helpers

/-- **Variance of the length of an incompletely dominant sweep.** There are `c' > 0` and
`c'' > 0` such that for every `h ∈ (0, 1)`, every sample space `Ω` and every family of
filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every `α > 0`,
`X_α` solves the martingale problem for `conditionedSweepDrift α h` with `X_α 0 = 0` almost
surely, the fixation times `T*_α = fixationTime X_α` satisfy

`V[T*_α] ~ (c' / h² + c'' / (1 - h)²) / α²` as `α → ∞`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 3, item 1 (not read; unverified). -/
public theorem fixationTime_variance_incomplete :
    ∃ c' c'' : ℝ, 0 < c' ∧ 0 < c'' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω),
        (∀ α, IsProbabilityMeasure (μ α)) → ∀ X : ℝ → ℝ≥0 → Ω → ℝ,
        (∀ α, 0 < α →
          IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α)) →
        (∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) →
        (fun α => variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) ~[atTop]
          fun α => (c' / h ^ 2 + c'' / (1 - h) ^ 2) / α ^ 2
    := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hJ0 := integral_pos_of_pos (tendsto_near_integral hhalf).2 fun u hu => nearLimit_pos hu
  have hJ1 := integral_pos_of_pos (tendsto_far_integral hhalf).2 fun u hu => farLimit_pos hu
  refine ⟨2 * ∫ u in Ioi 0, nearLimit u, 2 * ∫ u in Ioi 0, farLimit u, by positivity,
    by positivity, ?_⟩
  intro h hh Ω mΩ ℱ μ hμ X hX hX0
  have h1 : 0 < 1 - h := sub_pos.2 hh.2
  set L := 2 * (∫ u in Ioi 0, nearLimit u) / h ^ 2 +
    2 * (∫ u in Ioi 0, farLimit u) / (1 - h) ^ 2 with hLdef
  have hL : 0 < L := by have := hh.1; positivity
  refine isEquivalent_of_tendsto_one ?_
  have key := (tendsto_variance_integral hh).div_const L
  rw [div_self hL.ne'] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have := hμ α
  simp only [Pi.div_apply]
  rw [variance_fixationTime hα hh (hX α hα) (hX0 α hα)]
  field_simp

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
