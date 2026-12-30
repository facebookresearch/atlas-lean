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
import all Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
import all Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass
import MathlibExt.Probability.Process.ContinuousOptionalStopping

/-!
# The rescaled recessive sweep duration converges to the explosion time

We prove `tendsto_sqrt_mul_fixationTime` (Ewing, Hermisson, Pfaffelhuber and Rudolf, Lemma 6.3,
equation (6.9)). Smooth solutions to the generator equation give convergence of the Laplace
transforms at each finite level. A uniform bound on the time after reaching that level lets us
pass to fixation and explosion. Polynomial approximation then gives the convergence for all
bounded continuous test functions.
-/

@[expose] public section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator)

section Helpers

private theorem conditionedSweepDrift_zero_rescale {α : ℝ} (hα : 0 < α) (x : ℝ) :
    conditionedSweepDrift α 0 x = (1 - x) * explosionDrift (√α * x) := by
  by_cases hx : x = 0
  · simp [hx, conditionedSweepDrift, explosionDrift]
  · have hs := (sqrt_pos.2 hα).ne'
    simp only [conditionedSweepDrift, explosionDrift, hx, mul_ne_zero hs hx, ↓reduceIte,
      sweepDrift, sweepScaleDensity, zero_mul, mul_zero, zero_add, sub_zero, mul_one,
      sweepScale_zero_eq hα, mul_pow, sq_sqrt hα.le]
    rw [div_div_eq_mul_div]
    ring

-- The time change is division by √α, while the spatial change is multiplication by √α.
private theorem recessive_generator_rescale {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator (conditionedSweepDrift α 0) (fun z => z * (1 - z))
        (fun z => f (√α * z)) x =
      √α * ((1 - x) * diffusionGenerator explosionDrift id f (√α * x)) := by
  have hderiv : deriv (fun z => f (√α * z)) = fun z => √α * deriv f (√α * z) := by
    funext z
    rw [deriv_comp_mul_left, smul_eq_mul]
  unfold diffusionGenerator
  rw [hderiv, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
    conditionedSweepDrift_zero_rescale hα]
  simp only [id_eq]
  ring

-- Dividing the Gaussian scale by its argument has a smooth, positive extension at zero.
private noncomputable def scaleAverage (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, exp (-(t * x) ^ 2)

private theorem contDiff_scaleAverage : ContDiff ℝ (⊤ : ℕ∞) scaleAverage :=
  ContDiff.parametric_intervalIntegral
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => exp (-(p.2 * p.1) ^ 2)))

private theorem scaleAverage_pos (x : ℝ) : 0 < scaleAverage x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun t : ℝ => exp (-(t * x) ^ 2)).intervalIntegrable _ _)
    (fun _ _ => exp_pos _) zero_lt_one

private theorem explosionScale_eq_mul_average (x : ℝ) :
    explosionScale x = x * scaleAverage x := by
  simpa only [zero_mul, one_mul, smul_eq_mul, explosionScale, scaleAverage] using
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun z : ℝ => exp (-z ^ 2)) x).symm

private theorem explosionDrift_eq_average (x : ℝ) :
    explosionDrift x = x ^ 2 + exp (-x ^ 2) / scaleAverage x := by
  by_cases hx : x = 0
  · simp [hx, explosionDrift, scaleAverage]
  · rw [explosionDrift, ite_eq_right hx, explosionScale_eq_mul_average]
    congr 1
    field_simp [hx]

private theorem contDiff_explosionDrift : ContDiff ℝ (⊤ : ℕ∞) explosionDrift := by
  rw [show explosionDrift = fun x => x ^ 2 + exp (-x ^ 2) / scaleAverage x from
    funext explosionDrift_eq_average]
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => exp (-x ^ 2) / scaleAverage x) :=
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => exp (-x ^ 2))).div
      contDiff_scaleAverage fun x => (scaleAverage_pos x).ne'
  exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ 2)).add hq

-- The derivative of the Poisson solution is written using a change of variables so it
-- extends smoothly to the entrance point at zero.
private noncomputable def poissonDensity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (-x ^ 2) / scaleAverage x ^ 2 *
    ∫ t in (0 : ℝ)..1, 2 * t * exp ((t * x) ^ 2) * scaleAverage (t * x) ^ 2 * f (t * x)

private theorem contDiff_poissonDensity {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (poissonDensity f) := by
  have hA := contDiff_scaleAverage
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      2 * p.2 * exp ((p.2 * p.1) ^ 2) * scaleAverage (p.2 * p.1) ^ 2 * f (p.2 * p.1)) := by
    fun_prop
  have h' : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => exp (-x ^ 2) / scaleAverage x ^ 2) :=
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => exp (-x ^ 2))).div (hA.pow 2)
      fun x => pow_ne_zero _ (scaleAverage_pos x).ne'
  exact h'.mul h.parametric_intervalIntegral

private noncomputable def poissonPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..x, poissonDensity f z

private theorem deriv_poissonPrimitive {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    deriv (poissonPrimitive f) = poissonDensity f := by
  funext x
  exact ((contDiff_poissonDensity hf).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv

private theorem contDiff_poissonPrimitive {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (poissonPrimitive f) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => ?_, ?_⟩
  · have hd := (contDiff_poissonDensity hf).continuous.integral_hasStrictDerivAt 0 x
    exact hd.hasDerivAt.differentiableAt
  · rw [deriv_poissonPrimitive hf]
    exact contDiff_poissonDensity hf

private noncomputable def scaleWeight (x : ℝ) : ℝ :=
  exp (x ^ 2) * explosionScale x ^ 2

private theorem scaleWeight_mul_poissonDensity (f : ℝ → ℝ) (x : ℝ) :
    scaleWeight x * poissonDensity f x =
      ∫ y in (0 : ℝ)..x, 2 * y * exp (y ^ 2) * scaleAverage y ^ 2 * f y := by
  unfold scaleWeight poissonDensity
  rw [explosionScale_eq_mul_average]
  have hfactor : exp (x ^ 2) * (x * scaleAverage x) ^ 2 *
      (exp (-x ^ 2) / scaleAverage x ^ 2) = x ^ 2 := by
    have he : exp (x ^ 2) * exp (-x ^ 2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      _ = (exp (x ^ 2) * exp (-x ^ 2)) * x ^ 2 := by
        field_simp [(scaleAverage_pos x).ne']
      _ = _ := by rw [he, one_mul]
  rw [← mul_assoc, hfactor]
  have hc := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun y : ℝ => 2 * y * exp (y ^ 2) * scaleAverage y ^ 2 * f y) x
  simp only [zero_mul, one_mul, smul_eq_mul] at hc
  rw [← hc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  ring

private theorem hasDerivAt_scaleWeight (x : ℝ) :
    HasDerivAt scaleWeight
      (2 * x * scaleWeight x + 2 * explosionScale x) x := by
  have hS : HasDerivAt explosionScale (exp (-x ^ 2)) x :=
    ((by fun_prop : Continuous fun y : ℝ => exp (-y ^ 2)).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hE : HasDerivAt (fun y : ℝ => exp (y ^ 2)) (exp (x ^ 2) * (2 * x)) x := by
    convert (hasDerivAt_pow 2 x).exp using 1
    ring
  have he : exp (x ^ 2) * exp (-x ^ 2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine (hE.mul (hS.pow 2)).congr_deriv ?_
  simp only [scaleWeight, Nat.cast_ofNat, Pi.pow_apply]
  linear_combination 2 * explosionScale x * he

private theorem explosion_generator_poissonPrimitive {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : ℝ) :
    diffusionGenerator explosionDrift id (poissonPrimitive f) x = f x := by
  rw [diffusionGenerator, deriv_poissonPrimitive hf, id_eq]
  by_cases hx : x = 0
  · subst x
    have hi : (∫ t in (0 : ℝ)..1, 2 * t) = 1 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
    simp [explosionDrift, poissonDensity, scaleAverage, intervalIntegral.integral_mul_const, hi]
  · have hcont : Continuous fun y : ℝ =>
        2 * y * exp (y ^ 2) * scaleAverage y ^ 2 * f y := by
      have := contDiff_scaleAverage.continuous
      have := hf.continuous
      fun_prop
    have hD : HasDerivAt (poissonDensity f) (deriv (poissonDensity f) x) x :=
      ((contDiff_poissonDensity hf).differentiable (by simp) x).hasDerivAt
    have heq := ((hasDerivAt_scaleWeight x).mul hD).deriv
    change deriv (fun x => scaleWeight x * poissonDensity f x) x = _ at heq
    simp_rw [scaleWeight_mul_poissonDensity] at heq
    rw [(hcont.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv] at heq
    rw [explosionDrift_eq_average]
    have hA := (scaleAverage_pos x).ne'
    have he : exp (-x ^ 2) * exp (x ^ 2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    simp only [scaleWeight, explosionScale_eq_mul_average] at heq
    have hfactor : 2 * x * exp (x ^ 2) * scaleAverage x ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx) (exp_pos _).ne')
        (pow_ne_zero _ hA)
    apply (mul_left_inj' hfactor).mp
    have hterm : (exp (-x ^ 2) / scaleAverage x) *
        (exp (x ^ 2) * scaleAverage x ^ 2) = scaleAverage x := by
      calc
        _ = (exp (-x ^ 2) * exp (x ^ 2)) * scaleAverage x := by
          field_simp [hA]
        _ = _ := by rw [he, one_mul]
    linear_combination -heq + 2 * x * poissonDensity f x * hterm

private theorem scaleAverage_bounds (x : ℝ) :
    exp (-x ^ 2) ≤ scaleAverage x ∧ scaleAverage x ≤ 1 := by
  have hi := (by fun_prop : Continuous fun t : ℝ => exp (-(t * x) ^ 2)).intervalIntegrable
    (μ := volume) 0 1
  constructor
  · have h := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi
        (fun t (ht : t ∈ Icc (0 : ℝ) 1) => show exp (-x ^ 2) ≤ exp (-(t * x) ^ 2) by
          apply exp_le_exp.mpr
          rw [mul_pow]
          have ht' : t ^ 2 ≤ 1 := by
            nlinarith only [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
          nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg x)])
    simpa only [scaleAverage, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      using h
  · have h := intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
        (fun t (_ : t ∈ Icc (0 : ℝ) 1) => show exp (-(t * x) ^ 2) ≤ 1 by
          exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    simpa only [scaleAverage, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      using h

private theorem poissonPrimitive_bounds {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {R M x : ℝ} {n : ℕ} (hx : x ∈ Icc 0 R) (hM : 0 ≤ M)
    (hfI : ∀ y ∈ Icc 0 R, 0 ≤ f y ∧ f y ≤ M * y ^ n) :
    0 ≤ poissonPrimitive f x ∧ poissonPrimitive f x ≤
      (2 / exp (-R ^ 2) ^ 2) * M * x ^ (n + 1) / (n + 1) := by
  let C : ℝ := (2 / exp (-R ^ 2) ^ 2) * M
  have hC : 0 ≤ C := by positivity
  have hD (z : ℝ) (hz : z ∈ Icc 0 R) :
      0 ≤ poissonDensity f z ∧ poissonDensity f z ≤ C * z ^ n := by
    let F : ℝ → ℝ :=
      fun t => 2 * t * exp ((t * z) ^ 2) * scaleAverage (t * z) ^ 2 * f (t * z)
    have hF : Continuous F := by
      have := hf.continuous
      have := contDiff_scaleAverage.continuous
      dsimp [F]
      fun_prop
    have htz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t * z ∈ Icc 0 z :=
      ⟨mul_nonneg ht.1 hz.1, mul_le_of_le_one_left hz.1 ht.2⟩
    constructor
    · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one ?_)
      intro t ht
      have hnonneg := (hfI (t * z) ⟨(htz t ht).1, (htz t ht).2.trans hz.2⟩).1
      change 0 ≤ 2 * t * exp ((t * z) ^ 2) * scaleAverage (t * z) ^ 2 * f (t * z)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.1)
        (exp_pos _).le) (sq_nonneg _)) hnonneg
    · have hI : (∫ t in (0 : ℝ)..1, F t) ≤ 2 * exp (z ^ 2) * (M * z ^ n) := by
        have hmono := intervalIntegral.integral_mono_on zero_le_one
          (hF.intervalIntegrable (μ := volume) _ _)
          (intervalIntegrable_const (c := 2 * exp (z ^ 2) * (M * z ^ n))) (fun t ht => by
            have htz' := htz t ht
            obtain ⟨hft0, hft⟩ := hfI (t * z) ⟨htz'.1, htz'.2.trans hz.2⟩
            have htE : exp ((t * z) ^ 2) ≤ exp (z ^ 2) :=
              exp_le_exp.mpr (pow_le_pow_left₀ htz'.1 htz'.2 _)
            have htA : scaleAverage (t * z) ^ 2 ≤ 1 := by
              simpa only [one_pow] using pow_le_pow_left₀
                (scaleAverage_pos (t * z)).le (scaleAverage_bounds (t * z)).2 2
            have htf : f (t * z) ≤ M * z ^ n :=
              hft.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ htz'.1 htz'.2 _) hM)
            dsimp [F]
            calc
              _ ≤ 2 * exp (z ^ 2) * 1 * (M * z ^ n) := by
                have ht2 : 2 * t ≤ 2 := by linarith [ht.2]
                gcongr
              _ = _ := by ring)
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hmono
      have hA : exp (-R ^ 2) ≤ scaleAverage z :=
        (exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ hz.1 hz.2 2))).trans
          (scaleAverage_bounds z).1
      have he : exp (-z ^ 2) * exp (z ^ 2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      calc
        poissonDensity f z ≤ exp (-z ^ 2) / scaleAverage z ^ 2 *
            (2 * exp (z ^ 2) * (M * z ^ n)) := mul_le_mul_of_nonneg_left hI (by positivity)
        _ = 2 / scaleAverage z ^ 2 * M * z ^ n := by
          calc
            _ = (exp (-z ^ 2) * exp (z ^ 2)) *
                (2 / scaleAverage z ^ 2 * M * z ^ n) := by ring
            _ = _ := by rw [he, one_mul]
        _ ≤ C * z ^ n := by
          dsimp [C]
          have hpow := pow_le_pow_left₀ (exp_pos _).le hA 2
          have hz' : 0 ≤ z ^ n := pow_nonneg hz.1 _
          gcongr
  have hi := (contDiff_poissonDensity hf).continuous.intervalIntegrable (μ := volume) 0 x
  refine ⟨intervalIntegral.integral_nonneg hx.1 ?_, ?_⟩
  · exact fun z hz => (hD z ⟨hz.1, hz.2.trans hx.2⟩).1
  · have hmono := intervalIntegral.integral_mono_on hx.1 hi
        ((by fun_prop : Continuous fun z : ℝ => C * z ^ n).intervalIntegrable _ _)
        (fun z hz => (hD z ⟨hz.1, hz.2.trans hx.2⟩).2)
    rw [intervalIntegral.integral_const_mul, integral_pow] at hmono
    simpa [poissonPrimitive, C, div_eq_mul_inv, mul_assoc] using hmono

-- Iterating the zero-initial-value Poisson operator gives the partial sums of the
-- eigenfunction series used at each finite level.
private noncomputable def volterraPower : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => poissonPrimitive (volterraPower n)

private theorem contDiff_volterraPower (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (volterraPower n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n hn => exact contDiff_poissonPrimitive hn

private theorem volterraPower_bounds (n : ℕ) {R x : ℝ} (hx : x ∈ Icc 0 R) :
    0 ≤ volterraPower n x ∧
      volterraPower n x ≤ ((2 / exp (-R ^ 2) ^ 2) * x) ^ n / n.factorial := by
  let B : ℝ := 2 / exp (-R ^ 2) ^ 2
  change 0 ≤ volterraPower n x ∧ volterraPower n x ≤ (B * x) ^ n / n.factorial
  induction n generalizing x with
  | zero => simp [volterraPower]
  | succ n hn =>
    have h := poissonPrimitive_bounds (contDiff_volterraPower n) hx
      (M := B ^ n / n.factorial) (by positivity) (fun y hy => by
        simpa only [mul_pow, div_mul_eq_mul_div] using hn hy)
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, pow_succ B]
    have hne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hne' : (n : ℝ) + 1 ≠ 0 := by positivity
    change B * (B ^ n / n.factorial) * x ^ (n + 1) / (↑n + 1) = _
    field_simp

private noncomputable def laplaceTest (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), q ^ j * volterraPower j x

private theorem contDiff_laplaceTest (q : ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (laplaceTest q n) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_volterraPower j)

private theorem one_le_laplaceTest {q R x : ℝ} (hq : 0 ≤ q) (hx : x ∈ Icc 0 R) (n : ℕ) :
    1 ≤ laplaceTest q n x := by
  induction n with
  | zero => simp [laplaceTest, volterraPower]
  | succ n hn =>
    rw [laplaceTest, Finset.sum_range_succ, ← laplaceTest]
    exact hn.trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg hq _) (volterraPower_bounds _ hx).1))

private theorem explosion_generator_laplaceTest (q : ℝ) (n : ℕ) (x : ℝ) :
    diffusionGenerator explosionDrift id (laplaceTest q (n + 1)) x = q * laplaceTest q n x := by
  have hsum (n : ℕ) :
      diffusionGenerator explosionDrift id (laplaceTest q n) x =
        ∑ j ∈ Finset.range n, q ^ (j + 1) * volterraPower j x := by
    induction n with
    | zero =>
      have h : laplaceTest q 0 = fun _ => 1 := by funext y; simp [laplaceTest, volterraPower]
      simp [h, diffusionGenerator]
    | succ n hn =>
      have hsum : laplaceTest q (n + 1) =
          fun y => laplaceTest q n y + q ^ (n + 1) * poissonPrimitive (volterraPower n) y := by
        funext y
        unfold laplaceTest
        rw [Finset.sum_range_succ]
        rfl
      have h1 : Differentiable ℝ (laplaceTest q n) :=
        (contDiff_laplaceTest q n).differentiable (by simp)
      have hd1 : Differentiable ℝ (deriv (laplaceTest q n)) :=
        ((contDiff_laplaceTest q n).of_le (by simp)).differentiable_deriv_two
      have h2 : Differentiable ℝ (poissonPrimitive (volterraPower n)) :=
        (contDiff_poissonPrimitive (contDiff_volterraPower n)).differentiable (by simp)
      have hd2 : Differentiable ℝ (deriv (poissonPrimitive (volterraPower n))) := by
        rw [deriv_poissonPrimitive (contDiff_volterraPower n)]
        exact (contDiff_poissonDensity (contDiff_volterraPower n)).differentiable (by simp)
      rw [Finset.sum_range_succ, ← hn,
        ← explosion_generator_poissonPrimitive (contDiff_volterraPower n)]
      unfold diffusionGenerator
      rw [hsum]
      have hd : deriv (fun y => laplaceTest q n y + q ^ (n + 1) *
          poissonPrimitive (volterraPower n) y) = fun y => deriv (laplaceTest q n) y +
            q ^ (n + 1) * deriv (poissonPrimitive (volterraPower n)) y := by
        funext y
        rw [deriv_fun_add (h1 y) ((h2 y).const_mul _), deriv_const_mul_field]
      rw [hd, deriv_fun_add (hd1 x) ((hd2 x).const_mul _), deriv_const_mul_field]
      ring
  simp only [hsum, laplaceTest, Finset.mul_sum, pow_succ]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem laplaceTest_residual_bound {q R x : ℝ} (hq : 0 ≤ q) (hx : x ∈ Icc 0 R) (n : ℕ) :
    |diffusionGenerator explosionDrift id (laplaceTest q (n + 1)) x -
        q * laplaceTest q (n + 1) x| ≤
      q * ((q * (2 / exp (-R ^ 2) ^ 2) * R) ^ (n + 1) / (n + 1).factorial) := by
  rw [explosion_generator_laplaceTest]
  have hsub : laplaceTest q (n + 1) x =
      laplaceTest q n x + q ^ (n + 1) * volterraPower (n + 1) x := by
    simp only [laplaceTest, Finset.sum_range_succ (n := n + 1)]
  rw [hsub]
  have hn := volterraPower_bounds (n + 1) hx
  rw [show q * laplaceTest q n x -
      q * (laplaceTest q n x + q ^ (n + 1) * volterraPower (n + 1) x) =
      -(q * (q ^ (n + 1) * volterraPower (n + 1) x)) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg hq (mul_nonneg (pow_nonneg hq _) hn.1))]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hn.2 (pow_nonneg hq _)).trans ?_) hq
  rw [← mul_div_assoc, ← mul_pow, ← mul_assoc]
  have hR := hx.2
  have hx0 := hx.1
  gcongr

section Stopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}

open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale
open Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
  (integrable_stoppedValue hittingAfter_mem_of_isClosed isStoppingTime_hittingAfter_of_isClosed)

private noncomputable def truncateTime (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (τ ω) (t : WithTop ℝ≥0)).untopA

private theorem coe_truncateTime (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    (truncateTime τ t ω : WithTop ℝ≥0) = min (τ ω) (t : WithTop ℝ≥0) := by
  rw [truncateTime, WithTop.untopA_eq_untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)), WithTop.coe_untop]

private theorem truncateTime_le (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    truncateTime τ t ω ≤ t := by
  exact WithTop.coe_le_coe.mp ((coe_truncateTime τ t ω).le.trans (min_le_right _ _))

private theorem continuous_truncateTime (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous fun t : ℝ≥0 => truncateTime τ t ω := by
  rcases eq_or_ne (τ ω) ⊤ with h | h
  · have hh (t : ℝ≥0) : truncateTime τ t ω = t := by
      apply WithTop.coe_injective
      rw [coe_truncateTime, h, min_eq_right le_top]
    exact continuous_id.congr (fun t => (hh t).symm)
  · lift τ ω to ℝ≥0 using h with r hr
    have hh (t : ℝ≥0) : truncateTime τ t ω = min r t := by
      apply WithTop.coe_injective
      rw [coe_truncateTime, ← hr, WithTop.coe_min]
    simpa only [hh] using
      (continuous_const.min continuous_id : Continuous fun t : ℝ≥0 => min r t)

private theorem integral_truncated_martingale_eq_zero {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hMc : ∀ ω, Continuous fun t => M t ω)
    (hM0 : ∀ ω, M 0 ω = 0) (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    (Integrable (fun ω => M (truncateTime τ t ω) ω) P) ∧
      (∫ ω, M (truncateTime τ t ω) ω ∂P) = 0 := by
  let ρ : Ω → WithTop ℝ≥0 := fun ω => min (τ ω) t
  have hρ : IsStoppingTime ℱ ρ := hτ.min_const t
  have hb ω : ρ ω ≤ t := min_le_right _ _
  have hI := integrable_stoppedValue hM hMc hρ hb
  have h := stoppedValue_ae_eq_condExp_of_le_of_continuous hM hMc
    (isStoppingTime_const ℱ 0) hρ (fun ω => by
      rw [show ρ ω = (truncateTime τ t ω : WithTop ℝ≥0) from (coe_truncateTime τ t ω).symm]
      exact WithTop.coe_le_coe.mpr (zero_le (a := truncateTime τ t ω))) hb
  have heq := (integral_congr_ae h).trans
    (integral_condExp (isStoppingTime_const ℱ (0 : ℝ≥0)).measurableSpace_le)
  exact ⟨hI, by simpa [stoppedValue, hM0, truncateTime, ρ, WithTop.untopA] using heq.symm⟩

private theorem stopped_dynkin {V A : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted ℱ V) (hVc : ∀ ω, Continuous fun t => V t ω)
    (hAc : ∀ ω, Continuous fun t => A t ω) (hA0 : ∀ ω, A 0 ω = 0)
    (hM : Martingale (fun t ω => V t ω - V 0 ω - A t ω) ℱ P)
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) {v C : ℝ}
    (hV0 : ∀ᵐ ω ∂P, V 0 ω = v) (hbound : ∀ᵐ ω ∂P, |V (truncateTime τ t ω) ω| ≤ C) :
    Integrable (fun ω => V (truncateTime τ t ω) ω) P ∧
      Integrable (fun ω => A (truncateTime τ t ω) ω) P ∧
      (∫ ω, V (truncateTime τ t ω) ω ∂P) =
        v + ∫ ω, A (truncateTime τ t ω) ω ∂P := by
  have hm := integral_truncated_martingale_eq_zero hM
    (fun ω => ((hVc ω).sub continuous_const).sub (hAc ω))
    (fun ω => by simp [hA0]) hτ t
  have hv : Integrable (fun ω => V (truncateTime τ t ω) ω) P :=
    Integrable.of_bound
      ((measurable_stoppedValue (hV.isStronglyProgressive_of_continuous hVc) (hτ.min_const t)).mono
        (hτ.min_const t).measurableSpace_le le_rfl).aestronglyMeasurable C
      (by simpa only [Real.norm_eq_abs] using hbound)
  have h0 : Integrable (V 0) P :=
    (integrable_const v).congr (show V 0 =ᵐ[P] (fun _ : Ω => v) from hV0).symm
  have ha : Integrable (fun ω => A (truncateTime τ t ω) ω) P := by
    convert (hv.sub h0).sub hm.1 using 1
    funext ω
    simp
  refine ⟨hv, ha, ?_⟩
  have hm' := hm.2
  change (∫ ω, ((fun ω => V (truncateTime τ t ω) ω) - V 0) ω -
    A (truncateTime τ t ω) ω ∂P) = 0 at hm'
  rw [integral_sub (hv.sub h0) ha] at hm'
  have hv0 : (∫ ω, ((fun ω => V (truncateTime τ t ω) ω) - V 0) ω ∂P) =
      (∫ ω, V (truncateTime τ t ω) ω ∂P) - v := by
    simp only [Pi.sub_apply]
    simpa only [integral_congr_ae hV0, integral_const, probReal_univ, smul_eq_mul, one_mul]
      using (integral_sub hv h0)
  rw [hv0] at hm'
  linarith

private theorem tendsto_truncateTime (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hω : τ ω ≠ ⊤) : ∀ᶠ n : ℕ in atTop, truncateTime τ (n : ℝ≥0) ω = (τ ω).untopA := by
  lift τ ω to ℝ≥0 using hω with t ht
  obtain ⟨N, hN⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [truncateTime, ← ht, min_eq_left (WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn)))]

private theorem measurable_truncateTime (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Measurable (truncateTime τ t) := (hτ.measurable'.min measurable_const).untopA

private theorem mean_hittingTime_of_dynkin {V A : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted ℱ V) (hVc : ∀ ω, Continuous fun t => V t ω)
    (hAc : ∀ ω, Continuous fun t => A t ω) (hA0 : ∀ ω, A 0 ω = 0)
    (hM : Martingale (fun t ω => V t ω - V 0 ω - A t ω) ℱ P)
    (hτ : IsStoppingTime ℱ τ) {v w c C : ℝ} (hc : 0 < c)
    (hV0 : ∀ᵐ ω ∂P, V 0 ω = v)
    (hVτ : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → V (τ ω).untopA ω = w)
    (hVbound : ∀ n : ℕ, ∀ᵐ ω ∂P, |V (truncateTime τ n ω) ω| ≤ C)
    (hA : ∀ n : ℕ, ∀ᵐ ω ∂P,
      A (truncateTime τ n ω) ω = c * (truncateTime τ n ω : ℝ)) :
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω => ((τ ω).untopA : ℝ)) P ∧
      (∫ ω, ((τ ω).untopA : ℝ) ∂P) = (w - v) / c := by
  have htm (n : ℕ) : Measurable fun ω => (truncateTime τ n ω : ℝ) :=
    (measurable_truncateTime hτ n).coe_nnreal_real
  have htI (n : ℕ) : Integrable (fun ω => (truncateTime τ n ω : ℝ)) P :=
    Integrable.of_bound (htm n).aestronglyMeasurable ↑n (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast truncateTime_le τ n ω)
  have heq (n : ℕ) : (∫ ω, V (truncateTime τ n ω) ω ∂P) =
      v + c * ∫ ω, (truncateTime τ n ω : ℝ) ∂P := by
    rw [(stopped_dynkin hV hVc hAc hA0 hM hτ n hV0 (hVbound n)).2.2,
      integral_congr_ae (hA n), integral_const_mul]
  have hE (n : ℕ) : (∫ ω, (truncateTime τ n ω : ℝ) ∂P) ≤ (C - v) / c := by
    have h := integral_mono_ae (stopped_dynkin hV hVc hAc hA0 hM hτ n hV0 (hVbound n)).1
      (integrable_const C) ((hVbound n).mono fun ω h => (le_abs_self _).trans h)
    rw [heq n, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    exact (le_div_iff₀ hc).2 (by linarith)
  let T : Ω → ℝ≥0∞ := τ
  have hl (n : ℕ) : (∫⁻ ω, min (T ω) (n : ℝ≥0∞) ∂P) =
      ENNReal.ofReal (∫ ω, (truncateTime τ n ω : ℝ) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (htI n) (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    apply lintegral_congr
    intro ω
    rw [ENNReal.ofReal_coe_nnreal]
    exact (coe_truncateTime τ n ω).symm
  have hmeas : Measurable T := hτ.measurable'
  have hTs : ∀ ω, (⨆ n : ℕ, min (T ω) n) = T ω := by
    intro ω
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hlin : (∫⁻ ω, T ω ∂P) ≤ ENNReal.ofReal ((C - v) / c) := by
    calc
      _ = ∫⁻ ω, ⨆ n : ℕ, min (T ω) (n : ℝ≥0∞) ∂P := lintegral_congr (fun ω => (hTs ω).symm)
      _ = ⨆ n : ℕ, ∫⁻ ω, min (T ω) (n : ℝ≥0∞) ∂P :=
        lintegral_iSup (fun _ => hmeas.min measurable_const)
          (fun _ _ hnj ω => min_le_min_left (T ω) (Nat.cast_le.mpr hnj))
      _ ≤ _ := iSup_le fun n => (hl n).trans_le (ENNReal.ofReal_le_ofReal (hE n))
  have hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_lt_top hmeas (hlin.trans_lt ENNReal.ofReal_lt_top).ne
    |>.mono fun _ h => h.ne
  have hint : Integrable (fun ω => ((τ ω).untopA : ℝ)) P := by
    refine ⟨hτ.measurable'.untopA.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    have hcongr : (fun ω => ENNReal.ofReal ((τ ω).untopA : ℝ)) =ᵐ[P] T := by
      filter_upwards [hf] with ω hω
      rw [ENNReal.ofReal_coe_nnreal]
      change ((τ ω).untopA : WithTop ℝ≥0) = τ ω
      rw [WithTop.untopA_eq_untop hω, WithTop.coe_untop]
    rw [lintegral_congr_ae hcongr]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have htv := tendsto_integral_of_dominated_convergence (fun _ => C)
    (F := fun n ω => V (truncateTime τ (n : ℝ≥0) ω) ω)
    (f := fun _ => w)
    (fun n => (stopped_dynkin hV hVc hAc hA0 hM hτ n hV0 (hVbound n)).1.aestronglyMeasurable)
    (integrable_const C)
    (fun n => (hVbound n).mono fun ω h => by simpa only [Real.norm_eq_abs] using h)
    (by
      filter_upwards [hf, hVτ] with ω hω hw
      exact tendsto_const_nhds.congr' ((tendsto_truncateTime τ ω hω).mono fun n hn => by
        change w = V (truncateTime τ (n : ℝ≥0) ω) ω
        rw [hn, hw hω]))
  have htt := tendsto_integral_of_dominated_convergence (fun ω => ((τ ω).untopA : ℝ))
    (F := fun n ω => (truncateTime τ (n : ℝ≥0) ω : ℝ))
    (f := fun ω => ((τ ω).untopA : ℝ))
    (fun n => (htm n).aestronglyMeasurable) hint
    (fun n => hf.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      have hb : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
        rw [WithTop.untopA_eq_untop hω, WithTop.coe_untop]
      exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (by
        rw [coe_truncateTime, hb]
        exact min_le_left _ _)))
    (by
      filter_upwards [hf] with ω hω
      exact tendsto_const_nhds.congr' ((tendsto_truncateTime τ ω hω).mono fun n hn => by
        change ((τ ω).untopA : ℝ) = (truncateTime τ (n : ℝ≥0) ω : ℝ)
        rw [hn]))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at htv
  simp only [heq] at htv
  have hvw := tendsto_nhds_unique htv ((htt.const_mul c).const_add v)
  exact ⟨hf, hint, (eq_div_iff hc.ne').2 (by linarith)⟩

private theorem integral_discount_rate (q a b : ℝ) :
    (∫ s in a..b, q * exp (-(q * s))) = exp (-(q * a)) - exp (-(q * b)) := by
  have hc : Continuous (fun s : ℝ => q * exp (-(q * s))) := by fun_prop
  have hd (s : ℝ) : HasDerivAt (fun s => -exp (-(q * s))) (q * exp (-(q * s))) s := by
    convert (((hasDerivAt_id' s).const_mul q).neg.exp).neg using 1
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  ring

private theorem truncateTime_min {t s : ℝ≥0} (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hst : s ≤ t) : truncateTime τ s ω = min (truncateTime τ t ω) s := by
  apply WithTop.coe_injective
  rw [WithTop.coe_min, coe_truncateTime, coe_truncateTime, min_assoc,
    min_eq_right (WithTop.coe_le_coe.2 hst)]

private theorem integral_discounted_truncated_martingale_eq_zero {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hMc : ∀ ω, Continuous fun t => M t ω)
    (hM0 : ∀ ω, M 0 ω = 0) (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) {q B : ℝ} (hq : 0 < q)
    (hB : ∀ s ≤ t, ∀ ω, |M s ω| ≤ B) :
    let Q (ω : Ω) := exp (-(q * (truncateTime τ t ω : ℝ))) * M (truncateTime τ t ω) ω +
      ∫ s in (0 : ℝ)..(truncateTime τ t ω : ℝ),
        q * exp (-(q * s)) * M (Real.toNNReal s) ω
    Integrable Q P ∧ (∫ ω, Q ω ∂P) = 0 := by
  let e (s : ℝ) := exp (-(q * s))
  let M' (s : ℝ) (ω : Ω) := M (truncateTime τ (Real.toNNReal s) ω) ω
  let W (s : ℝ) (ω : Ω) := q * e s * M' s ω
  have hWc ω : Continuous fun s => W s ω := by
    have hc : Continuous fun s : ℝ => q * e s := by dsimp [e]; fun_prop
    exact hc.mul ((hMc ω).comp ((continuous_truncateTime τ ω).comp continuous_real_toNNReal))
  have hMm : Measurable (Function.uncurry M) := measurable_uncurry_of_continuous_of_measurable
    hMc fun s => (hM.stronglyAdapted.stronglyMeasurable (i := s)).measurable
  have hWm : Measurable (Function.uncurry W) := by
    have ht : Measurable fun p : ℝ × Ω => truncateTime τ (Real.toNNReal p.1) p.2 :=
      (hτ.measurable'.comp measurable_snd |>.min
        ((measurable_real_toNNReal.comp measurable_fst).withTop_coe)).untopA
    exact ((by fun_prop : Measurable fun s : ℝ => q * e s).comp measurable_fst).mul
      (hMm.comp (ht.prodMk measurable_snd))
  have hWI : Integrable (Function.uncurry W) ((volume.restrict (Ioc 0 (t : ℝ))).prod P) := by
    refine Integrable.of_bound hWm.aestronglyMeasurable (q * B) ?_
    change ∀ᵐ p ∂((volume.restrict (Ioc 0 (t : ℝ))).prod P),
      p ∈ {p | ‖Function.uncurry W p‖ ≤ q * B}
    rw [Measure.ae_prod_mem_iff_ae_ae_mem]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine ae_of_all _ fun ω => ?_
      have hst := Real.toNNReal_le_iff_le_coe.2 hs.2
      have hMs := hB _ ((truncateTime_le τ _ ω).trans hst) ω
      have he : e s ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hq.le hs.1.le))
      have he0 : 0 < e s := exp_pos _
      change ‖q * e s * M' s ω‖ ≤ q * B
      simp only [M', Real.norm_eq_abs, abs_mul, abs_of_pos hq, abs_of_pos he0]
      calc
        _ ≤ q * (1 : ℝ) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left he hq.le) hMs (abs_nonneg _)
            (mul_nonneg hq.le zero_le_one)
        _ = _ := by ring
    · exact measurableSet_le hWm.norm measurable_const
  have hF (ω : Ω) :
      e (t : ℝ) * M (truncateTime τ t ω) ω + (∫ s in (0 : ℝ)..(t : ℝ), W s ω) =
      e (truncateTime τ t ω : ℝ) * M (truncateTime τ t ω) ω +
        ∫ s in (0 : ℝ)..(truncateTime τ t ω : ℝ),
          q * e s * M (Real.toNNReal s) ω := by
    let u := truncateTime τ t ω
    have hu := truncateTime_le τ t ω
    have h1 : (∫ s in (0 : ℝ)..(u : ℝ), W s ω) =
        ∫ s in (0 : ℝ)..(u : ℝ), q * e s * M (Real.toNNReal s) ω := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (NNReal.coe_nonneg u)]
      intro s hs
      have hs' := Real.toNNReal_le_iff_le_coe.2 hs.2
      have hs'' : Real.toNNReal s ≤ truncateTime τ t ω := hs'
      simp only [W, M', truncateTime_min τ ω (hs'.trans hu), min_eq_right hs'']
    have h2 : (∫ s in (u : ℝ)..(t : ℝ), W s ω) =
        (e (u : ℝ) - e (t : ℝ)) * M u ω := by
      rw [← integral_discount_rate, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (NNReal.coe_le_coe.2 hu)]
      intro s hs
      have hlow : truncateTime τ t ω ≤ Real.toNNReal s := by
        rw [← Real.toNNReal_coe (r := truncateTime τ t ω)]
        exact Real.toNNReal_mono hs.1
      have hhigh : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
      simp only [W, M', truncateTime_min τ ω hhigh, min_eq_left hlow, e]
      rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hWc ω).intervalIntegrable 0 (u : ℝ)) ((hWc ω).intervalIntegrable (u : ℝ) (t : ℝ)), h1, h2]
    ring
  have hI := integral_truncated_martingale_eq_zero hM hMc hM0 hτ t
  have hWI' : Integrable (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), W s ω) P := by
    simpa only [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), Function.uncurry]
      using hWI.integral_prod_right
  have hWint : (∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), W s ω) ∂P) = 0 := by
    simp only [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    rw [← integral_integral_swap hWI]
    have hw (s : ℝ) : (∫ ω, W s ω ∂P) = 0 := by
      rw [show W s = fun ω => (q * e s) * M' s ω from rfl, integral_const_mul]
      rw [(integral_truncated_martingale_eq_zero hM hMc hM0 hτ (Real.toNNReal s)).2, mul_zero]
    simp only [hw, integral_zero]
  refine ⟨((hI.1.const_mul (e (t : ℝ))).add hWI').congr (ae_of_all _ hF), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ hF), integral_add (hI.1.const_mul _ ) hWI',
    integral_const_mul, hI.2, hWint, mul_zero, add_zero]

-- Discounted optional stopping bounds the transform error by the generator residual
-- divided by the discount rate.
private theorem discounted_dynkin_bound {V D : ℝ≥0 → Ω → ℝ}
    (hVa : StronglyAdapted ℱ V)
    (hVc : ∀ ω, Continuous fun t => V t ω) (hDc : ∀ ω, Continuous fun t => D t ω)
    (hM : Martingale (fun t ω => V t ω - V 0 ω -
      ∫ s in (0 : ℝ)..(t : ℝ), D (Real.toNNReal s) ω) ℱ P)
    (hτ : IsStoppingTime ℱ τ) {v w q B ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε)
    (hV0 : ∀ᵐ ω ∂P, V 0 ω = v) (hVτ : ∀ᵐ ω ∂P, τ ω ≠ ⊤ ∧ V (τ ω).untopA ω = w)
    (hB : ∀ t ω, |V t ω| ≤ B ∧ |D t ω| ≤ B)
    (hres : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → |D t ω - q * V t ω| ≤ ε) :
    |w * (∫ ω, exp (-(q * ((τ ω).untopA : ℝ))) ∂P) - v| ≤ ε / q := by
  let e (t : ℝ) := exp (-(q * t))
  have hEc : Continuous e := by dsimp [e]; fun_prop
  have hE t (ht : 0 ≤ t) : 0 ≤ e t ∧ e t ≤ 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hq.le ht))⟩
  let A (t : ℝ) (ω : Ω) := ∫ s in (0 : ℝ)..t, D (Real.toNNReal s) ω
  have hA (ω : Ω) (t : ℝ) : HasDerivAt (fun t => A t ω) (D (Real.toNNReal t) ω) t :=
    (((hDc ω).comp continuous_real_toNNReal).integral_hasStrictDerivAt 0 t).hasDerivAt
  let M (t : ℝ≥0) (ω : Ω) := V t ω - V 0 ω - A (t : ℝ) ω
  have hM0 (ω : Ω) : M 0 ω = 0 := by simp [M, A]
  have hMc (ω : Ω) : Continuous fun t => M t ω :=
    ((hVc ω).sub continuous_const).sub
      ((continuous_iff_continuousAt.2 fun t => (hA ω t).continuousAt).comp NNReal.continuous_coe)
  have hMb (t s : ℝ≥0) (hst : s ≤ t) (ω : Ω) : |M s ω| ≤ B + B + B * (t : ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (s : ℝ)) (C := B)
      (f := fun r => D (Real.toNNReal r) ω) (fun r _ => by
        rw [Real.norm_eq_abs]
        exact (hB _ _).2)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s ω).1
    have hs : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    calc
      _ ≤ |V s ω - V 0 ω| + |A (s : ℝ) ω| := abs_sub _ _
      _ ≤ (B + B) + B * (s : ℝ) :=
        add_le_add ((abs_sub _ _).trans (add_le_add (hB _ _).1 (hB _ _).1)) h
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hs hB0) _
  have hparts (ω : Ω) (t : ℝ≥0) :
      (∫ s in (0 : ℝ)..(t : ℝ), e s * D (Real.toNNReal s) ω - q * e s * A s ω) =
        e (t : ℝ) * A (t : ℝ) ω := by
    have hdiff (s : ℝ) : HasDerivAt (fun s => e s * A s ω)
        (e s * D (Real.toNNReal s) ω - q * e s * A s ω) s := by
      have hd : HasDerivAt e (-q * e s) s := by
        convert (((hasDerivAt_id' s).const_mul q).neg.exp) using 1
        simp only [e, Pi.neg_apply]
        ring
      exact (hd.mul (hA ω s)).congr_deriv (by ring)
    have hc : Continuous fun s : ℝ => e s * D (Real.toNNReal s) ω - q * e s * A s ω := by
      have := (hDc ω).comp continuous_real_toNNReal
      have := continuous_iff_continuousAt.2 fun t => (hA ω t).continuousAt
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdiff s)
      (hc.intervalIntegrable _ _)]
    simp [A]
  have hpoint (ω : Ω) (t : ℝ≥0) :
      e (t : ℝ) * M t ω + (∫ s in (0 : ℝ)..(t : ℝ), q * e s * M (Real.toNNReal s) ω) =
        (e (t : ℝ) * V t ω - V 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), e s * (D (Real.toNNReal s) ω - q * V (Real.toNNReal s) ω) := by
    have he : Continuous (fun s : ℝ => q * e s) := continuous_const.mul hEc
    have hv := (hVc ω).comp continuous_real_toNNReal
    have hd := (hDc ω).comp continuous_real_toNNReal
    have ha : Continuous fun t => A t ω :=
      continuous_iff_continuousAt.2 fun t => (hA ω t).continuousAt
    have hAI (s : ℝ) (hs : s ∈ uIcc 0 (t : ℝ)) : A (Real.toNNReal s : ℝ) ω = A s ω := by
      rw [uIcc_of_le (NNReal.coe_nonneg _)] at hs
      rw [Real.coe_toNNReal _ hs.1]
    have hM_eq : (∫ s in (0 : ℝ)..(t : ℝ), q * e s * M (Real.toNNReal s) ω) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          q * e s * V (Real.toNNReal s) ω - q * e s * V 0 ω - q * e s * A s ω := by
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [M, hAI s hs]
      ring
    have hIV : IntervalIntegrable (fun s => q * e s * V (Real.toNNReal s) ω)
        volume 0 (t : ℝ) := (he.mul hv).intervalIntegrable _ _
    have hI0 : IntervalIntegrable (fun s => q * e s * V 0 ω)
        volume 0 (t : ℝ) := (he.mul continuous_const).intervalIntegrable _ _
    have hIA : IntervalIntegrable (fun s => q * e s * A s ω)
        volume 0 (t : ℝ) := (he.mul ha).intervalIntegrable _ _
    have hID : IntervalIntegrable (fun s => e s * D (Real.toNNReal s) ω)
        volume 0 (t : ℝ) := (hEc.mul hd).intervalIntegrable _ _
    rw [hM_eq, intervalIntegral.integral_sub (hIV.sub hI0) hIA,
      intervalIntegral.integral_sub hIV hI0, intervalIntegral.integral_mul_const]
    have hEval : (∫ s in (0 : ℝ)..(t : ℝ), q * e s) = 1 - e (t : ℝ) := by
      simpa [e] using integral_discount_rate q 0 (t : ℝ)
    rw [hEval]
    have hp := hparts ω t
    rw [intervalIntegral.integral_sub hID hIA] at hp
    have hd_eq : (∫ s in (0 : ℝ)..(t : ℝ),
        e s * (D (Real.toNNReal s) ω - q * V (Real.toNNReal s) ω)) =
        (∫ s in (0 : ℝ)..(t : ℝ), e s * D (Real.toNNReal s) ω) -
        (∫ s in (0 : ℝ)..(t : ℝ), q * e s * V (Real.toNNReal s) ω) := by
      rw [← intervalIntegral.integral_sub hID hIV]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [hd_eq]
    dsimp only [M]
    linear_combination hp
  have hfin (n : ℕ) : |(∫ ω, e (truncateTime τ n ω : ℝ) * V (truncateTime τ n ω) ω ∂P) - v| ≤
      ε / q := by
    let u := truncateTime τ (n : ℝ≥0)
    let J (ω : Ω) := ∫ s in (0 : ℝ)..(u ω : ℝ),
      e s * (D (Real.toNNReal s) ω - q * V (Real.toNNReal s) ω)
    have h := integral_discounted_truncated_martingale_eq_zero (M := M) hM hMc hM0 hτ (n : ℝ≥0) hq
      (fun s hs ω => hMb n s hs ω)
    have heq (ω : Ω) := hpoint ω (u ω)
    have hVm : Measurable (fun ω => V (u ω) ω) := by
      have hA' : Measurable (Function.uncurry V) :=
        measurable_uncurry_of_continuous_of_measurable hVc fun t =>
          (hVa.stronglyMeasurable (i := t)).measurable
      exact hA'.comp ((measurable_truncateTime hτ n).prodMk measurable_id)
    have hI : Integrable (fun ω => e (u ω : ℝ) * V (u ω) ω) P :=
      Integrable.of_bound ((hEc.measurable.comp
        (measurable_truncateTime hτ n).coe_nnreal_real).mul hVm).aestronglyMeasurable B
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hE _ (NNReal.coe_nonneg _)).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hE _ (NNReal.coe_nonneg _)).2).trans
            (hB _ _).1)
    have h0 : Integrable (V 0) P :=
      (integrable_const v).congr (show V 0 =ᵐ[P] (fun _ : Ω => v) from hV0).symm
    have hJ : Integrable J P := by
      convert (hI.sub h0).sub h.1 using 1
      funext ω
      change J ω = e (u ω : ℝ) * V (u ω) ω - V 0 ω -
        (e (u ω : ℝ) * M (u ω) ω + ∫ s in (0 : ℝ)..(u ω : ℝ),
          q * e s * M (Real.toNNReal s) ω)
      dsimp only [J]
      linarith [heq ω]
    have hJb : ∀ᵐ ω ∂P, |J ω| ≤ ε / q := by
      filter_upwards [hres] with ω hω
      have hu : ∀ s ∈ Ioc 0 (u ω : ℝ),
          |e s * (D (Real.toNNReal s) ω - q * V (Real.toNNReal s) ω)| ≤ e s * ε := by
        intro s hs
        have hs' := Real.toNNReal_le_iff_le_coe.2 hs.2
        have hb := (WithTop.coe_le_coe.2 hs').trans
          ((coe_truncateTime τ n ω).le.trans (min_le_left _ _))
        rw [abs_mul, abs_of_nonneg (hE _ hs.1.le).1]
        exact mul_le_mul_of_nonneg_left (hω _ hb) (hE _ hs.1.le).1
      have hEb : ∫ s in (0 : ℝ)..(u ω : ℝ), e s * ε ≤ ε / q := by
        rw [intervalIntegral.integral_mul_const]
        have hEval : q * (∫ s in (0 : ℝ)..(u ω : ℝ), e s) = 1 - e (u ω : ℝ) := by
          rw [← intervalIntegral.integral_const_mul]
          simpa [e] using integral_discount_rate q 0 (u ω : ℝ)
        apply (le_div_iff₀ hq).2
        calc
          _ = ε * (q * ∫ s in (0 : ℝ)..(u ω : ℝ), e s) := by ring
          _ ≤ ε := by
            rw [hEval]
            exact mul_le_of_le_one_right hε (sub_le_self _ (hE _ (NNReal.coe_nonneg _)).1)
      have hi : IntervalIntegrable (fun s : ℝ => e s * ε) volume 0 (u ω : ℝ) :=
        (hEc.mul continuous_const).intervalIntegrable _ _
      have hmono := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun s => e s * (D (Real.toNNReal s) ω - q * V (Real.toNNReal s) ω))
        (NNReal.coe_nonneg (u ω)) (ae_of_all _ fun s hs => by
          simpa only [Real.norm_eq_abs] using hu s hs) hi
      rw [Real.norm_eq_abs] at hmono
      exact hmono.trans hEb
    have hEq : (∫ ω, e (u ω : ℝ) * V (u ω) ω ∂P) - v = ∫ ω, J ω ∂P := by
      have h' := (integral_congr_ae (ae_of_all _ fun ω => heq ω)).symm.trans h.2
      change (∫ ω, ((fun ω => e (u ω : ℝ) * V (u ω) ω) - V 0) ω - J ω ∂P) = 0 at h'
      rw [integral_sub (hI.sub h0) hJ] at h'
      simp only [Pi.sub_apply] at h'
      rw [integral_sub hI h0, integral_congr_ae hV0, integral_const, probReal_univ,
        smul_eq_mul, one_mul] at h'
      linarith
    rw [hEq]
    exact abs_integral_le_integral_abs.trans (by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono_ae hJ.abs (integrable_const _) hJb)
  have hVmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => e (truncateTime τ n ω : ℝ) * V (truncateTime τ n ω) ω) P := by
    intro n
    have hVjoint := measurable_uncurry_of_continuous_of_measurable hVc fun t =>
      (hVa.stronglyMeasurable (i := t)).measurable
    exact ((hEc.measurable.comp (measurable_truncateTime hτ n).coe_nnreal_real).mul
      (hVjoint.comp ((measurable_truncateTime hτ n).prodMk measurable_id))).aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => B)
    (F := fun (n : ℕ) ω => e (truncateTime τ n ω : ℝ) * V (truncateTime τ n ω) ω)
    (f := fun ω => e ((τ ω).untopA : ℝ) * w) hVmeas (integrable_const B)
    (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hE _ (NNReal.coe_nonneg _)).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hE _ (NNReal.coe_nonneg _)).2).trans (hB _ _).1)
    (hVτ.mono fun ω hω => tendsto_const_nhds.congr'
      ((tendsto_truncateTime τ ω hω.1).mono fun n hn => by
        change _ = e (truncateTime τ n ω : ℝ) * V (truncateTime τ n ω) ω
        rw [hn, hω.2]))
  have hlim' := (hlim.sub_const v).abs
  have h := le_of_tendsto' hlim' hfin
  simpa only [e, mul_comm _ w, integral_const_mul] using h

end Stopping

private theorem continuous_diffusionGenerator {b a f : ℝ → ℝ}
    (hb : Continuous b) (ha : Continuous a) (hf : ContDiff ℝ 2 f) :
    Continuous (diffusionGenerator b a f) :=
  ((ha.div_const _).mul ((hf.deriv' (n := 1)).continuous_deriv_one)).add
    (hb.mul (hf.continuous_deriv (by norm_num)))

private theorem compactSupport_diffusionGenerator {b a f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (diffusionGenerator b a f) :=
  (hf.deriv.deriv.mul_left (f := fun x => a x / 2)).add (hf.deriv.mul_left (f := b))

private theorem continuous_extendTest {f : ℝ → ℝ} (hf : Continuous f) (hK : HasCompactSupport f) :
    Continuous (extendTest f) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases eq_or_ne y ⊤ with rfl | hy
  · obtain ⟨B, hB⟩ := hK.bddAbove
    have hzero : extendTest f =ᶠ[𝓝 (⊤ : ℝ≥0∞)] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := max B 0))] with z hz
      rcases eq_or_ne z ⊤ with rfl | hzt
      · simp [extendTest]
      · have hz' : max B 0 < z.toReal := (ENNReal.ofReal_lt_iff_lt_toReal
          (le_max_right B 0) hzt).mp hz
        have hzf : f z.toReal = 0 := by
          by_contra hne
          exact (not_le_of_gt ((le_max_left B 0).trans_lt hz'))
            (hB (by exact subset_tsupport f hne))
        simp [extendTest, hzt, hzf]
    have h := (continuousAt_const : ContinuousAt (fun _ : ℝ≥0∞ => (0 : ℝ)) ⊤)
    simpa [extendTest] using h.congr hzero.symm
  · have hnear : ∀ᶠ z : ℝ≥0∞ in 𝓝 y, z ≠ ⊤ := ENNReal.isOpen_ne_top.mem_nhds hy
    exact (hf.continuousAt.comp (ENNReal.continuousAt_toReal hy)).congr
      (hnear.mono fun z hz => by simp [extendTest, hz])

private theorem exists_compactTest_eq {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ f' : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f' ∧ HasCompactSupport f' ∧
      ∀ x ∈ Icc 0 R, f' =ᶠ[𝓝 x] f := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  refine ⟨fun x => χ x * f x, χ.contDiff.mul hf, χ.hasCompactSupport.mul_right, fun x hx => ?_⟩
  have hm : x ∈ Metric.ball (0 : ℝ) χ.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    change x < R + 1
    linarith [hx.2]
  filter_upwards [Metric.isOpen_ball.mem_nhds hm] with y hy
  rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

private theorem diffusionGenerator_congr {b a f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    diffusionGenerator b a f x = diffusionGenerator b a g x := by
  simp only [diffusionGenerator, h.deriv_eq, h.deriv.deriv_eq]

section Hitting

open Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
  (hittingAfter_mem_of_isClosed isStoppingTime_hittingAfter_of_isClosed)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ≥0∞}

private theorem at_hitting {E : Type*} [TopologicalSpace E] [T1Space E]
    {Z : ℝ≥0 → Ω → E} {ω : Ω} {b : E} (hpath : Continuous fun t => Z t ω)
    (h : hittingAfter Z {b} 0 ω ≠ ⊤) : Z (hittingAfter Z {b} 0 ω).untopA ω = b := by
  classical
  have hex : ∃ j, (0 : ℝ≥0) ≤ j ∧ Z j ω ∈ ({b} : Set E) := by
    by_contra! hnone
    exact h (hittingAfter_eq_top_iff.2 hnone)
  have hS : IsClosed {i | (0 : ℝ≥0) ≤ i ∧ Z i ω ∈ ({b} : Set E)} :=
    isClosed_Ici.inter (isClosed_singleton.preimage hpath)
  have hmem := hS.csInf_mem hex ⟨0, fun _ hj => hj.1⟩
  rw [hittingAfter, ite_eq_left hex]
  simpa only [WithTop.untopA, WithTop.untopD_coe, mem_singleton_iff] using hmem.2

private theorem isStoppingTime_hittingENNReal {Y : ℝ≥0 → Ω → ℝ≥0∞}
    (hYa : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous fun t => Y t ω) (b : ℝ≥0∞) :
    IsStoppingTime ℱ (hittingAfter Y {b} 0) := by
  let e := ENNReal.orderIsoUnitIntervalBirational
  have hc : Continuous fun x => (e x : ℝ) := continuous_subtype_val.comp e.continuous
  have hinj : Function.Injective fun x => (e x : ℝ) := Subtype.val_injective.comp e.injective
  let Z (t : ℝ≥0) (ω : Ω) := (e (Y t ω) : ℝ)
  have heq : hittingAfter Z {(e b : ℝ)} 0 = hittingAfter Y {b} 0 := by
    funext ω
    have h (t : ℝ≥0) : Z t ω ∈ ({(e b : ℝ)} : Set ℝ) ↔ Y t ω ∈ ({b} : Set ℝ≥0∞) := by
      simpa only [mem_singleton_iff] using hinj.eq_iff (a := Y t ω) (b := b)
    have hs : {t : ℝ≥0 | 0 ≤ t ∧ Z t ω ∈ ({(e b : ℝ)} : Set ℝ)} =
        {t : ℝ≥0 | 0 ≤ t ∧ Y t ω ∈ ({b} : Set ℝ≥0∞)} := by
      ext t
      simp only [mem_ofPred_eq, h]
    have hExists : (∃ t : ℝ≥0, 0 ≤ t ∧ Z t ω ∈ ({(e b : ℝ)} : Set ℝ)) ↔
        ∃ t : ℝ≥0, 0 ≤ t ∧ Y t ω ∈ ({b} : Set ℝ≥0∞) := by
      constructor <;> rintro ⟨t, ht, hb⟩
      · exact ⟨t, ht, (h t).1 hb⟩
      · exact ⟨t, ht, (h t).2 hb⟩
    rw [hittingAfter, hittingAfter, hExists, hs]
  rw [← heq]
  exact isStoppingTime_hittingAfter_of_isClosed
    (fun t => (hc.comp_stronglyMeasurable (hYa t)).measurable)
    (fun ω => hc.comp (hYc ω)) isClosed_singleton 0

private theorem le_before_hitting {E : Type*} [LinearOrder E] [DenselyOrdered E]
    [TopologicalSpace E] [T1Space E] [OrderClosedTopology E] {Z : ℝ≥0 → Ω → E} {ω : Ω} {b : E}
    (hpath : Continuous fun t => Z t ω) (h0 : Z 0 ω ≤ b) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ hittingAfter Z {b} 0 ω) : Z t ω ≤ b := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · by_contra! hb
    obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc (zero_le (a := t)) hpath.continuousOn
      (show b ∈ Icc (Z 0 ω) (Z t ω) from ⟨h0, hb.le⟩)
    exact (ht'.trans_le ((hittingAfter_le_of_mem hs.1 hsb).trans (WithTop.coe_le_coe.2 hs.2))).false
  · have h' : hittingAfter Z {b} 0 ω ≠ ⊤ := ht' ▸ WithTop.coe_ne_top
    have hv := at_hitting hpath h'
    rw [← ht'] at hv
    simpa only [WithTop.untopA, WithTop.untopD_coe] using hv.le

private theorem integral_eq_mul_time {ω : Ω} {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0}
    {a : ℝ → ℝ} {c : ℝ}
    (h : ∀ s ∈ Icc 0 (truncateTime τ t ω : ℝ), a s = c) :
    ∫ s in (0 : ℝ)..(truncateTime τ t ω : ℝ), a s = c * (truncateTime τ t ω : ℝ) := by
  calc
    _ = ∫ _ in (0 : ℝ)..(truncateTime τ t ω : ℝ), c :=
      intervalIntegral.integral_congr (by rwa [uIcc_of_le (NNReal.coe_nonneg _)])
    _ = _ := by simp [mul_comm]

private theorem mean_sweep_level {α R : ℝ} (hα : 0 < α) (hR : 0 < R)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ P X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hL : ∀ y ∈ Icc 0 R, (1 - y / √α) * diffusionGenerator explosionDrift id f y = 1) :
    let τ := hittingAfter (fun t ω => √α * X t ω) {R} 0
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω => ((τ ω).untopA : ℝ)) P ∧
      (∫ ω, ((τ ω).untopA : ℝ) ∂P) = (f R - f 0) / √α := by
  let Z (t : ℝ≥0) (ω : Ω) := √α * X t ω
  let τ := hittingAfter Z {R} 0
  change (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω => ((τ ω).untopA : ℝ)) P ∧ _
  have hZc ω : Continuous fun t => Z t ω := continuous_const.mul (hX.2.1 ω)
  have hZa : StronglyAdapted ℱ Z := fun t =>
    (show Continuous fun x : ℝ => √α * x by fun_prop).comp_stronglyMeasurable (hX.2.2.1 t)
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_hittingAfter_of_isClosed hZa.adapted hZc isClosed_singleton 0
  let V (t : ℝ≥0) (ω : Ω) := f (Z t ω)
  let L : ℝ → ℝ := diffusionGenerator (conditionedSweepDrift α 0) (fun x => x * (1 - x))
    (fun x => f (√α * x))
  let A (t : ℝ≥0) (ω : Ω) := ∫ s in (0 : ℝ)..(t : ℝ), L (X (Real.toNNReal s) ω)
  have hLc : Continuous L := by
    unfold L
    have h := continuous_diffusionGenerator contDiff_explosionDrift.continuous continuous_id
      (hf.of_le (by simp))
    have hEq : (diffusionGenerator (conditionedSweepDrift α 0) (fun x => x * (1 - x))
        (fun x => f (√α * x))) =
        fun x => √α * ((1 - x) * diffusionGenerator explosionDrift id f (√α * x)) :=
      funext (recessive_generator_rescale hα f)
    rw [hEq]
    fun_prop
  have hA ω : Continuous fun t : ℝ≥0 => A t ω :=
    (intervalIntegral.continuous_primitive (fun a b =>
      (hLc.comp ((hX.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  have hV : StronglyAdapted ℱ V := fun t => hf.continuous.comp_stronglyMeasurable (hZa t)
  have hM : Martingale (fun t ω => V t ω - V 0 ω - A t ω) ℱ P :=
    hX.2.2.2 (fun x => f (√α * x)) ((hf.of_le (by simp)).comp (by fun_prop))
  have hpre : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω ∈ Icc 0 R := by
    filter_upwards [hX0] with ω hω
    intro t ht
    exact ⟨mul_nonneg (sqrt_nonneg α) (hX.1 t ω).1,
      le_before_hitting (hZc ω) (by simp [Z, hω, hR.le]) ht⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuous.continuousOn
    (s := Icc (0 : ℝ) R))
  apply mean_hittingTime_of_dynkin hV (fun ω => hf.continuous.comp (hZc ω)) hA
    (fun ω => by simp [A]) hM hτ (sqrt_pos.2 hα) (v := f 0) (w := f R) (C := C)
  · exact hX0.mono fun ω hω => by simp [V, Z, hω]
  · exact ae_of_all _ fun ω hω => congrArg f
      (hittingAfter_mem_of_isClosed (hZc ω) isClosed_singleton hω)
  · intro n
    exact hpre.mono fun ω hω => by
      rw [← Real.norm_eq_abs]
      exact hC _ (hω _ ((coe_truncateTime τ n ω).le.trans (min_le_left _ _)))
  · intro n
    refine hpre.mono fun ω hω => integral_eq_mul_time fun s hs => ?_
    have hs' : Real.toNNReal s ≤ truncateTime τ n ω := Real.toNNReal_le_iff_le_coe.2 hs.2
    have hm := hω (Real.toNNReal s) ((WithTop.coe_le_coe.2 hs').trans
      ((coe_truncateTime τ n ω).le.trans (min_le_left _ _)))
    unfold L
    rw [recessive_generator_rescale hα]
    change √α * ((1 - X (Real.toNNReal s) ω) *
      diffusionGenerator explosionDrift id f (Z (Real.toNNReal s) ω)) = √α
    have hscale : Z (Real.toNNReal s) ω / √α = X (Real.toNNReal s) ω := by
      dsimp [Z]
      rw [mul_comm, mul_div_cancel_right₀ _ (sqrt_pos.2 hα).ne']
    simpa only [hscale, mul_one] using congrArg (√α * ·) (hL _ hm)

private theorem mean_explosion_level {R : ℝ} (hR : 0 < R)
    (hY : IsExplodingSolution ℱ P Y) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) :
    let τ := hittingAfter Y {ENNReal.ofReal R} 0
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω => ((τ ω).untopA : ℝ)) P ∧
      (∫ ω, ((τ ω).untopA : ℝ) ∂P) = poissonPrimitive (fun _ => 1) R := by
  let b : ℝ≥0∞ := ENNReal.ofReal R
  let τ := hittingAfter Y {b} 0
  change (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω => ((τ ω).untopA : ℝ)) P ∧ _
  let f := poissonPrimitive (fun _ => 1)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_poissonPrimitive contDiff_const
  obtain ⟨u, hu, huK, hu_eq⟩ := exists_compactTest_eq hR.le hf
  let L := diffusionGenerator explosionDrift id u
  have hLc : Continuous (extendTest L) := continuous_extendTest
    (continuous_diffusionGenerator contDiff_explosionDrift.continuous continuous_id
      (hu.of_le (by simp)))
    (compactSupport_diffusionGenerator huK)
  have huc := continuous_extendTest hu.continuous huK
  let V (t : ℝ≥0) (ω : Ω) := extendTest u (Y t ω)
  let A (t : ℝ≥0) (ω : Ω) :=
    ∫ s in (0 : ℝ)..(t : ℝ), extendTest L (Y (Real.toNNReal s) ω)
  have hA ω : Continuous fun t : ℝ≥0 => A t ω :=
    (intervalIntegral.continuous_primitive (fun a b =>
      (hLc.comp ((hY.1 ω).comp continuous_real_toNNReal)).intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  have hV : StronglyAdapted ℱ V := fun t => huc.comp_stronglyMeasurable (hY.2.1 t)
  have hM : Martingale (fun t ω => V t ω - V 0 ω - A t ω) ℱ P :=
    hY.2.2.2 u (hu.of_le (by simp)) huK
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_hittingENNReal hY.2.1 hY.1 b
  have hb (y : ℝ≥0∞) (hy : y ≤ b) : y ≠ ⊤ ∧ y.toReal ∈ Icc 0 R := by
    have hn : y ≠ ⊤ := (hy.trans_lt ENNReal.ofReal_lt_top).ne
    exact ⟨hn, ENNReal.toReal_nonneg, by
      simpa only [b, ENNReal.toReal_ofReal hR.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hy⟩
  have hpre : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      Y t ω ≠ ⊤ ∧ (Y t ω).toReal ∈ Icc 0 R := by
    filter_upwards [hY0] with ω hω
    exact fun t ht => hb _ (le_before_hitting (hY.1 ω) (hω.symm ▸ zero_le) ht)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuous.continuousOn
    (s := Icc (0 : ℝ) R))
  have hu0 : u 0 = 0 := by
    rw [(hu_eq 0 ⟨le_rfl, hR.le⟩).eq_of_nhds]
    simp [f, poissonPrimitive]
  have huR : u R = f R := (hu_eq R ⟨hR.le, le_rfl⟩).eq_of_nhds
  have result := mean_hittingTime_of_dynkin hV (fun ω => huc.comp (hY.1 ω)) hA
    (fun ω => by simp [A]) hM hτ (c := 1) one_pos (v := 0) (w := f R) (C := C)
    (hY0.mono fun ω hω => by simp [V, hω, extendTest, hu0])
    (ae_of_all _ fun ω hω => by
      have hhit : Y (τ ω).untopA ω = b :=
        at_hitting (hY.1 ω) hω
      simp [V, hhit, b, extendTest, ENNReal.toReal_ofReal hR.le, huR])
  have hres := result
    (fun n => hpre.mono fun ω hω => by
      obtain ⟨hyt, hmem⟩ := hω _ ((coe_truncateTime τ n ω).le.trans (min_le_left _ _))
      simp only [V, extendTest, hyt, ↓reduceIte, (hu_eq _ hmem).eq_of_nhds, ← Real.norm_eq_abs]
      exact hC _ hmem)
    (fun n => hpre.mono fun ω hω => integral_eq_mul_time fun s hs => by
      have hs' : Real.toNNReal s ≤ truncateTime τ n ω := Real.toNNReal_le_iff_le_coe.2 hs.2
      obtain ⟨hyt, hmem⟩ := hω (Real.toNNReal s) ((WithTop.coe_le_coe.2 hs').trans
        ((coe_truncateTime τ n ω).le.trans (min_le_left _ _)))
      simp only [extendTest, hyt, ↓reduceIte, L]
      rw [diffusionGenerator_congr (hu_eq _ hmem)]
      exact explosion_generator_poissonPrimitive contDiff_const _)
  simpa only [sub_zero, div_one, f] using hres

private theorem exists_reciprocalTest {r b : ℝ} (hb : 0 < b) (hr : b < r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ y ∈ Icc 0 b, f y = 1 / (1 - y / r) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨b, r, hb, hr⟩
  have hr0 := hb.trans hr
  have hχ : ∀ y, 0 < 1 - y * χ y / r := by
    intro y
    apply sub_pos.2
    apply (div_lt_iff₀ hr0).2
    rw [one_mul]
    by_cases hy : y ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hy χ.nonneg).trans_lt hr0
    · by_cases hyr : y < r
      · exact (mul_le_of_le_one_right (le_of_not_ge hy) χ.le_one).trans_lt hyr
      · have hz : χ y = 0 := by
          have hmem : y ∉ Function.support χ := by
            rw [χ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_of_not_ge hy)]
            exact hyr
          simpa only [Function.mem_support, not_not] using hmem
        simpa only [hz, mul_zero] using hr0
  refine ⟨fun y => 1 / (1 - y * χ y / r), ?_, ?_⟩
  · exact contDiff_const.div
      (contDiff_const.sub ((contDiff_id.mul χ.contDiff).div_const r)) fun y => (hχ y).ne'
  · intro y hy
    have hmem : y ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      exact hy.2
    change 1 / (1 - y * χ y / r) = _
    rw [χ.one_of_mem_closedBall hmem, mul_one]

private theorem sweep_level_discount_bound {α R q ε : ℝ} (hα : 0 < α) (hR : 0 < R)
    (hRα : R < √α) (hq : 0 < q) (hε : 0 ≤ ε)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ P X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hres : ∀ y ∈ Icc 0 R,
      |(1 - y / √α) * diffusionGenerator explosionDrift id f y - q * f y| ≤ ε) :
    let τ := hittingAfter (fun t ω => √α * X t ω) {R} 0
    |f R * (∫ ω, exp (-(q * (√α * ((τ ω).untopA : ℝ)))) ∂P) - f 0| ≤ ε / q := by
  let r := √α
  have hr : 0 < r := sqrt_pos.2 hα
  let Z (t : ℝ≥0) (ω : Ω) := r * X t ω
  let τ := hittingAfter Z {R} 0
  change |f R * (∫ ω, exp (-(q * (r * ((τ ω).untopA : ℝ)))) ∂P) - f 0| ≤ ε / q
  have hZc ω : Continuous fun t => Z t ω := continuous_const.mul (hX.2.1 ω)
  have hZa : StronglyAdapted ℱ Z := fun t =>
    (show Continuous fun x : ℝ => r * x by fun_prop).comp_stronglyMeasurable (hX.2.2.1 t)
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_hittingAfter_of_isClosed hZa.adapted hZc isClosed_singleton 0
  obtain ⟨p, hp, hp_eq⟩ := exists_reciprocalTest hR hRα
  have hfinite := (mean_sweep_level hα hR hX hX0 (contDiff_poissonPrimitive hp)
    (fun y hy => by
      rw [explosion_generator_poissonPrimitive hp, hp_eq y hy, mul_one_div_cancel]
      exact (sub_pos.mpr ((div_lt_one hr).2 (hy.2.trans_lt hRα))).ne')).1
  let u : ℝ → ℝ := fun x => f (r * x)
  let L : ℝ → ℝ := diffusionGenerator (conditionedSweepDrift α 0) (fun x => x * (1 - x)) u
  let V (t : ℝ≥0) (ω : Ω) := u (X t ω)
  let D (t : ℝ≥0) (ω : Ω) := L (X t ω)
  have hu : ContDiff ℝ 2 u := (hf.of_le (by simp)).comp (by fun_prop)
  have hLc : Continuous L := by
    have h := continuous_diffusionGenerator contDiff_explosionDrift.continuous continuous_id
      (hf.of_le (by simp))
    have hEq : L = fun x => r * ((1 - x) * diffusionGenerator explosionDrift id f (r * x)) :=
      funext (recessive_generator_rescale hα f)
    rw [hEq]
    fun_prop
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.continuous.continuousOn
    (s := Icc (0 : ℝ) 1))
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hLc.continuousOn
    (s := Icc (0 : ℝ) 1))
  have heq := discounted_dynkin_bound (V := V) (D := D)
    (fun t => hu.continuous.comp_stronglyMeasurable (hX.2.2.1 t))
    (fun ω => hu.continuous.comp (hX.2.1 ω)) (fun ω => hLc.comp (hX.2.1 ω))
    (hX.2.2.2 u hu) hτ (q := r * q) (ε := r * ε) (B := max B₁ B₂) (v := f 0) (w := f R)
    (mul_pos hr hq) (mul_nonneg hr.le hε)
    (hX0.mono fun ω hω => by simp [V, u, hω])
    (hfinite.mono fun ω hω => ⟨hω, congrArg f (at_hitting (hZc ω) hω)⟩)
    (fun t ω => ⟨by simpa only [Real.norm_eq_abs] using
        (hB₁ _ (hX.1 t ω)).trans (le_max_left _ _),
      by simpa only [Real.norm_eq_abs] using (hB₂ _ (hX.1 t ω)).trans (le_max_right _ _)⟩)
    (by
      filter_upwards [hX0] with ω hω t ht
      have hx : Z t ω ∈ Icc 0 R := ⟨mul_nonneg hr.le (hX.1 t ω).1,
        le_before_hitting (hZc ω) (by simp [Z, hω, hR.le]) ht⟩
      have he : Z t ω / r = X t ω := by
        dsimp [Z]
        rw [mul_comm, mul_div_cancel_right₀ _ hr.ne']
      have h := hres _ hx
      rw [he] at h
      change |L (X t ω) - r * q * f (Z t ω)| ≤ r * ε
      rw [show L (X t ω) = r * ((1 - X t ω) *
        diffusionGenerator explosionDrift id f (Z t ω)) from recessive_generator_rescale hα f _]
      rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left h hr.le)
  rw [mul_div_mul_left _ _ hr.ne'] at heq
  simpa only [mul_assoc, mul_comm r q] using heq

private theorem explosion_level_discount_bound {R q ε : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hε : 0 ≤ ε) (hY : IsExplodingSolution ℱ P Y) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hres : ∀ y ∈ Icc 0 R, |diffusionGenerator explosionDrift id f y - q * f y| ≤ ε) :
    let τ := hittingAfter Y {ENNReal.ofReal R} 0
    |f R * (∫ ω, exp (-(q * ((τ ω).untopA : ℝ))) ∂P) - f 0| ≤ ε / q := by
  let b : ℝ≥0∞ := ENNReal.ofReal R
  let τ := hittingAfter Y {b} 0
  change |f R * (∫ ω, exp (-(q * ((τ ω).untopA : ℝ))) ∂P) - f 0| ≤ ε / q
  obtain ⟨u, hu, huK, hu_eq⟩ := exists_compactTest_eq hR.le hf
  let L := diffusionGenerator explosionDrift id u
  have hLc : Continuous (extendTest L) := continuous_extendTest
    (continuous_diffusionGenerator contDiff_explosionDrift.continuous continuous_id
      (hu.of_le (by simp))) (compactSupport_diffusionGenerator huK)
  have huc := continuous_extendTest hu.continuous huK
  let V (t : ℝ≥0) (ω : Ω) := extendTest u (Y t ω)
  let D (t : ℝ≥0) (ω : Ω) := extendTest L (Y t ω)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_hittingENNReal hY.2.1 hY.1 b
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn huc.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn hLc.continuousOn
  have hu0 := (hu_eq 0 ⟨le_rfl, hR.le⟩).eq_of_nhds
  have huR := (hu_eq R ⟨hR.le, le_rfl⟩).eq_of_nhds
  apply discounted_dynkin_bound (V := V) (D := D) (B := max B₁ B₂)
    (fun t => huc.comp_stronglyMeasurable (hY.2.1 t))
    (fun ω => huc.comp (hY.1 ω)) (fun ω => hLc.comp (hY.1 ω))
    (hY.2.2.2 u (hu.of_le (by simp)) huK) hτ hq hε
  · exact hY0.mono fun ω hω => by simp [V, hω, extendTest, hu0]
  · exact (mean_explosion_level hR hY hY0).1.mono fun ω hω => by
      have hh : Y (τ ω).untopA ω = b := at_hitting (hY.1 ω) hω
      exact ⟨hω, by simp [V, hh, b, extendTest, ENNReal.toReal_ofReal hR.le, huR]⟩
  · intro t ω
    refine ⟨?_, ?_⟩
    · simpa only [Real.norm_eq_abs] using (hB₁ (Y t ω) (mem_univ _)).trans (le_max_left _ _)
    · simpa only [Real.norm_eq_abs] using (hB₂ (Y t ω) (mem_univ _)).trans (le_max_right _ _)
  · filter_upwards [hY0] with ω hω t ht
    have hyt : Y t ω ≤ b := le_before_hitting (hY.1 ω) (hω.symm ▸ zero_le) ht
    have hn : Y t ω ≠ ⊤ := (hyt.trans_lt ENNReal.ofReal_lt_top).ne
    have hm : (Y t ω).toReal ∈ Icc 0 R := ⟨ENNReal.toReal_nonneg, by
      simpa only [b, ENNReal.toReal_ofReal hR.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hyt⟩
    simp only [D, V, extendTest, hn, ↓reduceIte, L, (hu_eq _ hm).eq_of_nhds,
      diffusionGenerator_congr (hu_eq _ hm)]
    exact hres _ hm

end Hitting

private theorem eventually_lt_sqrt (R : ℝ) : ∀ᶠ α : ℝ in atTop, R < √α := by
  exact tendsto_sqrt_atTop.eventually_gt_atTop R

private theorem tendsto_laplace_firstLevel
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {ℱ : ℝ → Filtration ℝ≥0 m} {P : ℝ → Measure Ω} (hP : ∀ α, IsProbabilityMeasure (P α))
    {X : ℝ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (P α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂P α, X α 0 ω = 0)
    {𝒢 : Filtration ℝ≥0 m'} {Q : Measure Ω'} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Ω' → ℝ≥0∞}
    (hY : IsExplodingSolution 𝒢 Q Y) (hY0 : ∀ᵐ ω ∂Q, Y 0 ω = 0)
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    Tendsto (fun α => ∫ ω, exp (-(q * (√α *
      ((hittingAfter (fun t ω => √α * X α t ω) {R} 0 ω).untopA : ℝ)))) ∂P α) atTop
      (𝓝 (∫ ω, exp (-(q *
        ((hittingAfter Y {ENNReal.ofReal R} 0 ω).untopA : ℝ))) ∂Q)) := by
  let L (α : ℝ) := ∫ ω, exp (-(q * (√α *
    ((hittingAfter (fun t ω => √α * X α t ω) {R} 0 ω).untopA : ℝ)))) ∂P α
  let l := ∫ ω, exp (-(q * ((hittingAfter Y {ENNReal.ofReal R} 0 ω).untopA : ℝ))) ∂Q
  change Tendsto L atTop (𝓝 l)
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  let C := q * (2 / exp (-R ^ 2) ^ 2) * R
  have hlim := ((Real.summable_pow_div_factorial C).tendsto_atTop_zero).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (show 0 < δ / 4 by positivity)).exists
  let a := C ^ (n + 1) / ((n + 1).factorial : ℝ)
  have ha : 0 ≤ a := by dsimp [a, C]; positivity
  let f := laplaceTest q (n + 1)
  let G := diffusionGenerator explosionDrift id f
  have hf := contDiff_laplaceTest q (n + 1)
  have hf1 : 1 ≤ f R := one_le_laplaceTest hq.le ⟨hR.le, le_rfl⟩ _
  have hG := continuous_diffusionGenerator contDiff_explosionDrift.continuous continuous_id
    (hf.of_le (by simp))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) R))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB R ⟨hR.le, le_rfl⟩)
  have hlim' := explosion_level_discount_bound hR hq (mul_nonneg hq.le ha) hY hY0 hf
    (fun y hy => laplaceTest_residual_bound hq.le hy n)
  change |f R * l - f 0| ≤ q * a / q at hlim'
  rw [mul_div_cancel_left₀ _ hq.ne'] at hlim'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_lt_sqrt R,
    eventually_lt_sqrt (4 * R * B / (q * δ))] with α hα hRa hBa
  let : IsProbabilityMeasure (P α) := hP α
  have hr := sqrt_pos.2 hα
  have hbound : R * B / √α < q * (δ / 4) := by
    apply (div_lt_iff₀ hr).2
    have h := (div_lt_iff₀ (mul_pos hq hδ)).1 hBa
    linarith
  have hε : 0 ≤ q * a + R * B / √α := by positivity
  have hS := sweep_level_discount_bound hα hR hRa hq hε (hX α hα) (hX0 α hα) hf
    (fun y hy => by
      have hb : |G y| ≤ B := by simpa only [Real.norm_eq_abs] using hB y hy
      have he : |G y - q * f y| ≤ q * a := laplaceTest_residual_bound hq.le hy n
      change |(1 - y / √α) * G y - q * f y| ≤ _
      rw [show (1 - y / √α) * G y - q * f y = (G y - q * f y) - (y / √α) * G y by ring]
      refine (abs_sub _ _).trans (add_le_add he ?_)
      rw [abs_mul, abs_of_nonneg (div_nonneg hy.1 hr.le), mul_comm (y / √α), ← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hr).2 (by
        rw [mul_comm R B]
        exact mul_le_mul hb hy.2 hy.1 hB0))
  change |f R * L α - f 0| ≤ (q * a + R * B / √α) / q at hS
  have htri : |f R * (L α - l)| ≤ (q * a + R * B / √α) / q + a := by
    rw [show f R * (L α - l) = (f R * L α - f 0) - (f R * l - f 0) by ring]
    exact (abs_sub _ _).trans (add_le_add hS hlim')
  rw [Real.dist_eq]
  have hle : |L α - l| ≤ |f R * (L α - l)| := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hf1)]
    exact le_mul_of_one_le_left (abs_nonneg _) hf1
  have hsmall : (q * a + R * B / √α) / q < a + δ / 4 :=
    (div_lt_iff₀ hq).2 (by linarith)
  exact (hle.trans htri).trans_lt (by change a < δ / 4 at hn; linarith)

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
  (gaussian_tail_le integrable_explosionGreen explosionGreen_nonneg gaussian_tail_eq)

private theorem explosionScale_pos {x : ℝ} (hx : 0 < x) : 0 < explosionScale x := by
  rw [explosionScale_eq_mul_average]
  exact mul_pos hx (scaleAverage_pos _)

private theorem explosionScale_mono : Monotone explosionScale := by
  intro x y hxy
  have hc : Continuous (fun y : ℝ => exp (-y ^ 2)) := by fun_prop
  rw [explosionScale, explosionScale, ← sub_nonneg,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 y)
      (hc.intervalIntegrable 0 x)]
  exact intervalIntegral.integral_nonneg hxy fun _ _ => (exp_pos _).le

private noncomputable def potentialKernel (z y : ℝ) : ℝ :=
  2 * (explosionScale y / explosionScale z) ^ 2 * exp (y ^ 2 - z ^ 2) / y

private theorem continuous_explosionScale : Continuous explosionScale := by
  rw [show explosionScale = fun x => x * scaleAverage x from funext explosionScale_eq_mul_average]
  exact continuous_id.mul contDiff_scaleAverage.continuous

private theorem measurable_potentialKernel :
    Measurable (fun p : ℝ × ℝ => potentialKernel p.1 p.2) := by
  have h := continuous_explosionScale.measurable
  unfold potentialKernel
  fun_prop

private theorem potentialKernel_nonneg (z : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ potentialKernel z y :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (exp_pos _).le) hy

private theorem poissonDensity_eq_kernel {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    poissonDensity f z = ∫ y in Ioc 0 z, potentialKernel z y * f y := by
  have hw := mul_ne_zero (exp_pos (z ^ 2)).ne' (pow_ne_zero 2 (explosionScale_pos hz).ne')
  apply (mul_right_inj' (show scaleWeight z ≠ 0 from hw)).mp
  rw [scaleWeight_mul_poissonDensity, intervalIntegral.integral_of_le hz.le, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have hy0 : y ≠ 0 := (show 0 < y from hy.1).ne'
  dsimp only [potentialKernel, scaleWeight]
  rw [exp_sub, explosionScale_eq_mul_average y]
  field_simp [(explosionScale_pos hz).ne', (exp_pos (z ^ 2)).ne', hy0]

-- Tonelli's theorem puts the source term in the outer integral, where it can be
-- compared to the singular reciprocal of the sweep's time-change factor.
private theorem potential_eq_lintegral {f : ℝ → ℝ} {b : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hb : 0 < b) (hf0 : ∀ y ∈ Icc 0 b, 0 ≤ f y) :
    ENNReal.ofReal (poissonPrimitive f b) =
      ∫⁻ y in Ioc (0 : ℝ) b, ∫⁻ z in Ioc y b, ENNReal.ofReal (potentialKernel z y * f y) := by
  let K (z y : ℝ) := ENNReal.ofReal (potentialKernel z y * f y)
  have hK : Measurable (Function.uncurry K) :=
    (measurable_potentialKernel.mul (hf.continuous.measurable.comp measurable_snd)).ennreal_ofReal
  have hzint (z : ℝ) (hz : z ∈ Ioc 0 b) :
      IntegrableOn (fun y => potentialKernel z y * f y) (Ioc 0 z) := by
    have h : EqOn (fun y => potentialKernel z y * f y)
        (fun y => (2 * y * exp (y ^ 2) * scaleAverage y ^ 2 * f y) / scaleWeight z) (Ioc 0 z) := by
      intro y hy
      have h0 : y ≠ 0 := (show 0 < y from hy.1).ne'
      dsimp only [potentialKernel, scaleWeight]
      rw [exp_sub, explosionScale_eq_mul_average y]
      field_simp [(explosionScale_pos hz.1).ne', (exp_pos (z ^ 2)).ne', h0]
    have hcont : Continuous fun y : ℝ =>
        (2 * y * exp (y ^ 2) * scaleAverage y ^ 2 * f y) / scaleWeight z := by
      have := hf.continuous
      have := contDiff_scaleAverage.continuous
      fun_prop
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun h.symm measurableSet_Ioc
  have hp0 (z : ℝ) (hz : z ∈ Ioc 0 b) : 0 ≤ poissonDensity f z := by
    rw [poissonDensity_eq_kernel hz.1]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy =>
      mul_nonneg (potentialKernel_nonneg _ hy.1.le) (hf0 y ⟨hy.1.le, hy.2.trans hz.2⟩)
  rw [poissonPrimitive, intervalIntegral.integral_of_le hb.le, ofReal_integral_eq_lintegral_ofReal
    ((contDiff_poissonDensity hf).continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono hp0)]
  calc
    _ = ∫⁻ z in Ioc (0 : ℝ) b, (∫⁻ y in Ioc (0 : ℝ) b,
        (Iic z).indicator (K z) y) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      rw [poissonDensity_eq_kernel hz.1, ofReal_integral_eq_lintegral_ofReal (hzint z hz)
        ((ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
          mul_nonneg (potentialKernel_nonneg _ hy.1.le) (hf0 y ⟨hy.1.le, hy.2.trans hz.2⟩)),
        lintegral_indicator (measurableSet_Iic (a := z)),
        Measure.restrict_restrict (measurableSet_Iic (a := z))]
      have he : Iic z ∩ Ioc 0 b = Ioc 0 z := by
        ext y
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hz.2⟩⟩
      rw [he]
    _ = ∫⁻ y in Ioc (0 : ℝ) b, (∫⁻ z in Ioc (0 : ℝ) b,
        (Ici y).indicator (fun z => K z y) z) := by
      have hm : Measurable (Function.uncurry fun z y => (Iic z).indicator (K z) y) := by
        change Measurable (fun p : ℝ × ℝ =>
          {p' : ℝ × ℝ | p'.2 ≤ p'.1}.indicator (Function.uncurry K) p)
        exact hK.indicator (measurableSet_le measurable_snd measurable_fst)
      exact lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      rw [lintegral_indicator (measurableSet_Ici (a := y)),
        Measure.restrict_restrict (measurableSet_Ici (a := y))]
      have he : Ici y ∩ Ioc 0 b = Icc y b := by
        ext z
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans_le h.1, h.2⟩⟩
      rw [he, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

private theorem poissonPrimitive_mono_congr {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hle : ∀ y ∈ Icc 0 b, f y ≤ g y) :
    poissonPrimitive f b ≤ poissonPrimitive g b := by
  unfold poissonPrimitive
  apply intervalIntegral.integral_mono_on hb
    ((contDiff_poissonDensity hf).continuous.intervalIntegrable _ _)
    ((contDiff_poissonDensity hg).continuous.intervalIntegrable _ _)
  intro z hz
  unfold poissonDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc (u : ℝ → ℝ) (hu : Continuous u) :
      Continuous fun t : ℝ => 2 * t * exp ((t * z) ^ 2) *
        scaleAverage (t * z) ^ 2 * u (t * z) := by
    have := contDiff_scaleAverage.continuous
    fun_prop
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hc f hf.continuous).intervalIntegrable _ _) ((hc g hg.continuous).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_left
    (hle _ ⟨mul_nonneg ht.1 hz.1, (mul_le_of_le_one_left hz.1 ht.2).trans hz.2⟩)
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.1) (exp_pos _).le) (sq_nonneg _))

private theorem lintegral_potentialKernel {y : ℝ} (hy : 0 < y) :
    (∫⁻ z in Ioi y, ENNReal.ofReal (potentialKernel z y)) =
      ENNReal.ofReal (explosionGreen 0 y) := by
  let c := 2 * explosionScale y ^ 2 * exp (y ^ 2) / y
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let g (z : ℝ) := exp (-z ^ 2) / explosionScale z ^ 2
  have hker (z : ℝ) : potentialKernel z y = c * g z := by
    simp only [potentialKernel, c, g, exp_sub, div_pow, exp_neg]
    ring
  have hD (z : ℝ) (hz : z ∈ Ici y) :
      HasDerivAt (fun z => -(explosionScale z)⁻¹) (g z) z := by
    have hC : Continuous fun z : ℝ => exp (-z ^ 2) := by fun_prop
    have h := ((hC.integral_hasStrictDerivAt 0 z).hasDerivAt.inv
      (explosionScale_pos (hy.trans_le hz)).ne').neg
    convert h using 1
    · rfl
    · dsimp [g, explosionScale]; ring
  have hlim : Tendsto (fun z => -(explosionScale z)⁻¹) atTop (𝓝 (-(√π / 2)⁻¹)) :=
    (tendsto_explosionScale.inv₀ (by positivity)).neg
  have hnonneg (z : ℝ) (_ : z ∈ Ioi y) : 0 ≤ g z := by dsimp [g]; positivity
  have hg := integrableOn_Ioi_deriv_of_nonneg' hD hnonneg hlim
  have hIg := integral_Ioi_of_hasDerivAt_of_nonneg' hD hnonneg hlim
  have hgreen : c * (∫ z in Ioi y, g z) = explosionGreen 0 y := by
    rw [hIg, explosionGreen, ite_eq_left hy.le, gaussian_tail_eq y hy.le]
    have hS := (explosionScale_pos hy).ne'
    have hp := (sqrt_pos.2 pi_pos).ne'
    have hexp := (exp_pos (y ^ 2)).ne'
    rw [exp_neg]
    dsimp only [c]
    field_simp [hS, hp, hexp, hy.ne']; ring
  rw [← hgreen, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hg.const_mul c)
    ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => mul_nonneg hc (hnonneg z hz))]
  simp_rw [hker]

private theorem poissonPrimitive_one_le (b : ℝ) (hb : 0 < b) :
    poissonPrimitive (fun _ => 1) b ≤ meanExplosionTime := by
  have hpos : 0 ≤ meanExplosionTime :=
    setIntegral_nonneg measurableSet_Ioi fun y hy => explosionGreen_nonneg y hy
  apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
  rw [potential_eq_lintegral contDiff_const hb (fun _ _ => zero_le_one), meanExplosionTime,
    ofReal_integral_eq_lintegral_ofReal integrable_explosionGreen
      ((ae_restrict_mem measurableSet_Ioi).mono explosionGreen_nonneg)]
  simp only [mul_one]
  calc
    _ ≤ ∫⁻ y in Ioc (0 : ℝ) b, ENNReal.ofReal (explosionGreen 0 y) := by
      refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
      rw [← lintegral_potentialKernel hy.1]
      exact lintegral_mono_set Ioc_subset_Ioi_self
    _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self

private noncomputable def baseMean : ℝ :=
  sSup (poissonPrimitive (fun _ => 1) '' Ioi (0 : ℝ))

private theorem baseMean_bddAbove : BddAbove (poissonPrimitive (fun _ => 1) '' Ioi (0 : ℝ)) :=
  ⟨meanExplosionTime, by rintro _ ⟨b, hb, rfl⟩; exact poissonPrimitive_one_le b hb⟩

private theorem poissonPrimitive_one_le_baseMean {b : ℝ} (hb : 0 < b) :
    poissonPrimitive (fun _ => 1) b ≤ baseMean :=
  le_csSup baseMean_bddAbove ⟨b, hb, rfl⟩

private theorem exists_level_near_baseMean {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, baseMean - ε < poissonPrimitive (fun _ => 1) R := by
  have hn : Set.Nonempty (poissonPrimitive (fun _ => 1) '' Ioi (0 : ℝ)) :=
    ⟨_, 1, one_pos, rfl⟩
  obtain ⟨_, ⟨R, hR, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup hn (show baseMean - ε < baseMean by linarith)
  exact ⟨R, hR, hr⟩

-- The Gaussian tail and the length of the integration interval give complementary
-- bounds as the rescaled process approaches the fixation level.
private theorem edgeKernel_bound {r b y : ℝ} (hy : 0 < y) (hyb : y ≤ b) (hbr : b < r) :
    (∫⁻ z in Ioc y b, ENNReal.ofReal (potentialKernel z y * (y / (r - y)))) ≤
      ENNReal.ofReal (2 * (y * (r - y)) ^ (-(2 / 3) : ℝ)) := by
  have hd := sub_pos.2 (hyb.trans_lt hbr)
  let g (z : ℝ) := 2 / (r - y) * exp (y ^ 2 - z ^ 2)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgint : IntegrableOn g (Ioc y b) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have g0 (z : ℝ) : 0 ≤ g z := by dsimp [g]; positivity
  have hker (z : ℝ) (hz : z ∈ Ioc y b) : potentialKernel z y * (y / (r - y)) ≤ g z := by
    have hratio : 0 ≤ explosionScale y / explosionScale z ∧
        explosionScale y / explosionScale z ≤ 1 :=
      ⟨div_nonneg (explosionScale_pos hy).le (explosionScale_pos (hy.trans hz.1)).le,
        (div_le_one (explosionScale_pos (hy.trans hz.1))).2 (explosionScale_mono hz.1.le)⟩
    have hsq : (explosionScale y / explosionScale z) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hratio.1 hratio.2 2
    calc
      _ = g z * (explosionScale y / explosionScale z) ^ 2 := by
        simp only [g, potentialKernel]
        field_simp [hy.ne']
      _ ≤ g z := mul_le_of_le_one_right (g0 z) hsq
  have hinner : (∫⁻ z in Ioc y b, ENNReal.ofReal (potentialKernel z y * (y / (r - y)))) ≤
      ENNReal.ofReal (∫ z in Ioc y b, g z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ g0)]
    exact setLIntegral_mono' measurableSet_Ioc fun z hz =>
      ENNReal.ofReal_le_ofReal (hker z hz)
  refine hinner.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : (∫ z in Ioc y b, g z) ≤ 2 := by
    calc
      _ ≤ ∫ _ in Ioc y b, 2 / (r - y) :=
        setIntegral_mono_on hgint (integrable_const _) measurableSet_Ioc fun z hz => by
          have he : exp (y ^ 2 - z ^ 2) ≤ 1 :=
            exp_le_one_iff.2 (sub_nonpos.2 (pow_le_pow_left₀ hy.le hz.1.le _))
          exact mul_le_of_le_one_right (by positivity) he
      _ = 2 / (r - y) * (b - y) := by
        rw [← intervalIntegral.integral_of_le hyb]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ 2 := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hd).2 (by linarith)
  have htail : (∫ z in Ioc y b, g z) ≤ 1 / (y * (r - y)) := by
    have hi : IntegrableOn (fun z => exp (-z ^ 2)) (Ioi y) := by
      simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi y)
    have hsub := setIntegral_mono_set (s := Ioc y b) (t := Ioi y) hi
      (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ fun _ hz => hz.1)
    have hconst : (∫ z in Ioc y b, g z) =
        (2 / (r - y) * exp (y ^ 2)) * ∫ z in Ioc y b, exp (-z ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun z _ => by
        simp only [g, exp_sub, exp_neg, div_eq_mul_inv, mul_assoc]
    rw [hconst]
    have hle := mul_le_mul_of_nonneg_left (hsub.trans (gaussian_tail_le y hy))
      (show 0 ≤ 2 / (r - y) * exp (y ^ 2) by positivity)
    refine hle.trans_eq ?_
    have he : exp (y ^ 2) * exp (-y ^ 2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      _ = exp (y ^ 2) * exp (-y ^ 2) * (1 / (y * (r - y))) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [he, one_mul]
  let a := y * (r - y)
  have ha : 0 < a := mul_pos hy hd
  by_cases ha1 : a ≤ 1
  · have h : 1 ≤ a ^ (-(2 / 3) : ℝ) := by
      simpa only [rpow_zero] using rpow_le_rpow_of_exponent_ge ha ha1
        (show (-(2 / 3) : ℝ) ≤ 0 by norm_num)
    exact h2.trans (by linarith)
  · have ha1' : 1 ≤ a := le_of_not_ge ha1
    have h : 1 / a ≤ a ^ (-(2 / 3) : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le ha1' (by norm_num)
    exact htail.trans (by linarith [show 0 ≤ 1 / a from by positivity])

private noncomputable def edgeError (r : ℝ) : ℝ :=
  (12 / (2 : ℝ) ^ (-(2 / 3) : ℝ)) * r ^ (-(1 / 3) : ℝ)

private theorem edgeError_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ edgeError r := by
  unfold edgeError
  positivity

private theorem tendsto_edgeError : Tendsto edgeError atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 3 : ℝ))).const_mul
    (12 / (2 : ℝ) ^ (-(2 / 3) : ℝ))
  rw [mul_zero] at h
  exact h

private theorem edgeEnvelope {r b : ℝ} (hb : 0 < b) (hbr : b < r) :
    (∫⁻ y in Ioc (0 : ℝ) b, ENNReal.ofReal (2 * (y * (r - y)) ^ (-(2 / 3) : ℝ))) ≤
      ENNReal.ofReal (edgeError r) := by
  have hr := hb.trans hbr
  let p : ℝ := -(2 / 3)
  let g (y : ℝ) := 2 * (r / 2) ^ p * (y ^ p + (r - y) ^ p)
  have hg (y : ℝ) (hy : y ∈ Ioc 0 b) : 2 * (y * (r - y)) ^ p ≤ g y := by
    have hd := sub_pos.2 (hy.2.trans_lt hbr)
    have hp : p ≤ 0 := by dsimp [p]; norm_num
    rw [mul_rpow hy.1.le hd.le]
    rcases le_total y (r / 2) with h | h
    · have hm := rpow_le_rpow_of_nonpos (half_pos hr) (show r / 2 ≤ r - y by linarith) hp
      dsimp only [g]
      nlinarith [mul_le_mul_of_nonneg_left hm (rpow_nonneg hy.1.le p),
        mul_nonneg (rpow_nonneg (half_pos hr).le p) (rpow_nonneg hd.le p)]
    · have hm := rpow_le_rpow_of_nonpos (half_pos hr) h hp
      dsimp only [g]
      nlinarith [mul_le_mul_of_nonneg_right hm (rpow_nonneg hd.le p),
        mul_nonneg (rpow_nonneg (half_pos hr).le p) (rpow_nonneg hy.1.le p)]
  have hi : IntervalIntegrable (fun y : ℝ => y ^ p) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by dsimp [p]; norm_num)
  have hj : IntervalIntegrable (fun y : ℝ => (r - y) ^ p) volume 0 r := by
    simpa only [sub_self, sub_zero] using hi.symm.comp_sub_left r
  have hgi : IntervalIntegrable g volume 0 r := (hi.add hj).const_mul _
  have hg0 : ∀ y ∈ Ioc 0 r, 0 ≤ g y := by
    intro y hy
    dsimp only [g]
    exact mul_nonneg (by positivity)
      (add_nonneg (rpow_nonneg hy.1.le _) (rpow_nonneg (sub_nonneg.2 hy.2) _))
  have hIg : (∫ y in (0 : ℝ)..r, g y) = edgeError r := by
    have hint : (∫ y in (0 : ℝ)..r, y ^ p) = 3 * r ^ (1 / 3 : ℝ) := by
      rw [integral_rpow (Or.inl (by dsimp [p]; norm_num))]
      rw [show p + 1 = (1 / 3 : ℝ) by dsimp [p]; norm_num,
        zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)]
      ring
    have hint' : (∫ y in (0 : ℝ)..r, (r - y) ^ p) = 3 * r ^ (1 / 3 : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ p) (d := r),
        sub_self, sub_zero, hint]
    simp only [g, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi hj,
      hint, hint', edgeError]
    rw [div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2)]
    have he : r ^ p * r ^ (1 / 3 : ℝ) = r ^ (-(1 / 3) : ℝ) := by
      rw [← rpow_add hr]
      congr 1
      dsimp [p]
      norm_num
    calc
      _ = (12 / (2 : ℝ) ^ p) * (r ^ p * r ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [he]
  calc
    _ ≤ ∫⁻ y in Ioc (0 : ℝ) b, ENNReal.ofReal (g y) :=
      setLIntegral_mono' measurableSet_Ioc fun y hy => ENNReal.ofReal_le_ofReal (hg y hy)
    _ ≤ ∫⁻ y in Ioc (0 : ℝ) r, ENNReal.ofReal (g y) :=
      lintegral_mono_set (Ioc_subset_Ioc_right hbr.le)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgi.1
        ((ae_restrict_mem measurableSet_Ioc).mono hg0),
        ← intervalIntegral.integral_of_le hr.le, hIg]

private theorem reciprocal_potential_bounds {r b : ℝ} {f : ℝ → ℝ} (hb : 0 < b)
    (hbr : b < r) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (he : EqOn f (fun y => 1 / (1 - y / r)) (Icc 0 b)) :
    poissonPrimitive (fun _ => 1) b ≤ poissonPrimitive f b ∧
      poissonPrimitive f b ≤ baseMean + edgeError r := by
  have hr := hb.trans hbr
  have hfe (y : ℝ) (hy : y ∈ Icc 0 b) : f y = 1 + y / (r - y) := by
    have hd := (sub_pos.2 (hy.2.trans_lt hbr)).ne'
    have hd' : (1 - y / r) ≠ 0 := (sub_pos.2 ((div_lt_one hr).2 (hy.2.trans_lt hbr))).ne'
    rw [he hy]
    field_simp [hr.ne', hd, hd']; ring
  have hge (y : ℝ) (hy : y ∈ Icc 0 b) : 1 ≤ f y := by
    rw [hfe y hy]
    linarith [div_nonneg hy.1 (sub_nonneg.2 (hy.2.trans hbr.le))]
  refine ⟨poissonPrimitive_mono_congr hb.le contDiff_const hf hge, ?_⟩
  have hbase : 0 ≤ poissonPrimitive (fun _ => 1) b :=
    (poissonPrimitive_bounds (f := fun _ => 1) contDiff_const
      (n := 0) (show b ∈ Icc 0 b from ⟨hb.le, le_rfl⟩) zero_le_one
      (fun _ _ => ⟨zero_le_one, by simp⟩)).1
  apply (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (hbase.trans (poissonPrimitive_one_le_baseMean hb)) (edgeError_nonneg r hr.le))).mp
  rw [ENNReal.ofReal_add (hbase.trans (poissonPrimitive_one_le_baseMean hb))
    (edgeError_nonneg r hr.le),
    potential_eq_lintegral hf hb (fun y hy => zero_le_one.trans (hge y hy))]
  let G (y : ℝ) := ENNReal.ofReal (2 * (y * (r - y)) ^ (-(2 / 3) : ℝ))
  have hG : Measurable G := by
    dsimp only [G]
    fun_prop
  let K (y : ℝ) := ∫⁻ z in Ioc y b, ENNReal.ofReal (potentialKernel z y)
  have hK : (∫⁻ y in Ioc (0 : ℝ) b, K y) ≤ ENNReal.ofReal baseMean := by
    have h := potential_eq_lintegral (f := fun _ => 1) contDiff_const hb (fun _ _ => zero_le_one)
    simp only [mul_one] at h
    exact h ▸ ENNReal.ofReal_le_ofReal (poissonPrimitive_one_le_baseMean hb)
  calc
    _ ≤ ∫⁻ y in Ioc (0 : ℝ) b, K y + G y := by
      refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
      have hEq (z : ℝ) :
          ENNReal.ofReal (potentialKernel z y * f y) = ENNReal.ofReal (potentialKernel z y) +
            ENNReal.ofReal (potentialKernel z y * (y / (r - y))) := by
        rw [hfe y ⟨hy.1.le, hy.2⟩, mul_add, mul_one, ENNReal.ofReal_add
          (potentialKernel_nonneg _ hy.1.le)
          (mul_nonneg (potentialKernel_nonneg _ hy.1.le) (div_nonneg hy.1.le
            (sub_nonneg.2 (hy.2.trans hbr.le))))]
      have hm : Measurable fun z : ℝ => ENNReal.ofReal (potentialKernel z y) :=
        (measurable_potentialKernel.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      simp_rw [hEq]
      rw [lintegral_add_left hm]
      exact add_le_add_right (edgeKernel_bound hy.1 hy.2 hbr) _
    _ ≤ _ := by
      rw [lintegral_add_right _ hG]
      exact add_le_add hK (edgeEnvelope hb hbr)

section Terminal

open Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
  (isStoppingTime_hittingAfter_of_isClosed)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ≥0∞}

private theorem hitting_mono_level {E : Type*} [LinearOrder E] [TopologicalSpace E]
    [T1Space E] [OrderClosedTopology E] {Z : ℝ≥0 → Ω → E} {ω : Ω} {a b : E}
    (hpath : Continuous fun t => Z t ω) (ha : Z 0 ω ≤ a) (hab : a ≤ b) :
    hittingAfter Z {a} 0 ω ≤ hittingAfter Z {b} 0 ω := by
  by_cases htop : hittingAfter Z {b} 0 ω = ⊤
  · simp [htop]
  have hb := at_hitting hpath htop
  obtain ⟨t, ht, hta⟩ := intermediate_value_Icc
    (zero_le (a := (hittingAfter Z {b} 0 ω).untopA)) hpath.continuousOn
    (show a ∈ Icc (Z 0 ω) (Z (hittingAfter Z {b} 0 ω).untopA ω) from ⟨ha, by rw [hb]; exact hab⟩)
  calc
    _ ≤ (t : WithTop ℝ≥0) := hittingAfter_le_of_mem ht.1 hta
    _ ≤ _ := (WithTop.coe_le_coe.2 ht.2).trans
      (by rw [WithTop.untopA_eq_untop htop, WithTop.coe_untop])

private theorem toNNReal_eq_untopA {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    t.toNNReal = (show WithTop ℝ≥0 from t).untopA := by
  lift t to ℝ≥0 using ht
  rfl

-- The first passage times to increasing levels have a finite supremum almost surely.
-- Path continuity identifies the supremum with the terminal hitting time.
private theorem terminal_hitting_bound {E : Type*} [LinearOrder E] [TopologicalSpace E]
    [T1Space E] [OrderClosedTopology E] {Z : ℝ≥0 → Ω → E} {b : E} {a : ℕ → E}
    (hpath : ∀ ω, Continuous fun t => Z t ω) (hstart : ∀ᵐ ω ∂P, Z 0 ω ≤ a 0)
    (ha : Monotone a) (hab : ∀ n, a n ≤ b) (halim : Tendsto a atTop (𝓝 b))
    (hτ : ∀ n, IsStoppingTime ℱ (hittingAfter Z {a n} 0))
    (hTb : IsStoppingTime ℱ (hittingAfter Z {b} 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hfin : ∀ n, ∀ᵐ ω ∂P, hittingAfter Z {a n} 0 ω ≠ ⊤)
    (hint : ∀ n, Integrable (fun ω => ((hittingAfter Z {a n} 0 ω).untopA : ℝ)) P)
    (hmean : ∀ n, (∫ ω, ((hittingAfter Z {a n} 0 ω).untopA : ℝ) ∂P) ≤ C) :
    (∀ᵐ ω ∂P, hittingAfter Z {b} 0 ω ≠ ⊤) ∧
      Integrable (fun ω => ((hittingAfter Z {b} 0 ω).untopA : ℝ)) P ∧
      (∫ ω, ((hittingAfter Z {b} 0 ω).untopA : ℝ) ∂P) ≤ C := by
  let τ (n : ℕ) (ω : Ω) : ℝ≥0∞ := hittingAfter Z {a n} 0 ω
  let T (ω : Ω) : ℝ≥0∞ := ⨆ n, τ n ω
  let H (ω : Ω) : ℝ≥0∞ := hittingAfter Z {b} 0 ω
  have hm (n : ℕ) : Measurable (τ n) := (hτ n).measurable'
  have hHm : Measurable H := hTb.measurable'
  have hTm : Measurable T := Measurable.iSup hm
  have hmono : ∀ᵐ ω ∂P, Monotone fun n => τ n ω :=
    hstart.mono fun ω hw _ j hij => hitting_mono_level (hpath ω)
      (hw.trans (ha (Nat.zero_le _))) (ha hij)
  have hI : (∫⁻ ω, T ω ∂P) ≤ ENNReal.ofReal C := by
    dsimp only [T]
    rw [lintegral_iSup' (fun n => (hm n).aemeasurable) hmono]
    apply iSup_le
    intro n
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hmean n))
    rw [ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hfin n] with ω hω
    rw [ENNReal.ofReal_coe_nnreal]
    change τ n ω = ((hittingAfter Z {a n} 0 ω).untopA : WithTop ℝ≥0)
    rw [WithTop.untopA_eq_untop hω, WithTop.coe_untop]
  have hTf : ∀ᵐ ω ∂P, T ω < ⊤ := ae_lt_top hTm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI)
  have hEq : H =ᵐ[P] T := by
    filter_upwards [hstart, hmono, hTf, ae_all_iff.2 hfin] with ω hω hωmono hωfin hωlevels
    apply le_antisymm
    · have ht := (ENNReal.tendsto_toNNReal hωfin.ne).comp (tendsto_atTop_iSup hωmono)
      have hp := (hpath ω).continuousAt.tendsto.comp ht
      have h' (n : ℕ) : Z (τ n ω).toNNReal ω = a n := by
        rw [toNNReal_eq_untopA (hωlevels n)]
        exact at_hitting (hpath ω) (hωlevels n)
      have hlevel : Z (T ω).toNNReal ω = b :=
        tendsto_nhds_unique (hp.congr fun n => h' n) halim
      change hittingAfter Z {b} 0 ω ≤ (show WithTop ℝ≥0 from T ω)
      exact (hittingAfter_le_of_mem zero_le hlevel).trans
        (ENNReal.coe_toNNReal hωfin.ne).le
    · exact iSup_le fun n => hitting_mono_level (hpath ω)
        (hω.trans (ha (Nat.zero_le n))) (hab n)
  have hHf : ∀ᵐ ω ∂P, H ω ≠ ⊤ := by
    filter_upwards [hEq, hTf] with ω hw hf using hw ▸ hf.ne
  have hIH : (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal C := (lintegral_congr_ae hEq).trans_le hI
  have hIHf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIH
  have hR : (fun ω => (H ω).toReal) =ᵐ[P] (fun ω => ((H ω).untopA : ℝ)) :=
    hHf.mono fun ω hw => by
      change (H ω).toReal = ((show WithTop ℝ≥0 from H ω).untopA : ℝ)
      rw [← ENNReal.coe_toNNReal_eq_toReal, toNNReal_eq_untopA hw]
  refine ⟨hHf, (integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hIHf).congr hR, ?_⟩
  rw [← integral_congr_ae hR, integral_toReal hHm.aemeasurable
    (hHf.mono fun _ hw => lt_top_iff_ne_top.2 hw)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hIH).trans_eq (ENNReal.toReal_ofReal hC)

private theorem sInf_hit_eq_untopA {E : Type*} [TopologicalSpace E] [T1Space E]
    {Z : ℝ≥0 → Ω → E} {b : E} {ω : Ω} (h : hittingAfter Z {b} 0 ω ≠ ⊤) :
    sInf { t | Z t ω = b } = (hittingAfter Z {b} 0 ω).untopA := by
  classical
  have he : ∃ j, (0 : ℝ≥0) ≤ j ∧ Z j ω ∈ ({b} : Set E) := by
    by_contra! hn
    exact h (hittingAfter_eq_top_iff.2 hn)
  rw [hittingAfter, ite_eq_left he]
  simp only [zero_le, true_and, mem_singleton_iff, WithTop.untopA, WithTop.untopD_coe]

private theorem baseMean_nonneg : 0 ≤ baseMean := by
  have h : 0 ≤ poissonPrimitive (fun _ => 1) 1 :=
    (poissonPrimitive_bounds (f := fun _ => 1) contDiff_const (n := 0)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
      (fun _ _ => ⟨zero_le_one, by simp⟩)).1
  exact h.trans (poissonPrimitive_one_le_baseMean one_pos)

variable [IsProbabilityMeasure P]

private theorem sweep_level_integral_bounds {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (hRr : R < √α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ P X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    let τ := hittingAfter (fun t ω => √α * X t ω) {R} 0
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω => ((τ ω).untopA : ℝ)) P ∧
      poissonPrimitive (fun _ => 1) R ≤ √α * (∫ ω, ((τ ω).untopA : ℝ) ∂P) ∧
      √α * (∫ ω, ((τ ω).untopA : ℝ) ∂P) ≤ baseMean + edgeError √α := by
  obtain ⟨f, hf, hfe⟩ := exists_reciprocalTest hR hRr
  have hr := sqrt_pos.2 hα
  have hL (y : ℝ) (hy : y ∈ Icc 0 R) :
      (1 - y / √α) * diffusionGenerator explosionDrift id (poissonPrimitive f) y = 1 := by
    rw [explosion_generator_poissonPrimitive hf, hfe y hy, mul_one_div_cancel]
    exact (sub_pos.2 ((div_lt_one hr).2 (hy.2.trans_lt hRr))).ne'
  obtain ⟨hfin, hint, hI⟩ :=
    mean_sweep_level hα hR hX hX0 (contDiff_poissonPrimitive hf) hL
  refine ⟨hfin, hint, ?_⟩
  rw [hI, show poissonPrimitive f 0 = 0 by simp [poissonPrimitive], sub_zero,
    mul_div_cancel₀ _ hr.ne']
  exact reciprocal_potential_bounds hR hRr hf (fun _ hy => hfe _ hy)

private theorem sweep_terminal_bound {α : ℝ} (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ P X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    let Z t ω := √α * X t ω
    (∀ᵐ ω ∂P, hittingAfter Z {√α} 0 ω ≠ ⊤) ∧
      Integrable (fun ω => (fixationTime X ω : ℝ)) P ∧
      √α * (∫ ω, (fixationTime X ω : ℝ) ∂P) ≤ baseMean + edgeError √α := by
  let r := √α
  have hr : 0 < r := sqrt_pos.2 hα
  let Z (t : ℝ≥0) (ω : Ω) := r * X t ω
  let a (n : ℕ) := r * (1 - 1 / ((n : ℝ) + 2))
  have hap (n : ℕ) : 0 < a n := by
    have hd : 0 < (n : ℝ) + 2 := by positivity
    have hlt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_pos hr (sub_pos.2 ((div_lt_one hd).2 hlt))
  have har (n : ℕ) : a n < r :=
    mul_lt_of_lt_one_right hr (sub_lt_self _ (by positivity))
  have hamo : Monotone a := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ hr.le
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.2 hij : (i : ℝ) ≤ (j : ℝ)) 2)) _
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, add_assoc, ← one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  have hat : Tendsto a atTop (𝓝 r) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    simpa [a] using h.const_mul r
  have hpath (ω : Ω) : Continuous fun t => Z t ω := continuous_const.mul (hX.2.1 ω)
  have hτ (b : ℝ) : IsStoppingTime ℱ (hittingAfter Z {b} 0) :=
    isStoppingTime_hittingAfter_of_isClosed
      (fun t => (continuous_const.mul continuous_id).comp_stronglyMeasurable (hX.2.2.1 t)
        |>.measurable) hpath isClosed_singleton 0
  have hlev (n : ℕ) := sweep_level_integral_bounds hα (hap n) (har n) hX hX0
  obtain ⟨hf, hi, hI⟩ := terminal_hitting_bound hpath
    (hX0.mono fun ω hω => by change r * X 0 ω ≤ a 0; rw [hω, mul_zero]; exact (hap 0).le)
    hamo (fun n => (har n).le) hat (fun n => hτ (a n)) (hτ r)
    (div_nonneg (add_nonneg baseMean_nonneg (edgeError_nonneg _ hr.le)) hr.le)
    (fun n => (hlev n).1) (fun n => (hlev n).2.1)
    (fun n => (le_div_iff₀ hr).2 (mul_comm _ r ▸ (hlev n).2.2.2))
  have hEq : (fun ω => ((hittingAfter Z {r} 0 ω).untopA : ℝ)) =ᵐ[P]
      fun ω => (fixationTime X ω : ℝ) := by
    filter_upwards [hf] with ω hw
    rw [← sInf_hit_eq_untopA hw, fixationTime]
    congr 2
    ext t
    change r * X t ω = r ↔ X t ω = 1
    calc
      r * X t ω = r ↔ r * X t ω = r * 1 := by rw [mul_one]
      _ ↔ _ := mul_right_inj' hr.ne'
  exact ⟨hf, hi.congr hEq, by
    rw [← integral_congr_ae hEq, mul_comm]
    exact (le_div_iff₀ hr).1 hI⟩

private theorem explosion_terminal_bound
    (hY : IsExplodingSolution ℱ P Y) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) :
    (∀ᵐ ω ∂P, hittingAfter Y {⊤} 0 ω ≠ ⊤) ∧
      Integrable (fun ω => (explosionTime Y ω : ℝ)) P ∧
      (∫ ω, (explosionTime Y ω : ℝ) ∂P) ≤ baseMean := by
  let a (n : ℕ) := ENNReal.ofReal ((n : ℝ) + 1)
  have ha : Monotone a := fun _ _ hij => ENNReal.ofReal_le_ofReal (add_le_add_left
    (Nat.cast_le.2 hij) 1)
  have hat : Tendsto a atTop (𝓝 ⊤) := ENNReal.tendsto_ofReal_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlev (n : ℕ) := mean_explosion_level (R := (n : ℝ) + 1) (by positivity) hY hY0
  obtain ⟨hf, hi, hI⟩ := terminal_hitting_bound hY.1
    (hY0.mono fun ω hw => hw ▸ bot_le) ha (fun _ => le_top) hat
    (fun n => isStoppingTime_hittingENNReal hY.2.1 hY.1 (a n))
    (isStoppingTime_hittingENNReal hY.2.1 hY.1 ⊤) baseMean_nonneg
    (fun n => (hlev n).1) (fun n => (hlev n).2.1)
    (fun n => (hlev n).2.2.trans_le (poissonPrimitive_one_le_baseMean (by positivity)))
  have hEq : (fun ω => ((hittingAfter Y {⊤} 0 ω).untopA : ℝ)) =ᵐ[P]
      fun ω => (explosionTime Y ω : ℝ) :=
    hf.mono fun ω hw => congrArg ((↑) : ℝ≥0 → ℝ) (sInf_hit_eq_untopA hw).symm
  exact ⟨hf, hi.congr hEq, (integral_congr_ae hEq).symm.trans_le hI⟩

private theorem untopA_mono_of_finite {a b : WithTop ℝ≥0} (ha : a ≠ ⊤)
    (hb : b ≠ ⊤) (hab : a ≤ b) : a.untopA ≤ b.untopA := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact WithTop.coe_le_coe.1 hab

private theorem sweep_level_le_fixation {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (hRr : R < √α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ P X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    ∀ᵐ ω ∂P, (hittingAfter (fun t ω => √α * X t ω) {R} 0 ω).untopA ≤ fixationTime X ω := by
  let r := √α
  let Z (t : ℝ≥0) (ω : Ω) := r * X t ω
  filter_upwards [hX0, (sweep_level_integral_bounds hα hR hRr hX hX0).1,
    (sweep_terminal_bound hα hX hX0).1] with ω hw hfin hterm
  have hEq : fixationTime X ω = (hittingAfter Z {r} 0 ω).untopA := by
    rw [← sInf_hit_eq_untopA hterm, fixationTime]
    congr 1
    ext t
    change X t ω = 1 ↔ r * X t ω = r
    calc
      X t ω = 1 ↔ r * X t ω = r * 1 := (mul_right_inj' (sqrt_pos.2 hα).ne').symm
      _ ↔ _ := by rw [mul_one]
  rw [hEq]
  exact untopA_mono_of_finite hfin hterm
    (hitting_mono_level (Z := Z) (continuous_const.mul (hX.2.1 ω))
      (by change r * X 0 ω ≤ R; rw [hw, mul_zero]; exact hR.le) hRr.le)

private theorem explosion_level_le_terminal {R : ℝ} (hR : 0 < R)
    (hY : IsExplodingSolution ℱ P Y) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) :
    ∀ᵐ ω ∂P, (hittingAfter Y {ENNReal.ofReal R} 0 ω).untopA ≤ explosionTime Y ω := by
  filter_upwards [hY0, (mean_explosion_level hR hY hY0).1, (explosion_terminal_bound hY hY0).1]
    with ω hw hfin hterm
  rw [explosionTime, sInf_hit_eq_untopA hterm]
  exact untopA_mono_of_finite hfin hterm (hitting_mono_level (hY.1 ω) (hw ▸ bot_le) le_top)

end Terminal

section Laplace

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_bounded_comp {f : Ω → ℝ} {g : ℝ → ℝ} (hf : AEMeasurable f P)
    (hg : Continuous g) {B : ℝ} (hB : ∀ᵐ ω ∂P, |g (f ω)| ≤ B) :
    Integrable (fun ω => g (f ω)) P :=
  (integrable_const B).mono' (hg.measurable.comp_aemeasurable hf).aestronglyMeasurable
    (hB.mono fun _ h => by simpa only [Real.norm_eq_abs] using h)

private theorem integral_discount_close {U V : Ω → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hU : Integrable U P) (hV : Integrable V P)
    (hUV : ∀ᵐ ω ∂P, 0 ≤ U ω ∧ U ω ≤ V ω) :
    |(∫ ω, exp (-(q * V ω)) ∂P) - ∫ ω, exp (-(q * U ω)) ∂P| ≤
      q * ((∫ ω, V ω ∂P) - ∫ ω, U ω ∂P) := by
  have hExp : Continuous fun x : ℝ => exp (-(q * x)) := by fun_prop
  have hbound {x : ℝ} (hx : 0 ≤ x) : |exp (-(q * x))| ≤ 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hq hx))
  have hUd := integrable_bounded_comp hU.aemeasurable hExp (hUV.mono fun _ h => hbound h.1)
  have hVd := integrable_bounded_comp hV.aemeasurable hExp
    (hUV.mono fun _ h => hbound (h.1.trans h.2))
  rw [← integral_sub hVd hUd, ← integral_sub hV hU, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hVd.sub hUd).abs ((hV.sub hU).const_mul q) ?_)
  filter_upwards [hUV] with ω hω
  rw [abs_of_nonpos (sub_nonpos.2 (exp_le_exp.mpr (by nlinarith [hω.2])))]
  have hdiff : 0 ≤ 1 - exp (-(q * (V ω - U ω))) :=
    sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hq (sub_nonneg.2 hω.2))))
  have hexp : exp (-(q * V ω)) = exp (-(q * U ω)) * exp (-(q * (V ω - U ω))) := by
    rw [← exp_add]
    congr 1
    ring
  have h1 := hbound hω.1
  rw [abs_of_pos (exp_pos _)] at h1
  calc
    _ = exp (-(q * U ω)) * (1 - exp (-(q * (V ω - U ω)))) := by rw [hexp]; ring
    _ ≤ 1 - exp (-(q * (V ω - U ω))) := mul_le_of_le_one_left hdiff h1
    _ ≤ _ := by linarith [Real.add_one_le_exp (-(q * (V ω - U ω)))]

end Laplace

private theorem tendsto_laplace_terminal
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {ℱ : ℝ → Filtration ℝ≥0 m} {P : ℝ → Measure Ω} (hP : ∀ α, IsProbabilityMeasure (P α))
    {X : ℝ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (P α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂P α, X α 0 ω = 0)
    {𝒢 : Filtration ℝ≥0 m'} {Q : Measure Ω'} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Ω' → ℝ≥0∞}
    (hY : IsExplodingSolution 𝒢 Q Y) (hY0 : ∀ᵐ ω ∂Q, Y 0 ω = 0) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun α => ∫ ω, exp (-(q * (√α * fixationTime (X α) ω))) ∂P α) atTop
      (𝓝 (∫ ω, exp (-(q * explosionTime Y ω)) ∂Q)) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have htol : 0 < δ / (4 * q) := by positivity
  obtain ⟨R, hR, hRb⟩ := exists_level_near_baseMean htol
  let τ (α : ℝ) (ω : Ω) := ((hittingAfter
    (fun t ω => √α * X α t ω) {R} 0 ω).untopA : ℝ)
  let σ (ω : Ω') := ((hittingAfter Y {ENNReal.ofReal R} 0 ω).untopA : ℝ)
  let A (α : ℝ) := ∫ ω, exp (-(q * (√α * fixationTime (X α) ω))) ∂P α
  let a (α : ℝ) := ∫ ω, exp (-(q * (√α * τ α ω))) ∂P α
  let b := ∫ ω, exp (-(q * σ ω)) ∂Q
  let B := ∫ ω, exp (-(q * explosionTime Y ω)) ∂Q
  have hcond := Metric.tendsto_nhds.1
    (tendsto_laplace_firstLevel hP hX hX0 hY hY0 hR hq) (δ / 4) (by positivity)
  have he := (tendsto_edgeError.comp tendsto_sqrt_atTop).eventually_lt_const htol
  filter_upwards [hcond, he, eventually_gt_atTop (0 : ℝ), eventually_lt_sqrt R]
    with α ha he hα hRa
  let : IsProbabilityMeasure (P α) := hP α
  have hr := sqrt_pos.2 hα
  have hs := sweep_terminal_bound hα (hX α hα) (hX0 α hα)
  have hsR := sweep_level_integral_bounds hα hR hRa (hX α hα) (hX0 α hα)
  have hdX := integral_discount_close hq.le (hsR.2.1.const_mul √α)
    (hs.2.1.const_mul √α)
    ((sweep_level_le_fixation hα hR hRa (hX α hα) (hX0 α hα)).mono fun ω hω =>
      ⟨mul_nonneg hr.le (NNReal.coe_nonneg _),
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hω) hr.le⟩)
  simp only [integral_const_mul] at hdX
  change |A α - a α| ≤ q * (√α * (∫ ω, (fixationTime (X α) ω : ℝ) ∂P α) -
    √α * (∫ ω, τ α ω ∂P α)) at hdX
  have hdX' : |A α - a α| ≤ q * (baseMean + edgeError √α - poissonPrimitive (fun _ => 1) R) :=
    hdX.trans (mul_le_mul_of_nonneg_left (sub_le_sub hs.2.2 hsR.2.2.1) hq.le)
  have hy := explosion_terminal_bound hY hY0
  have hyR := mean_explosion_level hR hY hY0
  have hdY := integral_discount_close hq.le hyR.2.1 hy.2.1
    ((explosion_level_le_terminal hR hY hY0).mono fun ω hω =>
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hω⟩)
  have hdY' : |B - b| ≤ q * (baseMean - poissonPrimitive (fun _ => 1) R) :=
    hdY.trans (mul_le_mul_of_nonneg_left (sub_le_sub hy.2.2 hyR.2.2.ge) hq.le)
  have h1 : q * (baseMean - poissonPrimitive (fun _ => 1) R) < δ / 4 := by
    have ht : q * (baseMean - poissonPrimitive (fun _ => 1) R) < q * (δ / (4 * q)) :=
      mul_lt_mul_of_pos_left (by linarith) hq
    convert ht using 1
    field_simp
  have h2 : q * edgeError √α < δ / 4 := by
    have ht := mul_lt_mul_of_pos_left he hq
    change q * edgeError √α < q * (δ / (4 * q)) at ht
    convert ht using 1
    field_simp
  change dist (a α) b < δ / 4 at ha
  rw [Real.dist_eq] at ha
  change dist (A α) B < δ
  rw [Real.dist_eq, show A α - B = (A α - a α) + (a α - b) - (B - b) by ring]
  have hd := (abs_sub ((A α - a α) + (a α - b)) (B - b)).trans
    (add_le_add_left (abs_add_le (A α - a α) (a α - b)) |B - b|)
  exact hd.trans_lt (by linarith [hdX', hdY', h1, h2, ha])

section BoundedContinuous

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Ω → ℝ}

private theorem exp_neg_mem_Icc {t : ℝ} (ht : 0 ≤ t) : exp (-t) ∈ Icc (0 : ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 ht)⟩

private theorem integral_polynomial_exp (hT : Integrable T P) (hT0 : ∀ ω, 0 ≤ T ω)
    (p : Polynomial ℝ) :
    (∫ ω, p.eval (exp (-T ω)) ∂P) =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i *
        (∫ ω, exp (-((i : ℝ) * T ω)) ∂P) := by
  have hI (i : ℕ) : Integrable (fun ω => exp (-T ω) ^ i) P :=
    integrable_bounded_comp (g := fun t : ℝ => exp (-t) ^ i) hT.aemeasurable (by fun_prop)
      (B := 1) (ae_of_all _ fun ω => by
        rw [abs_of_nonneg (pow_nonneg (exp_pos _).le _)]
        exact pow_le_one₀ (exp_pos _).le (exp_neg_mem_Icc (hT0 ω)).2)
  simp_rw [Polynomial.eval_eq_sum_range, integral_finsetSum _ (fun i _ => (hI i).const_mul _),
    integral_const_mul, ← Real.exp_nat_mul, mul_neg]

-- Truncating the inverse of the exponential removes its singularity at zero.
-- The error in the truncated region is controlled by the first moment of the duration.
private theorem polynomial_approx_integral (hT : Integrable T P) (hT0 : ∀ ω, 0 ≤ T ω)
    {g : ℝ → ℝ} (hg : Continuous g) {C L ε : ℝ} (hC : 0 ≤ C)
    (hgb : ∀ x, |g x| ≤ C) (hL : 0 < L) {p : Polynomial ℝ}
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - g (-log (max (exp (-L)) x))| < ε) :
    |(∫ ω, g (T ω) ∂P) - ∫ ω, p.eval (exp (-T ω)) ∂P| ≤
      ε + (2 * C / L) * (∫ ω, T ω ∂P) := by
  let f (x : ℝ) := p.eval (exp (-x))
  have hfc : Continuous f := p.continuous.comp (by fun_prop)
  have hgi := integrable_bounded_comp hT.aemeasurable hg (ae_of_all _ fun ω => hgb (T ω))
  have hfi := integrable_bounded_comp (P := P) hT.aemeasurable hfc
    (B := ε + C) (ae_of_all _ fun ω => by
      have h := hp _ (exp_neg_mem_Icc (hT0 ω))
      dsimp only [f]
      let z := g (-log (max (exp (-L)) (exp (-T ω))))
      have hz : |z| ≤ C := hgb _
      rw [show p.eval (exp (-T ω)) = (p.eval (exp (-T ω)) - z) + z by ring]
      exact (abs_add_le _ _).trans (add_le_add h.le hz))
  change |(∫ ω, g (T ω) ∂P) - ∫ ω, f (T ω) ∂P| ≤ _
  rw [← integral_sub hgi hfi, ← integral_const_mul,
    ← show (∫ _ : Ω, ε ∂P) = ε by simp, ← integral_add (integrable_const _) (hT.const_mul _)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hgi.sub hfi).abs ((integrable_const _).add (hT.const_mul _)) ?_)
  refine ae_of_all _ fun ω => ?_
  dsimp only [f]
  let t := T ω
  let u := -log (max (exp (-L)) (exp (-t)))
  have h := (hp _ (exp_neg_mem_Icc (hT0 ω))).le
  change |p.eval (exp (-t)) - g u| ≤ ε at h
  change |g t - p.eval (exp (-t))| ≤ ε + (2 * C / L) * t
  have hdiff : |g t - g u| ≤ (2 * C / L) * t := by
    by_cases ht : t ≤ L
    · have he : exp (-L) ≤ exp (-t) := exp_le_exp.mpr (neg_le_neg ht)
      have hu : u = t := by simp [u, max_eq_right he, log_exp]
      rw [hu, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (hT0 ω)
    · have hle : 2 * C ≤ (2 * C / L) * t := by
        calc
          _ = (2 * C / L) * L := by rw [div_mul_cancel₀ _ hL.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge ht) (by positivity)
      exact (abs_sub _ _).trans ((add_le_add (hgb t) (hgb u)).trans (by linarith))
  rw [show g t - p.eval (exp (-t)) = (g t - g u) - (p.eval (exp (-t)) - g u) by ring]
  exact (abs_sub _ _).trans (by linarith)

end BoundedContinuous

private theorem tendsto_boundedContinuous_of_laplace
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : ℝ → Measure Ω} (hP : ∀ α, IsProbabilityMeasure (P α))
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {T : ℝ → Ω → ℝ} {S : Ω' → ℝ}
    (hT0 : ∀ α ω, 0 ≤ T α ω) (hS0 : ∀ ω, 0 ≤ S ω) (hS : Integrable S Q)
    {D : ℝ} (hD : 0 ≤ D) (hSD : (∫ ω, S ω ∂Q) ≤ D)
    (hTD : ∀ᶠ α in atTop, Integrable (T α) (P α) ∧ (∫ ω, T α ω ∂P α) ≤ D)
    (hLap : ∀ q > 0,
      Tendsto (fun α => ∫ ω, exp (-(q * T α ω)) ∂P α) atTop
        (𝓝 (∫ ω, exp (-(q * S ω)) ∂Q)))
    {g : ℝ → ℝ} (hg : Continuous g) (hgb : ∃ C : ℝ, ∀ t, |g t| ≤ C) :
    Tendsto (fun α => ∫ ω, g (T α ω) ∂P α) atTop (𝓝 (∫ ω, g (S ω) ∂Q)) := by
  obtain ⟨C, hC⟩ := hgb
  have hC0 := (abs_nonneg _).trans (hC 0)
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  let L := 1 + 16 * C * D / δ
  have hL : 0 < L := by dsimp [L]; positivity
  have htL : (2 * C / L) * D < δ / 8 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    dsimp only [L]
    calc
      _ < 2 * C * D + δ / 8 := lt_add_of_pos_right _ (by positivity)
      _ = _ := by field_simp; ring
  let G (x : ℝ) := g (-log (max (exp (-L)) x))
  have hMax : Continuous fun x : ℝ => max (exp (-L)) x :=
    continuous_const.max continuous_id
  have hG : Continuous G := hg.comp ((hMax.log fun x =>
    ((exp_pos (-L)).trans_le (le_max_left _ x)).ne').neg)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 G hG.continuousOn
    (δ / 8) (by positivity)
  let A (α : ℝ) := ∫ ω, p.eval (exp (-T α ω)) ∂P α
  let B := ∫ ω, p.eval (exp (-S ω)) ∂Q
  have hMom (i : ℕ) :
      Tendsto (fun α => ∫ ω, exp (-((i : ℝ) * T α ω)) ∂P α) atTop
        (𝓝 (∫ ω, exp (-((i : ℝ) * S ω)) ∂Q)) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have (α : ℝ) : IsProbabilityMeasure (P α) := hP α
      simp
    · exact hLap i (Nat.cast_pos.2 hi)
  have hpLim : Tendsto A atTop (𝓝 B) := by
    dsimp only [B]
    rw [integral_polynomial_exp hS hS0]
    refine (tendsto_finsetSum _ fun i _ => (hMom i).const_mul (p.coeff i)).congr' ?_
    filter_upwards [hTD] with α hα
    let : IsProbabilityMeasure (P α) := hP α
    exact (integral_polynomial_exp hα.1 (hT0 α) p).symm
  filter_upwards [hTD, Metric.tendsto_nhds.1 hpLim (δ / 4) (by positivity)]
    with α hα hAB
  let : IsProbabilityMeasure (P α) := hP α
  let a := ∫ ω, g (T α ω) ∂P α
  let b := ∫ ω, g (S ω) ∂Q
  have ha : |a - A α| ≤ δ / 8 + (2 * C / L) * D :=
    (polynomial_approx_integral hα.1 (hT0 α) hg hC0 hC hL hp).trans
      (by gcongr; exact hα.2)
  have hb : |b - B| ≤ δ / 8 + (2 * C / L) * D :=
    (polynomial_approx_integral hS hS0 hg hC0 hC hL hp).trans
      (by gcongr)
  rw [Real.dist_eq] at hAB
  change dist a b < δ
  rw [Real.dist_eq, show a - b = (a - A α) + (A α - B) - (b - B) by ring]
  have hd := (abs_sub ((a - A α) + (A α - B)) (b - B)).trans
    (add_le_add_left (abs_add_le (a - A α) (A α - B)) |b - B|)
  exact hd.trans_lt (by linarith)

end Helpers

/-- **The rescaled recessive sweep duration converges to the explosion time.** Let `h = 0`.
For every sample space `Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α`
and processes `X_α` such that, for every `α > 0`, `X_α` solves the martingale problem for
`conditionedSweepDrift α 0` with `X_α 0 = 0` almost surely, and for every sample space `Ω'`,
filtration `𝒢`, probability measure `ν` and process `Y` solving `IsExplodingSolution 𝒢 ν Y`
with `Y 0 = 0` almost surely, `√α T*_α` converges in distribution to `T_Y*` as `α → ∞`, where
`T*_α = fixationTime X_α` and `T_Y* = explosionTime Y`: for every bounded continuous
`g : ℝ → ℝ`, `E[g (√α T*_α)] → E[g (T_Y*)]`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Lemma 6.3, equation (6.9) (not read; unverified). -/
public theorem tendsto_sqrt_mul_fixationTime (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) (Ω' : Type) [mΩ' : MeasurableSpace Ω']
    (𝒢 : Filtration ℝ≥0 mΩ') (ν : Measure Ω') [IsProbabilityMeasure ν] (Y : ℝ≥0 → Ω' → ℝ≥0∞)
    (hY : IsExplodingSolution 𝒢 ν Y) (hY0 : ∀ᵐ ω ∂ν, Y 0 ω = 0) (g : ℝ → ℝ)
    (hg : Continuous g) (hgb : ∃ C : ℝ, ∀ t, |g t| ≤ C) :
    Tendsto (fun α => ∫ ω, g (√α * fixationTime (X α) ω) ∂μ α) atTop
      (𝓝 (∫ ω, g (explosionTime Y ω) ∂ν))
    := by
  have hy := explosion_terminal_bound hY hY0
  have he := (tendsto_edgeError.comp tendsto_sqrt_atTop).eventually_lt_const one_pos
  apply tendsto_boundedContinuous_of_laplace hμ
    (fun α ω => mul_nonneg (sqrt_nonneg α) (NNReal.coe_nonneg _))
    (fun ω => NNReal.coe_nonneg (explosionTime Y ω)) hy.2.1
    (add_nonneg baseMean_nonneg zero_le_one) (hy.2.2.trans (le_add_of_nonneg_right zero_le_one))
    _ (fun q hq => tendsto_laplace_terminal hμ hX hX0 hY hY0 hq) hg hgb
  filter_upwards [eventually_gt_atTop (0 : ℝ), he] with α hα he
  let : IsProbabilityMeasure (μ α) := hμ α
  have hx := sweep_terminal_bound hα (hX α hα) (hX0 α hα)
  refine ⟨hx.2.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact hx.2.2.trans (add_le_add_right he.le _)

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
