/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Quadratic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

/-!
# The generator on powers

Exponents are encoded by their predecessors as in the moment hierarchy. The zero coefficient
of neutral mutation at order one makes the truncated predecessor harmless.
-/

open MeasureTheory Set Filter
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted
open MathlibExt.Biology.PopulationGenetics.Diffusion (generator generator_pow)

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Moment of positive order `a + 1`. -/
@[expose] public def powerMoment (a : ℕ) : State → ℝ := pairing (fun z => z ^ (a + 1))

/-- The positive moments of a state have absolute value at most one. -/
public lemma powerMoment_bound (a : ℕ) (ν : State) : |powerMoment a ν| ≤ 1 := by
  unfold powerMoment pairing
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x => ?_)).trans_eq
    (by simp)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg x.property.1 _)]
  exact pow_le_one₀ x.property.1 x.property.2

/-- A continuous test on `[0,1]` is integrable against each state by
`Continuous.integrable_of_hasCompactSupport`. -/
private lemma int_test {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (ν : State) :
    Integrable (fun x : unitInterval => f x) (ν.toMeasure : Measure unitInterval) := by
  exact hf.domRestrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pairing a sum of two continuous tests on `[0,1]` with a state is additive. -/
public lemma pairing_sum {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    pairing (fun z => f z + g z) = fun x => pairing f x + pairing g x := by
  funext x
  exact integral_add (int_test hf x) (int_test hg x)

/-- Polarization of the variance rate for continuous tests on `[0,1]`. -/
public lemma varianceRate_sum (w θ : ℝ) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (x : State) :
    varianceRate w θ (fun z => f z + g z) x - varianceRate w θ f x - varianceRate w θ g x =
      2 * (2 * w * θ * covariance x f g) := by
  have he : (fun z => (f z + g z) * (f z + g z)) =
      fun z => f z * f z + g z * g z + 2 * (f z * g z) := by funext z; ring
  have ht : pairing (fun z => 2 * (f z * g z)) x = 2 * pairing (fun z => f z * g z) x :=
    integral_const_mul _ _
  unfold varianceRate covariance
  rw [he, pairing_sum hf hg,
    pairing_sum (f := fun z => f z * f z + g z * g z) (g := fun z => 2 * (f z * g z))
      (by fun_prop) (by fun_prop),
    pairing_sum (f := fun z => f z * f z) (g := fun z => g z * g z) (by fun_prop) (by fun_prop)]
  simp only [ht]
  ring

/-- The covariance of powers of positive orders `a + 1` and `b + 1` merges their orders
and subtracts the product of their moments. -/
public lemma covariance_powers (a b : ℕ) (ν : State) :
    covariance ν (fun z => z ^ (a + 1)) (fun z => z ^ (b + 1)) =
      powerMoment (a + b + 1) ν - powerMoment a ν * powerMoment b ν := by
  unfold covariance powerMoment
  simp only [← pow_add, show a + 1 + (b + 1) = a + b + 1 + 1 by omega]

private lemma mutation_power (σ : ℝ) (a : ℕ) (z : ℝ) :
    mutation σ (fun x => x ^ (a + 1)) z =
      (a + 1 : ℝ) * a * (z ^ (a - 1 + 1) - z ^ (a + 1)) +
        σ * (a + 1 : ℝ) * (z ^ (a + 1 + 1) - z ^ (a + 1)) := by
  have h := generator_pow (a + 1) z
  rw [generator, Nat.cast_choose_two, Nat.add_sub_cancel] at h
  rw [mutation, generator, (hasDerivAt_pow (a + 1) z).deriv, Nat.add_sub_cancel]
  rw [(hasDerivAt_pow (a + 1) z).deriv, Nat.add_sub_cancel] at h
  cases a with
  | zero => norm_num; ring
  | succ a =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ] at h ⊢
    linear_combination 2 * h

private lemma pairing_mutation (σ : ℝ) (a : ℕ) (ν : State) :
    pairing (mutation σ (fun x => x ^ (a + 1))) ν =
      (a + 1 : ℝ) * a * (powerMoment (a - 1) ν - powerMoment a ν) +
        σ * (a + 1 : ℝ) * (powerMoment (a + 1) ν - powerMoment a ν) := by
  have h (b : ℕ) := int_test (f := fun z => z ^ (b + 1)) (by fun_prop) ν
  simp only [powerMoment, pairing, mutation_power]
  rw [← integral_sub (h (a - 1)) (h a), ← integral_sub (h (a + 1)) (h a),
    ← integral_const_mul, ← integral_const_mul]
  exact integral_add (((h (a - 1)).sub (h a)).const_mul ((a + 1 : ℝ) * a))
    (((h (a + 1)).sub (h a)).const_mul (σ * (a + 1 : ℝ)))

/-- The drift of a positive moment separates into a degree-lowering neutral term, an
individual selection term, and the covariance with group fitness. -/
public lemma drift_power (w θ σ ρ : ℝ) (a : ℕ) (ν : State) :
    drift w θ σ ρ (fun x => x ^ (a + 1)) ν =
      (a + 1 : ℝ) * a * (powerMoment (a - 1) ν - powerMoment a ν) +
      σ * (a + 1 : ℝ) * (powerMoment (a + 1) ν - powerMoment a ν) +
      w * θ * ρ * (powerMoment (a + 1) ν - powerMoment a ν * powerMoment 0 ν) := by
  rw [drift, pairing_mutation]
  have he : groupFitness = fun z : ℝ => z ^ (0 + 1 : ℕ) := by funext z; simp [groupFitness]
  rw [he, covariance_powers, Nat.add_zero]

end Domains.Biology.PopulationGenetics.TwoScaleSelection
