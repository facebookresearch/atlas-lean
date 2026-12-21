/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.Probability.AntitheticSampling

/-! # Antithetic variance at equal evaluation counts -/

noncomputable section

open MeasureTheory ProbabilityTheory MathlibExt.Probability

namespace AntitheticSamplingTest

private def coin : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

private def bit (b : Bool) : ℝ := if b then 1 else 0

-- Direct enumeration: the independent average takes values 0, 1/2, 1/2, 1.
private lemma integral_two_coins (h : Bool × Bool → ℝ) :
    (coin.prod coin)[h] =
      (h (false, false) + h (false, true) + h (true, false) + h (true, true)) / 4 := by
  have hLp : MemLp h 2 (coin.prod coin) := .of_discrete
  rw [integral_prod h (hLp.integrable one_le_two)]
  simp only [coin, integral_bernoulliMeasure, smul_eq_mul]
  ring

private lemma var_independent : Var[fun p : Bool × Bool ↦ (bit p.1 + bit p.2) / 2; coin.prod coin] =
    1 / 8 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_two_coins, integral_two_coins]
  norm_num [Pi.pow_apply, bit]

private def meanFourBits (p : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  (bit p.1.1 + bit p.1.2 + bit p.2.1 + bit p.2.2) / 4

-- Enumerate all 16 outcomes by integrating over two independent two-bit blocks.
private lemma var_four_independent :
    Var[meanFourBits; (coin.prod coin).prod (coin.prod coin)] = 1 / 16 := by
  let μ := coin.prod coin
  have split (g : (Bool × Bool) × (Bool × Bool) → ℝ) :
      (μ.prod μ)[g] = μ[fun p ↦ μ[fun q ↦ g (p, q)]] := by
    have hg : MemLp g 2 (μ.prod μ) := .of_discrete
    exact integral_prod g (hg.integrable one_le_two)
  rw [variance_eq_sub MemLp.of_discrete, split, split]
  simp only [μ, integral_two_coins, Pi.pow_apply]
  norm_num [meanFourBits, bit]

private lemma var_bit : Var[bit; coin] = 1 / 4 := by
  rw [variance_eq_sub MemLp.of_discrete]
  norm_num [Pi.pow_apply, coin, bit, integral_bernoulliMeasure]

private lemma var_constant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : ℝ) : Var[fun _ : Ω ↦ a; μ] = 0 := by
  simpa only [Pi.zero_apply, add_zero, variance_zero] using
    variance_const_add (X := (0 : Ω → ℝ)) (μ := μ) aestronglyMeasurable_const a

-- Perfect anticorrelation cancels both outcomes to 1/2; reusing the bit instead increases
-- variance. Compute both covariances directly to check the signs and correlation ratios.
example : Var[fun b ↦ (bit b + (1 - bit b)) / 2; coin] = 0 ∧
    Var[fun b ↦ (bit b + (1 - bit b)) / 2; coin] <
      Var[fun p : Bool × Bool ↦ (bit p.1 + bit p.2) / 2; coin.prod coin] ∧
    cov[bit, fun b ↦ 1 - bit b; coin] = -1 / 4 ∧
    cov[bit, fun b ↦ 1 - bit b; coin] / Var[bit; coin] = -1 := by
  have hpair : (fun b ↦ (bit b + (1 - bit b)) / 2) = fun _ ↦ (1 / 2 : ℝ) := by
    funext b
    ring
  have hc : cov[bit, fun b ↦ 1 - bit b; coin] = -1 / 4 := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    norm_num [Pi.mul_apply, coin, bit, integral_bernoulliMeasure]
  rw [hpair, var_constant, var_independent, hc, var_bit]
  norm_num

example : Var[fun b ↦ (bit b + bit b) / 2; coin] = 1 / 4 ∧
    Var[fun p : Bool × Bool ↦ (bit p.1 + bit p.2) / 2; coin.prod coin] <
      Var[fun b ↦ (bit b + bit b) / 2; coin] ∧
    cov[bit, bit; coin] = 1 / 4 ∧ cov[bit, bit; coin] / Var[bit; coin] = 1 := by
  have hpair : (fun b ↦ (bit b + bit b) / 2) = bit := by
    funext b
    ring
  have hbit : MemLp bit 2 coin := .of_discrete
  rw [hpair, var_independent, covariance_self hbit.aemeasurable, var_bit]
  norm_num

-- At zero population variance both designs are constant, so no correlation is needed.
example : Var[fun _ : Bool ↦ (3 : ℝ); coin] = 0 ∧
    Var[fun _ : Bool × Bool ↦ (3 : ℝ); coin.prod coin] = 0 :=
  ⟨var_constant coin 3, var_constant (coin.prod coin) 3⟩

-- For the identity on [0,1], the reflected observation's covariance is minus the
-- identity's variance. Its pair average is exactly 1/2, including the endpoints.
example : cov[((↑) : unitInterval → ℝ), fun u ↦ (unitInterval.symm u : ℝ); volume] ≤ 0 ∧
    ∀ u : unitInterval, ((u : ℝ) + (unitInterval.symm u : ℝ)) / 2 = 1 / 2 := by
  have hX : MemLp ((↑) : unitInterval → ℝ) 2 volume :=
    .of_bound continuous_subtype_val.measurable.aestronglyMeasurable 1
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg u)]
        exact unitInterval.le_one u)
  constructor
  · simp_rw [unitInterval.coe_symm_eq]
    rw [covariance_const_sub_right (hX.integrable one_le_two), covariance_self hX.aemeasurable]
    exact neg_nonpos.mpr (variance_nonneg _ _)
  · intro u
    rw [unitInterval.coe_symm_eq]
    ring

-- Client: use the public formula with one pair made from a single repeated bit.
example :
    Var[Stratification.plainMean (fun b ↦ (bit b + bit b) / 2) 1;
      Measure.pi (fun _ : Fin 1 ↦ coin)] = 1 / 4 := by
  have hbit : MemLp bit 2 coin := .of_discrete
  have h := variance_antithetic_sampling.1 hbit (.refl hbit.aemeasurable) (by decide : 0 < 1)
  rw [h.1, covariance_self hbit.aemeasurable, var_bit]
  norm_num

-- Two pairs, each repeating its bit, average to the mean of two independent bits.
-- Four unpaired evaluations instead average four independent bits. Check both
-- public formulas against those separately enumerated product-law variances.
example :
    Var[Stratification.plainMean (fun b ↦ (bit b + bit b) / 2) 2;
      Measure.pi (fun _ : Fin 2 ↦ coin)] =
      Var[fun p : Bool × Bool ↦ (bit p.1 + bit p.2) / 2; coin.prod coin] ∧
    Var[Stratification.plainMean bit 4; Measure.pi (fun _ : Fin 4 ↦ coin)] =
      Var[meanFourBits; (coin.prod coin).prod (coin.prod coin)] := by
  have hbit : MemLp bit 2 coin := .of_discrete
  have h := variance_antithetic_sampling.1 hbit (.refl hbit.aemeasurable) (by decide : 0 < 2)
  rw [h.1, h.2.1, covariance_self hbit.aemeasurable, var_bit, var_independent, var_four_independent]
  norm_num

-- Client: the second clause also handles a nonincreasing integrand.
example : cov[fun u : unitInterval ↦ -(u : ℝ), fun u ↦ -(unitInterval.symm u : ℝ); volume] ≤ 0 :=
  variance_antithetic_sampling.{0}.2 (.inr fun _ _ h ↦ neg_le_neg h)

end AntitheticSamplingTest
