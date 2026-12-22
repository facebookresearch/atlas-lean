/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AsymmetricREINFORCEConvergence
public import CSLibExtTest.MachineLearning.AsymmetricREINFORCETests
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the convergence of expected asymmetric REINFORCE on softmax logits

Two responses with the uniform behavior policy `unif` of `AsymmetricREINFORCETests`, and the softmax
family with the identity enumeration of `Fin 2`.

* A baseline above the smallest reward: with the rewards `1, 0` and `V = 1/4`, `V^μ - V = 1/4`, and
  at the largest learning rate allowed, `η = 4`, the iterates converge from every start to the limit
  policy `(1, 0)`: the probability of the second response, whose reward is below the baseline,
  tends to `0`.
* A behavior policy without full support and a baseline equal to the smallest reward: the Dirac
  policy `dirac₀` at the first response, the rewards `1, 0` and `V = 0`, so `V^μ - V = 1`, at the
  endpoint learning rate `η = 1`. The limit policy is `dirac₀`, and from every start the probability
  of the second response tends to `0`.
* Negative control for the learning-rate hypothesis: with the constant rewards `1` and `V = 0`,
  `V^μ - V = 1` and the limit policy is `(1/2, 1/2)`. At the learning rate `η = 4 log 3 > 1`, the
  logits `(log 3, 0)` are sent to `(0, log 3)` and back, so the iterates alternate between
  `(3/4, 1/4)` and `(1/4, 3/4)` and do not converge.
-/

@[expose] public section

namespace Cslib.MachineLearning.AsymmetricREINFORCEConvergenceTests

open Convexity Finset Filter Topology
open Cslib.MachineLearning.AsymmetricREINFORCE
open Cslib.MachineLearning.AsymmetricREINFORCETests

/-! ### A baseline above the smallest reward -/

lemma four_le : (4 : ℝ) ≤ 1 / (expectedReward r₁ unif - 1 / 4) := by
  rw [expectedReward_r₁]
  norm_num

-- With the rewards `1, 0`, the baseline `1/4` and `η = 4 = 1 / (V^μ - V)`, the probability of the
-- second response tends to `0` from every start.
example (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t => ((softmaxFamily (Equiv.refl (Fin 2))).policy
      (softmaxLogits unif r₁ (1 / 4) (Equiv.refl (Fin 2)) 4 θ₀ t)).weights 1) atTop (𝓝 0) := by
  have h := tendsto_weights_softmaxLogits unif r₁ lt_r₁ (Equiv.refl (Fin 2)) (by norm_num)
    four_le θ₀ 1
  rwa [limitPolicy_r₁] at h

/-! ### A behavior policy without full support -/

lemma one_le : (1 : ℝ) ≤ 1 / (expectedReward r₁ dirac₀ - 0) := by
  rw [expectedReward_dirac₀]
  norm_num

-- With the Dirac behavior policy at the first response, the rewards `1, 0`, the baseline
-- `V = 0 = min r` and `η = 1 = 1 / (V^μ - V)`, the probability of the second response tends to `0`
-- from every start.
example (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t => ((softmaxFamily (Equiv.refl (Fin 2))).policy
      (softmaxLogits dirac₀ r₁ 0 (Equiv.refl (Fin 2)) 1 θ₀ t)).weights 1) atTop (𝓝 0) := by
  have h := tendsto_weights_softmaxLogits dirac₀ r₁ lt_dirac₀ (Equiv.refl (Fin 2)) one_pos
    one_le θ₀ 1
  rwa [limitPolicy_dirac₀, dirac₀_weights] at h

/-! ### Negative control for the learning rate -/

lemma lt_one : (0 : ℝ) < expectedReward (fun _ : Fin 2 => (1 : ℝ)) unif := by
  rw [expectedReward, ← Finset.sum_mul, StdSimplex.total_of_fintype]
  norm_num

lemma expectedReward_one : expectedReward (fun _ : Fin 2 => (1 : ℝ)) unif = 1 := by
  rw [expectedReward, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- The logits `(log 3, 0)`. -/
noncomputable def θA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3, 0]

/-- The logits `(0, log 3)`. -/
noncomputable def θB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.log 3]

lemma softmax_θA : Real.softmax (WithLp.ofLp θA) = ![3 / 4, 1 / 4] := by
  funext j
  simp only [Real.softmax, θA, Fin.sum_univ_two]
  fin_cases j <;> simp [Real.exp_log (by norm_num : (0 : ℝ) < 3)] <;> norm_num

lemma softmax_θB : Real.softmax (WithLp.ofLp θB) = ![1 / 4, 3 / 4] := by
  funext j
  simp only [Real.softmax, θB, Fin.sum_univ_two]
  fin_cases j <;> simp [Real.exp_log (by norm_num : (0 : ℝ) < 3)] <;> norm_num

-- One step of the update at `η = 4 log 3` from logits `θ` with softmax `s`.
lemma step (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    WithLp.ofLp (θ + (4 * Real.log 3) • direction unif (fun _ => 1) 0
      (softmaxFamily (Equiv.refl (Fin 2))) ⟨θ, trivial⟩) j =
      θ j + 4 * Real.log 3 * (1 / 2 - Real.softmax (WithLp.ofLp θ) j) := by
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [direction_softmaxFamily_apply, expectedReward_one, unif_weights]
  ring

lemma stepA : θA + (4 * Real.log 3) • direction unif (fun _ => 1) 0
    (softmaxFamily (Equiv.refl (Fin 2))) ⟨θA, trivial⟩ = θB := by
  refine (WithLp.ofLp_injective 2) (funext fun j => ?_)
  rw [step, softmax_θA]
  fin_cases j <;> simp [θA, θB] <;> ring

lemma stepB : θB + (4 * Real.log 3) • direction unif (fun _ => 1) 0
    (softmaxFamily (Equiv.refl (Fin 2))) ⟨θB, trivial⟩ = θA := by
  refine (WithLp.ofLp_injective 2) (funext fun j => ?_)
  rw [step, softmax_θB]
  fin_cases j <;> simp [θA, θB] <;> ring

-- The logits alternate between `θA` and `θB`.
lemma softmaxLogits_two_mul (k : ℕ) :
    softmaxLogits unif (fun _ => 1) 0 (Equiv.refl (Fin 2)) (4 * Real.log 3) θA (2 * k) = θA := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, softmaxLogits_succ, softmaxLogits_succ, ih,
      stepA, stepB]

-- The learning rate `4 log 3` exceeds `1 / (V^μ - V) = 1`.
example : 1 / (expectedReward (fun _ : Fin 2 => (1 : ℝ)) unif - 0) < 4 * Real.log 3 := by
  rw [expectedReward_one, sub_zero, div_one]
  have : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  linarith

-- At `η = 4 log 3` the probability of the first response is `3/4` at every even time, so it does
-- not converge to its limit-policy value `1/2`.
example : ¬ Tendsto (fun t => ((softmaxFamily (Equiv.refl (Fin 2))).policy
    (softmaxLogits unif (fun _ => 1) 0 (Equiv.refl (Fin 2)) (4 * Real.log 3) θA t)).weights 0)
      atTop (𝓝 ((limitPolicy unif (fun _ => 1) 0 lt_one).weights 0)) := by
  intro h
  rw [limitPolicy_const, unif_weights] at h
  have heven : ∀ k, ((softmaxFamily (Equiv.refl (Fin 2))).policy
      (softmaxLogits unif (fun _ => 1) 0 (Equiv.refl (Fin 2)) (4 * Real.log 3) θA (2 * k))).weights
        0 = 3 / 4 := by
    intro k
    rw [softmaxLogits_two_mul, weights_softmaxFamily, softmax_θA]
    simp
  have h2 := h.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have h3 : Tendsto (fun _ : ℕ => (3 / 4 : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, id]
    exact heven k
  have := tendsto_nhds_unique h3 tendsto_const_nhds
  norm_num at this

end Cslib.MachineLearning.AsymmetricREINFORCEConvergenceTests
