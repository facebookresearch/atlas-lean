/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ProductChainValue
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the value of the product chain

The examples assume the stochasticity and discount hypotheses that they display; every other
hypothesis is proved.

* The chain on $\{0, 1, 2\}$ that goes from $0$ to $1$ or $2$ with probability $1/2$ each, with
  $1$ and $2$ absorbing, and the reward $1$ at $1$ and $0$ elsewhere, for $0 \le \gamma < 1$:
  $U(1, 2) = 1/(1 - \gamma) = |V(1) - V(2)|$, so the bound on differences of values is attained
  at this pair, and $U(0, 0) = \gamma/(2(1 - \gamma))$, which is $1/2$ at $\gamma = 1/2$: the
  value of the product chain at a pair of equal states can be positive.
* For a stochastic policy of a finite Markov decision process with stochastic transitions, the
  bound on the differences of its values.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ProductChainValue

open Matrix Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.ProductChainValue

-- The chain of the example.
private noncomputable def P3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 1 / 2; 0, 1, 0; 0, 0, 1]

-- It is row-stochastic.
private theorem hP3 : P3 ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun a b => ?_, fun a => ?_⟩ <;> fin_cases a <;> try fin_cases b
  all_goals norm_num [P3, Fin.sum_univ_three]

-- The reward of the example.
private def r3 : Fin 3 → ℝ := ![0, 1, 0]

-- The value of the product chain of the example.
private theorem productChainValue_P3 {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    productChainValue P3 hP3 hγ0 hγ1 r3 = !![γ / (2 * (1 - γ)), 1 + γ / (2 * (1 - γ)),
      γ / (2 * (1 - γ)); 1 + γ / (2 * (1 - γ)), 0, 1 / (1 - γ);
      γ / (2 * (1 - γ)), 1 / (1 - γ), 0] := by
  have hγ : (1 : ℝ) - γ ≠ 0 := by linarith
  refine ((productChainValue_eq hP3 hγ0 hγ1 r3).2 _ fun s t => ?_).symm
  fin_cases s <;> fin_cases t <;> simp [P3, r3, Fin.sum_univ_three] <;> field_simp <;> ring

-- The value of the chain of the example.
private theorem mrpValue_P3 {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    mrpValue P3 hP3 hγ0 hγ1 r3 = ![γ / (2 * (1 - γ)), 1 / (1 - γ), 0] := by
  have hγ : (1 : ℝ) - γ ≠ 0 := by linarith
  refine (eq_mrpValue hP3 hγ0 hγ1 fun s => ?_).symm
  fin_cases s <;> simp [P3, r3, Fin.sum_univ_three]
  · field_simp
  · field_simp; ring

-- Test section: the bound is attained at the pair of absorbing states.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    productChainValue P3 hP3 hγ0 hγ1 r3 1 2 = 1 / (1 - γ) ∧
      |mrpValue P3 hP3 hγ0 hγ1 r3 1 - mrpValue P3 hP3 hγ0 hγ1 r3 2| =
        productChainValue P3 hP3 hγ0 hγ1 r3 1 2 := by
  have h1 : (0 : ℝ) < 1 - γ := by linarith
  rw [productChainValue_P3, mrpValue_P3]
  change 1 / (1 - γ) = 1 / (1 - γ) ∧ |1 / (1 - γ) - 0| = 1 / (1 - γ)
  rw [sub_zero]
  exact ⟨rfl, abs_of_pos (one_div_pos.2 h1)⟩

-- Test section: the value at the pair of equal states `(0, 0)` is positive, `1/2` at `γ = 1/2`.
example :
    productChainValue P3 hP3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) r3 0 0 = 1 / 2 := by
  rw [productChainValue_P3]
  norm_num

-- Test section: for a stochastic policy of a finite Markov decision process, the bound on the
-- differences of its values.
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} (hM : M.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : StochasticPolicy S A) (s t : S) :
    |stochValue M γ hM hγ0 hγ1 π s - stochValue M γ hM hγ0 hγ1 π t| ≤
      productChainValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (policyReward M π) s t :=
  abs_mrpValue_sub_le _ hγ0 hγ1 _ s t

end CSLibExtTest.Algorithms.Lean.MDP.ProductChainValue
