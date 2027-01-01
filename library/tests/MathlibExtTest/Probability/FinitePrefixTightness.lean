/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FinitePrefixTightness
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-! # Tests for when a language model stops with probability 1

On one token, the model that stops with probability $p(n)$ after every prefix of $n$ tokens:

* with $p(n) = 1/(n + 2)^2$, it gives a finite answer with probability $1/2$;
* with $p(n) = 1/(n + 2)$, it gives a finite answer with probability $1$ and an infinite mean
  number of tokens;
* with $p(n) = 1/10$, it gives a finite answer with probability $1$;
* with $p(n) = 0$, its probability of a finite answer is less than $1$.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace MathlibExtTest.Probability.FinitePrefixTightness

open MathlibExt.Probability.FinitePrefix
open scoped ENNReal

-- the model on one token that stops with probability `p n` after a prefix of `n` tokens
private noncomputable def model (p : ℕ → ℝ≥0∞) (hp : ∀ n, p n ≤ 1) :
    List Unit → PMF (Option Unit) :=
  fun w => PMF.ofFintype (fun o => Option.elim o (p w.length) fun _ => 1 - p w.length)
    (by simp [Fintype.sum_option, add_tsub_cancel_of_le (hp w.length)])

-- its stopping probability
private lemma eosProb_model (p : ℕ → ℝ≥0∞) (hp : ∀ n, p n ≤ 1) (w : List Unit) :
    eosProb (model p hp) w = p w.length := by
  simp [eosProb, model]

-- `1/(n + 2)` and its square are at most 1
private lemma inv_add_two_le_one (n : ℕ) : ((n : ℝ≥0∞) + 2)⁻¹ ≤ 1 :=
  ENNReal.inv_le_one.2 (le_add_left (by norm_num))

/-- With $p(n) = 1/(n + 2)^2$, the model gives a finite answer with probability $1/2$. -/
example : totalTerminatedMass (model (fun n => ((n : ℝ≥0∞) + 2)⁻¹ ^ 2)
    fun n => pow_le_one₀ zero_le (inv_add_two_le_one n)) = 2⁻¹ :=
  totalTerminatedMass_eq_half _ (eosProb_model _ _)

/-- With $p(n) = 1/(n + 2)$, the model gives a finite answer with probability $1$ and an infinite
mean number of tokens. -/
example : totalTerminatedMass (model (fun n => ((n : ℝ≥0∞) + 2)⁻¹) inv_add_two_le_one) = 1 ∧
    ∑' n, survivalMass (model (fun n => ((n : ℝ≥0∞) + 2)⁻¹) inv_add_two_le_one) (n + 1) = ∞ :=
  totalTerminatedMass_eq_one_and_tsum_survivalMass _ (eosProb_model _ _)

/-- With $p(n) = 1/10$, the model gives a finite answer with probability $1$. -/
example :
    totalTerminatedMass (model (fun _ => 10⁻¹) fun _ => ENNReal.inv_le_one.2 (by norm_num)) = 1 :=
  totalTerminatedMass_eq_one_of_le _ (fun _ => 10⁻¹)
    (fun w => (eosProb_model (fun _ => 10⁻¹) _ w).ge)
    (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num))

/-- With $p(n) = 0$, the probability of a finite answer is less than $1$. -/
example : totalTerminatedMass (model (fun _ => 0) fun _ => zero_le) < 1 :=
  (totalTerminatedMass_lt_one_of_le _ (fun _ => 0) (fun w => (eosProb_model (fun _ => 0) _ w).le)
    (fun _ => by norm_num) (by simp)).2

end MathlibExtTest.Probability.FinitePrefixTightness
