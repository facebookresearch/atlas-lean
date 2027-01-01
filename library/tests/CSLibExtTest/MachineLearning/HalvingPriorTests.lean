/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HalvingPrior
import Mathlib.Tactic.NormNum

/-! # The halving algorithm with a prior: checks -/

open Cslib.MachineLearning.Halving

namespace CSLibExtTest.MachineLearning.HalvingPrior

variable {X : Type*}

-- The unit weights give back the halving algorithm's bound `2 ^ M ≤ |C|`.
example (C : Finset (X → Bool)) (S : List (X × Bool)) {c₀ : X → Bool} (hc₀ : c₀ ∈ C)
    (hcon : ∀ e ∈ S, c₀ e.1 = e.2) :
    2 ^ halvingMistakes C [] S ≤ C.card := by
  have h := (two_pow_priorHalvingMistakes_mul_le (fun _ => 1) C (fun _ _ => zero_le_one) S hc₀
    hcon).1
  rw [priorHalvingMistakes_one] at h
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  exact_mod_cast h

-- A prior of total mass `1` with weight `1 / 4` on the target: at most two mistakes.
example (π : (X → Bool) → ℝ) (C : Finset (X → Bool)) (hπ : ∀ c ∈ C, 0 ≤ π c)
    (hsum : ∑ c ∈ C, π c = 1) (S : List (X × Bool)) {c₀ : X → Bool} (hc₀ : c₀ ∈ C)
    (hcon : ∀ e ∈ S, c₀ e.1 = e.2) (hq : π c₀ = 1 / 4) :
    priorHalvingMistakes π C [] S ≤ 2 := by
  have h := (two_pow_priorHalvingMistakes_mul_le π C hπ S hc₀ hcon).2 hsum (by rw [hq]; norm_num)
  have h4 : Real.logb 2 (1 / π c₀) = 2 := by
    rw [hq, show (1 : ℝ) / (1 / 4) = 2 ^ (2 : ℝ) by norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  rw [h4] at h
  exact_mod_cast h

-- All the prior mass on the target: no mistake.
example (π : (X → Bool) → ℝ) (C : Finset (X → Bool)) (hπ : ∀ c ∈ C, 0 ≤ π c)
    (hsum : ∑ c ∈ C, π c = 1) (S : List (X × Bool)) {c₀ : X → Bool} (hc₀ : c₀ ∈ C)
    (hcon : ∀ e ∈ S, c₀ e.1 = e.2) (hq : π c₀ = 1) :
    priorHalvingMistakes π C [] S = 0 := by
  have h := (two_pow_priorHalvingMistakes_mul_le π C hπ S hc₀ hcon).2 hsum (by rw [hq]; norm_num)
  rw [hq, div_one, Real.logb_one] at h
  exact_mod_cast le_antisymm (by exact_mod_cast h) (Nat.zero_le _)

-- On the empty sequence there is no mistake, whatever the weights.
example (π : (X → Bool) → ℝ) (C : Finset (X → Bool)) :
    priorHalvingMistakes π C [] [] = 0 := rfl

end CSLibExtTest.MachineLearning.HalvingPrior
