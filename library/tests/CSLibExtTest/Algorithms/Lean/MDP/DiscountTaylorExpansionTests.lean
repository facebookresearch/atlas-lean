/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.DiscountTaylorExpansion

/-!
# Tests for the Taylor expansion of values in the discount factor

* The expansion for the value of a stochastic policy of a finite MDP, through `stochValue`,
  `policyKernel` and `policyReward`, with its remainder bound.
* On the one-state chain with reward `1`: the terms `D^k V_γ = 1 / (1 - γ)^(k+1)` at `γ = 1/2`;
  the series converges from `γ = 1/2` to `γ' = 9/10`; it diverges from `γ = 9/10` to
  `γ' = 1/2`, where `|γ' - γ| = 2/5 ≥ 1/10 = 1 - γ`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.DiscountTaylorExpansion

open Finset Matrix Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- The expansion for a stochastic policy: its value at discount `γ'` is the expansion around `γ`,
with `D` built from the policy's transition matrix. -/
example (M : MDP S A ℝ) (hM : M.Stochastic) (π : StochasticPolicy S A) {γ γ' : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ0' : 0 ≤ γ') (hγ1' : γ' < 1) (K : ℕ) :
    let D : (S → ℝ) → S → ℝ := fun f ↦
      mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (policyKernel M π *ᵥ f)
    stochValue M γ' hM hγ0' hγ1' π =
      ∑ k ∈ range (K + 1), (γ' - γ) ^ k • D^[k] (stochValue M γ hM hγ0 hγ1 π) +
        (γ' - γ) ^ (K + 1) • D^[K + 1] (stochValue M γ' hM hγ0' hγ1' π) :=
  (mrpValue_discount_taylor (policyKernel_mem hM π) hγ0 hγ1 hγ0' hγ1' (policyReward M π)).1 K

/-- The remainder of the policy expansion, for rewards bounded by `R`. -/
example (M : MDP S A ℝ) (hM : M.Stochastic) (π : StochasticPolicy S A) {γ γ' R : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ0' : 0 ≤ γ') (hγ1' : γ' < 1)
    (hR : ∀ s, |policyReward M π s| ≤ R) (K : ℕ) (s : S) :
    let D : (S → ℝ) → S → ℝ := fun f ↦
      mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (policyKernel M π *ᵥ f)
    |((γ' - γ) ^ (K + 1) • D^[K + 1] (stochValue M γ' hM hγ0' hγ1' π)) s| ≤
      (|γ' - γ| / (1 - γ)) ^ (K + 1) * (R / (1 - γ')) :=
  (mrpValue_discount_taylor (policyKernel_mem hM π) hγ0 hγ1 hγ0' hγ1' (policyReward M π)).2.1 _
    (abs_mrpValue_le (policyKernel_mem hM π) hγ0' hγ1' hR) K s

/-- The one-state chain. -/
theorem one_mem : (1 : Matrix Unit Unit ℝ) ∈ rowStochastic ℝ Unit := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- At `γ = 1/2`, the second term is the constant `8`. -/
example :
    (fun f : Unit → ℝ ↦ mrpValue 1 one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      ((1 : Matrix Unit Unit ℝ) *ᵥ f))^[2]
        (mrpValue 1 one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) fun _ ↦ 1) =
      fun _ ↦ 8 := by
  rw [(summable_discount_taylor_iff one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    0).1 2]
  norm_num

/-- The series converges from `γ = 1/2` to `γ' = 9/10`. -/
example :
    HasSum (fun k : ℕ ↦ (9 / 10 - 1 / 2 : ℝ) ^ k •
      (fun f : Unit → ℝ ↦ mrpValue 1 one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        ((1 : Matrix Unit Unit ℝ) *ᵥ f))^[k]
          (mrpValue 1 one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) fun _ ↦ 1))
      (mrpValue 1 one_mem (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) fun _ ↦ 1) :=
  (mrpValue_discount_taylor one_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) fun _ ↦ 1).2.2 (by norm_num [abs_of_pos])

/-- The series diverges from `γ = 9/10` to `γ' = 1/2`. -/
example :
    ¬ Summable (fun k : ℕ ↦ (1 / 2 - 9 / 10 : ℝ) ^ k •
      (fun f : Unit → ℝ ↦ mrpValue 1 one_mem (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num)
        ((1 : Matrix Unit Unit ℝ) *ᵥ f))^[k]
          (mrpValue 1 one_mem (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) fun _ ↦ 1)) := by
  rw [(summable_discount_taylor_iff one_mem (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num)
    (1 / 2)).2]
  rw [abs_of_neg (by norm_num)]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.DiscountTaylorExpansion
