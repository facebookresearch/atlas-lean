/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.RewardsWithMemory

/-!
# Tests for rewards with a finite memory

* A memory with one value: the value with memory is the discounted value of the process with the
  reward of that value, and the bound by the optimal value of the product process applies (the
  process, the policy and the discount are taken as parameters).
* Fetching before acting with `γ = 9/10`: the optimal value from home with the shop not yet
  visited is `81/10`; the policy that always goes gets `81/19` and the policy that always stays
  gets `0`.
* Fetching before acting with `γ = 0`: no policy gets more than `0` from home with the shop not yet
  visited.
-/

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy
open Cslib.Algorithms.Lean.MarkovDecision.RewardsWithMemory

namespace CSLibExtTest.Algorithms.Lean.MDP.RewardsWithMemory

/-! ### A memory with one value -/

-- With one memory value the value with memory is the discounted value, and it is at most the
-- optimal value of the product process.
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A] (M : MDP S A ℝ)
    (hM : M.Stochastic) {available : S → Set A} (π : HistoryPolicy available) (s₀ : S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    memoryValue M hM (fun _ _ _ _ ↦ ()) (fun _ ↦ M.reward) () π s₀ γ =
        discountedValue M hM π s₀ γ ∧
      discountedValue M hM π s₀ γ ≤
        optimalValue (productMDP M (fun _ _ _ _ ↦ ()) (fun _ ↦ M.reward)) γ
          (productMDP_stochastic hM _ _) hγ0 hγ1 ((), s₀) :=
  ⟨rfl, memoryValue_le_optimalValue M hM (fun _ _ _ _ ↦ ()) (fun _ ↦ M.reward) () π s₀ hγ0 hγ1⟩

/-! ### Fetching before acting -/

-- With `γ = 9/10` the optimal value is `81/10`, the policy that always goes gets `81/19` and the
-- policy that always stays gets `0`.
example :
    optimalValue (productMDP homeShop shopVisited homeAfterShop) (9 / 10)
        (productMDP_stochastic homeShop_stochastic shopVisited homeAfterShop) (by norm_num)
        (by norm_num) (false, false) = 81 / 10 ∧
      memoryValue homeShop homeShop_stochastic shopVisited homeAfterShop false
        (ofStationary fun _ ↦ true) false (9 / 10) = 81 / 19 ∧
      memoryValue homeShop homeShop_stochastic shopVisited homeAfterShop false
        (ofStationary fun _ ↦ false) false (9 / 10) = 0 := by
  obtain ⟨h1, h2⟩ := memoryValue_ofStationary_lt_homeShop (γ := 9 / 10) (by norm_num)
    (by norm_num)
  refine ⟨h1.trans (by norm_num), (h2 fun _ ↦ true).1.trans (by norm_num),
    (h2 fun _ ↦ false).1.trans (by norm_num)⟩

-- With `γ = 0` no policy gets more than `0` from home with the shop not yet visited.
example (π : HistoryPolicy fun _ : Bool ↦ (Set.univ : Set Bool)) :
    memoryValue homeShop homeShop_stochastic shopVisited homeAfterShop false π false 0 ≤ 0 := by
  have h := memoryValue_le_optimalValue homeShop homeShop_stochastic shopVisited homeAfterShop
    false π false le_rfl zero_lt_one
  -- The optimal value for `γ = 0` is the largest reward of one step.
  set V : Bool × Bool → ℝ := fun x ↦ homeAfterShop x.1 x.2 false with hV
  have hbell : bellman (productMDP homeShop shopVisited homeAfterShop) 0 V = V := by
    funext x
    obtain ⟨q, s⟩ := x
    have hqv : ∀ a, qValue (productMDP homeShop shopVisited homeAfterShop) 0 V (q, s) a =
        V (q, s) := fun a ↦ by simp [qValue, productMDP, hV, homeAfterShop]
    simp only [bellman]
    exact le_antisymm (Finset.sup'_le _ _ fun a _ ↦ (hqv a).le)
      (Finset.le_sup'_of_le _ (Finset.mem_univ false) (hqv false).ge)
  rw [← eq_optimalValue_of_bellman_eq (productMDP_stochastic homeShop_stochastic shopVisited
    homeAfterShop) le_rfl zero_lt_one hbell] at h
  simpa [hV, homeAfterShop] using h

end CSLibExtTest.Algorithms.Lean.MDP.RewardsWithMemory
