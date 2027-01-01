/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ApproximateLP

/-!
# Tests for the error bound of the approximate linear program

* With the class of all tables, the bound with `ε = 0` recovers the exact linear program: a
  feasible minimiser of the weighted cost has weighted distance `0` to the optimal value.
* Two absorbing states, `true` with reward `1` and `false` with reward `0`, one action and
  discount `1/2`: the optimal value is `2` at `true` and `0` at `false`. Over the constant tables,
  the feasible constants are those at least `2`, so the constant `2` is a minimiser for every
  nonnegative weights. It lies above the optimal value, and the constant `1`, within `1` of the
  optimal value, gives the bound `4 (c true + c false)`, while the actual weighted error is
  `2 c false`.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.DiscountedLP.ApproximateLPTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.DiscountedLP

/-! ### The class of all tables -/

-- A feasible minimiser over all feasible tables has weighted distance `0` to the optimal value.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    {Vt : S → ℝ} (hVt : PrimalFeasible M γ Vt)
    (hmin : ∀ V, PrimalFeasible M γ V → ∑ s, c s * Vt s ≤ ∑ s, c s * V s) :
    ∑ s, c s * |Vt s - optimalValue M γ hM hγ0 hγ1 s| ≤ 0 := by
  have h := (approximateLP_error_bound hM hγ0 hγ1 (F := Set.univ) (fun _ _ _ => trivial) hc hVt
    fun V _ hV => hmin V hV).2 (optimalValue M γ hM hγ0 hγ1) trivial 0 fun s => by simp
  simpa using h

/-! ### Two absorbing states and the constant tables -/

/-- Two absorbing states, reward `1` in `true` and `0` in `false`, one action. -/
noncomputable def twoAbsorbing : MDP Bool Unit ℝ where
  reward s _ := if s then 1 else 0
  prob s _ s' := if s' = s then 1 else 0

theorem twoAbsorbing_stochastic : twoAbsorbing.Stochastic :=
  ⟨fun s _ s' => by simp only [twoAbsorbing]; split_ifs <;> norm_num,
    fun s _ => by cases s <;> simp [twoAbsorbing]⟩

private theorem half_nonneg' : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem half_lt_one' : (1 / 2 : ℝ) < 1 := by norm_num

/-- The optimal value: `2` at `true` and `0` at `false`. -/
private theorem optimalValue_twoAbsorbing :
    optimalValue twoAbsorbing (1 / 2) twoAbsorbing_stochastic half_nonneg' half_lt_one' =
      fun s => if s then 2 else 0 := by
  refine (eq_optimalValue_of_bellman_eq twoAbsorbing_stochastic half_nonneg' half_lt_one'
    ?_).symm
  funext s
  cases s <;> simp [bellman, qValue, twoAbsorbing]
  norm_num

/-- The constant tables. -/
def constants : Set (Bool → ℝ) := Set.range fun k : ℝ => fun _ => k

private theorem constants_closed : ∀ V ∈ constants, ∀ k : ℝ, (V + fun _ => k) ∈ constants := by
  rintro _ ⟨j, rfl⟩ k
  exact ⟨j + k, rfl⟩

-- A constant table is feasible exactly when it is at least `2`.
private theorem feasible_const_iff (k : ℝ) :
    PrimalFeasible twoAbsorbing (1 / 2) (fun _ => k) ↔ 2 ≤ k := by
  constructor
  · intro h
    have := h true ()
    simp [qValue, twoAbsorbing] at this
    linarith
  · intro hk s a
    cases s <;> simp [qValue, twoAbsorbing] <;> linarith

-- The constant `2` lies above the optimal value, and its weighted error is at most
-- `4 (c true + c false)`; the actual error is `2 c false`.
example {c : Bool → ℝ} (hc : ∀ s, 0 ≤ c s) :
    optimalValue twoAbsorbing (1 / 2) twoAbsorbing_stochastic half_nonneg' half_lt_one' ≤
        (fun _ => 2) ∧
      ∑ s, c s * |(2 : ℝ) - optimalValue twoAbsorbing (1 / 2) twoAbsorbing_stochastic
        half_nonneg' half_lt_one' s| ≤ 4 * (c true + c false) := by
  have hmin : ∀ V ∈ constants, PrimalFeasible twoAbsorbing (1 / 2) V →
      ∑ s, c s * (fun _ => (2 : ℝ)) s ≤ ∑ s, c s * V s := by
    rintro _ ⟨k, rfl⟩ hV
    have hk := (feasible_const_iff k).1 hV
    simp only [Fintype.sum_bool]
    nlinarith [hc true, hc false]
  obtain ⟨hlow, hbound⟩ := approximateLP_error_bound twoAbsorbing_stochastic half_nonneg'
    half_lt_one' constants_closed hc ((feasible_const_iff 2).2 le_rfl) hmin
  refine ⟨hlow, ?_⟩
  have h := hbound (fun _ => 1) ⟨1, rfl⟩ 1 fun s => by
    rw [optimalValue_twoAbsorbing]
    cases s <;> norm_num
  simp only [Fintype.sum_bool] at h ⊢
  norm_num at h
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.DiscountedLP.ApproximateLPTest
