/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.Diameter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the diameter of a Markov decision process

Three two-state MDPs with one action:

* `switch` moves to the other state: every hitting time of the other state is `1`, so the
  diameter is `1` and the MDP is communicating, while the first return to the start takes `2`
  steps;
* `coin` moves to either state with probability `1/2`: `P(T > t) = (1/2)^t` for every pair of
  states, first returns included, so every expected hitting time is `2`, the diameter is `2`, and
  the stochastic shortest path value of reaching a state is `2`;
* `stay` never moves: the other state is never reached, so its expected hitting time and the
  diameter are infinite and the MDP is not communicating.

Two three-state MDPs:

* `hub` has a hub and two leaves, with one action from the hub to each leaf and both actions of a
  leaf back to the hub. Each ordered pair of states has a policy that reaches the second state
  within two steps, so the diameter is `2` and the MDP is communicating, but no single policy
  serves every pair: whatever its hub action, one leaf never reaches the other. This separates the
  infimum over policies for each pair, inside the supremum, from one policy for all pairs.
* `fork` moves from its start to a target or to an absorbing trap, each with probability `1/2`:
  the hitting time of the target is `1` with probability `1/2` and `∞` with probability `1/2`, so
  its expectation is infinite through the term `∞ · P(T = ∞)`.
-/

set_option autoImplicit false

open Filter Topology
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

-- On two states, the sum over the states other than `s'` has one term.
private theorem sum_ne_bool (s' : Bool) (f : Bool → ℝ≥0∞) : ∑ y with y ≠ s', f y = f (!s') := by
  cases s' <;> simp [Finset.sum_filter]

-- With one action, the stationary deterministic policy is unique.
private theorem policy_eq (π : Bool → Unit) : π = fun _ => () := Subsingleton.elim _ _

private theorem ofReal_half : ENNReal.ofReal (1 / 2) = 1 / 2 := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

-- An expected hitting time whose tail vanishes from step `k` on is the sum of its first `k` terms.
private theorem expectedHittingTime_eq_sum {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (s s' : S) (k : ℕ)
    (h : ∀ t, k ≤ t → MDP.hittingTimeTail M hM π s s' t = 0) :
    MDP.expectedHittingTime M hM π s s' = ∑ t ∈ Finset.range k, MDP.hittingTimeTail M hM π s s' t :=
  tsum_eq_sum fun t ht => h t (not_lt.1 (Finset.mem_range.not.1 ht))

/-! ## A deterministic switch -/

/-- Two states; the only action moves to the other state. -/
private def switch : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob x _ y := if y = x then 0 else 1

private theorem switch_prob (x : Bool) (a : Unit) (y : Bool) :
    switch.prob x a y = if y = x then 0 else 1 := rfl

private theorem switch_stochastic : switch.Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · rw [switch_prob]
    split_ifs <;> norm_num
  · cases x <;> simp [switch_prob]

-- From a state, the other state is reached at the first step.
private theorem switch_tail_succ (s s' : Bool) (hs : s ≠ s') (t : ℕ) :
    MDP.hittingTimeTail switch switch_stochastic (fun _ => ()) s s' (t + 1) = 0 := by
  rw [MDP.hittingTimeTail_succ, sum_ne_bool]
  cases s <;> cases s' <;> simp_all [switch_prob]

private theorem switch_expectedHittingTime (s s' : Bool) (hs : s ≠ s') :
    MDP.expectedHittingTime switch switch_stochastic (fun _ => ()) s s' = 1 := by
  rw [MDP.expectedHittingTime, tsum_eq_single 0 fun t ht => ?_, MDP.hittingTimeTail_zero]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  exact switch_tail_succ s s' hs t

example : MDP.diameter switch switch_stochastic = 1 := by
  refine le_antisymm (iSup_le fun s => iSup_le fun s' => iSup_le fun hs => ?_)
    (MDP.one_le_diameter _ _)
  exact (iInf_le _ (fun _ => ())).trans (switch_expectedHittingTime s s' hs).le

-- The other state is first reached at step `1` with probability `1`.
example (s s' : Bool) (hs : s ≠ s') :
    MDP.hittingTimeMass switch switch_stochastic (fun _ => ()) s s' 1 = 1 := by
  have h := MDP.hittingTimeTail_eq_add_mass switch switch_stochastic (fun _ => ()) s s' 0
  rwa [MDP.hittingTimeTail_zero, switch_tail_succ s s' hs, zero_add, eq_comm] at h

example : MDP.Communicating switch switch_stochastic := by
  rw [MDP.communicating_iff]
  intro s s' hs
  refine ⟨fun _ => (), tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact switch_tail_succ s s' hs t

-- The hitting time of the start state is the first return to it, after two steps, not `0`.
example : MDP.expectedHittingTime switch switch_stochastic (fun _ => ()) false false = 2 := by
  have h1 : MDP.hittingTimeTail switch switch_stochastic (fun _ => ()) false false 1 = 1 := by
    rw [MDP.hittingTimeTail_succ, sum_ne_bool, MDP.hittingTimeTail_zero]
    simp [switch_prob]
  have h2 (t : ℕ) :
      MDP.hittingTimeTail switch switch_stochastic (fun _ => ()) false false (t + 2) = 0 := by
    rw [MDP.hittingTimeTail_succ, sum_ne_bool, Bool.not_false,
      switch_tail_succ true false (by decide), mul_zero]
  rw [MDP.expectedHittingTime, tsum_eq_sum (s := Finset.range 2) fun t ht => ?_]
  · simp [Finset.sum_range_succ, MDP.hittingTimeTail_zero, h1, one_add_one_eq_two]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (Finset.mem_range.not.1 ht))
    exact h2 t

/-! ## A fair coin -/

/-- Two states; the only action moves to either state with probability `1/2`. -/
private noncomputable def coin : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1 / 2

private theorem coin_prob (x : Bool) (a : Unit) (y : Bool) : coin.prob x a y = 1 / 2 := rfl

private theorem coin_stochastic : coin.Stochastic :=
  ⟨fun _ _ _ => by norm_num [coin_prob], fun _ _ => by norm_num [coin_prob]⟩

private theorem coin_tail (s s' : Bool) (t : ℕ) :
    MDP.hittingTimeTail coin coin_stochastic (fun _ => ()) s s' t = (1 / 2) ^ t := by
  induction t generalizing s with
  | zero => rw [MDP.hittingTimeTail_zero, pow_zero]
  | succ t ih =>
    rw [MDP.hittingTimeTail_succ, sum_ne_bool, ih, coin_prob, ofReal_half, pow_succ, mul_comm]

private theorem coin_expectedHittingTime (s s' : Bool) :
    MDP.expectedHittingTime coin coin_stochastic (fun _ => ()) s s' = 2 := by
  simp only [MDP.expectedHittingTime, coin_tail, ENNReal.tsum_geometric]
  norm_num [ENNReal.one_sub_inv_two]

example : MDP.diameter coin coin_stochastic = 2 := by
  refine le_antisymm (iSup_le fun s => iSup_le fun s' => iSup_le fun _ => ?_) ?_
  · exact (iInf_le _ (fun _ => ())).trans (coin_expectedHittingTime s s').le
  · refine le_iSup_of_le false (le_iSup_of_le true (le_iSup_of_le (by decide)
      (le_iInf fun π => ?_)))
    rw [policy_eq π, coin_expectedHittingTime]

-- Reaching `true` is a stochastic shortest path problem in which the policy is proper; its value
-- is the expected hitting time.
example : sspValue (coin.stopAt true) (fun _ => ()) false = 2 := by
  have hproper : (coin.stopAt true).Proper (fun _ => ()) := by
    intro x
    cases x <;> norm_num [MDP.Proper, transitionMatrix, MDP.stopAt, coin_prob, sq,
      Matrix.mul_apply]
  have h := MDP.expectedHittingTime_eq_sspValue coin coin_stochastic (fun _ => ()) false true
    hproper
  rw [coin_expectedHittingTime, eq_comm, ENNReal.ofReal_eq_ofNat] at h
  exact h

/-! ## Absorbing states -/

/-- Two states; the only action stays in the current state. -/
private def stay : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob x _ y := if y = x then 1 else 0

private theorem stay_prob (x : Bool) (a : Unit) (y : Bool) :
    stay.prob x a y = if y = x then 1 else 0 := rfl

private theorem stay_stochastic : stay.Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · rw [stay_prob]
    split_ifs <;> norm_num
  · cases x <;> simp [stay_prob]

private theorem stay_tail (t : ℕ) :
    MDP.hittingTimeTail stay stay_stochastic (fun _ => ()) false true t = 1 := by
  induction t with
  | zero => exact MDP.hittingTimeTail_zero _ _ _ _ _
  | succ t ih =>
    rw [MDP.hittingTimeTail_succ, sum_ne_bool, Bool.not_true, ih, stay_prob]
    simp

private theorem stay_not_tendsto (π : Bool → Unit) :
    ¬ Tendsto (MDP.hittingTimeTail stay stay_stochastic π false true) atTop (𝓝 0) := by
  rw [policy_eq π, show MDP.hittingTimeTail stay stay_stochastic (fun _ => ()) false true =
    fun _ => 1 from funext stay_tail]
  exact fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

example : MDP.diameter stay stay_stochastic = ∞ :=
  (MDP.diameter_eq_top_iff _ _).2 ⟨false, true, by decide, stay_not_tendsto⟩

example : ¬ MDP.Communicating stay stay_stochastic := by
  rw [MDP.communicating_iff]
  intro h
  obtain ⟨π, hπ⟩ := h false true (by decide)
  exact stay_not_tendsto π hπ

-- The expected hitting time of a state that is never reached is infinite.
example : MDP.expectedHittingTime stay stay_stochastic (fun _ => ()) false true = ∞ := by
  simp [MDP.expectedHittingTime, stay_tail]

-- The hitting time is `∞` with probability `1`: no finite time has positive mass.
example : ∑' k, MDP.hittingTimeMass stay stay_stochastic (fun _ => ()) false true k = 0 := by
  have h := MDP.tsum_hittingTimeMass_add_iInf stay stay_stochastic (fun _ => ()) false true
  simp only [stay_tail, ciInf_const] at h
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (h.trans (zero_add 1).symm)

/-! ## A policy for each pair: a hub with two leaves -/

/-- Three states, a hub `0` and two leaves `1` and `2`: at the hub, action `false` moves to leaf `1`
and action `true` to leaf `2`; at a leaf, both actions move back to the hub. -/
private def hub : MDP (Fin 3) Bool ℝ where
  reward _ _ := 0
  prob x a y := if x = 0 then (if y = (if a then 2 else 1) then 1 else 0) else
    if y = 0 then 1 else 0

private theorem hub_prob (x : Fin 3) (a : Bool) (y : Fin 3) :
    hub.prob x a y = if x = 0 then (if y = (if a then 2 else 1) then 1 else 0) else
      if y = 0 then 1 else 0 := rfl

private theorem hub_stochastic : hub.Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · rw [hub_prob]
    split_ifs <;> norm_num
  · fin_cases x <;> cases a <;> simp [hub_prob]

-- With hub action `false`, the hub reaches leaf `1` at the first step.
private theorem hub_tail_01 (π : Fin 3 → Bool) (hπ : π 0 = false) (t : ℕ) :
    MDP.hittingTimeTail hub hub_stochastic π 0 1 (t + 1) = 0 := by
  rw [MDP.hittingTimeTail_succ]
  simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, hπ]

-- With hub action `true`, the hub reaches leaf `2` at the first step.
private theorem hub_tail_02 (π : Fin 3 → Bool) (hπ : π 0 = true) (t : ℕ) :
    MDP.hittingTimeTail hub hub_stochastic π 0 2 (t + 1) = 0 := by
  rw [MDP.hittingTimeTail_succ]
  simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, hπ]

-- A leaf reaches the hub at the first step, under every policy.
private theorem hub_tail_leaf_0 (π : Fin 3 → Bool) (x : Fin 3) (hx : x ≠ 0) (t : ℕ) :
    MDP.hittingTimeTail hub hub_stochastic π x 0 (t + 1) = 0 := by
  rw [MDP.hittingTimeTail_succ]
  simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, hx]

-- One leaf cannot reach the other at the first step, under any policy.
private theorem hub_tail_12_one (π : Fin 3 → Bool) :
    MDP.hittingTimeTail hub hub_stochastic π 1 2 1 = 1 := by
  rw [MDP.hittingTimeTail_succ]
  simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, MDP.hittingTimeTail_zero]

private theorem hub_tail_21_one (π : Fin 3 → Bool) :
    MDP.hittingTimeTail hub hub_stochastic π 2 1 1 = 1 := by
  rw [MDP.hittingTimeTail_succ]
  simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, MDP.hittingTimeTail_zero]

-- With hub action `true`, leaf `1` reaches leaf `2` at the second step, through the hub.
private theorem hub_tail_12 (π : Fin 3 → Bool) (hπ : π 0 = true) (t : ℕ) :
    MDP.hittingTimeTail hub hub_stochastic π 1 2 (t + 2) = 0 := by
  rw [MDP.hittingTimeTail_succ]
  simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, hub_tail_02 π hπ t]

private theorem hub_tail_21 (π : Fin 3 → Bool) (hπ : π 0 = false) (t : ℕ) :
    MDP.hittingTimeTail hub hub_stochastic π 2 1 (t + 2) = 0 := by
  rw [MDP.hittingTimeTail_succ]
  simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, hub_tail_01 π hπ t]

-- The least expected hitting time of each pair of distinct states is at most `2`.
private theorem hub_iInf_le (s s' : Fin 3) (h : s ≠ s') :
    ⨅ π : Fin 3 → Bool, MDP.expectedHittingTime hub hub_stochastic π s s' ≤ 2 := by
  have h1 (π : Fin 3 → Bool) (x y : Fin 3)
      (hx : ∀ t, MDP.hittingTimeTail hub hub_stochastic π x y (t + 1) = 0) :
      ⨅ π : Fin 3 → Bool, MDP.expectedHittingTime hub hub_stochastic π x y ≤ 2 := by
    refine (iInf_le _ π).trans ?_
    rw [expectedHittingTime_eq_sum _ _ _ _ _ 1 fun t ht => ?_]
    · simp [MDP.hittingTimeTail_zero]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
      exact hx t
  have h2 (π : Fin 3 → Bool) (x y : Fin 3)
      (hone : MDP.hittingTimeTail hub hub_stochastic π x y 1 = 1)
      (hx : ∀ t, MDP.hittingTimeTail hub hub_stochastic π x y (t + 2) = 0) :
      ⨅ π : Fin 3 → Bool, MDP.expectedHittingTime hub hub_stochastic π x y ≤ 2 := by
    refine (iInf_le _ π).trans ?_
    rw [expectedHittingTime_eq_sum _ _ _ _ _ 2 fun t ht => ?_]
    · simp [Finset.sum_range_succ, MDP.hittingTimeTail_zero, hone, one_add_one_eq_two]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
      exact hx t
  fin_cases s <;> fin_cases s'
  · exact absurd rfl h
  · exact h1 (fun _ => false) 0 1 (hub_tail_01 _ rfl)
  · exact h1 (fun _ => true) 0 2 (hub_tail_02 _ rfl)
  · exact h1 (fun _ => false) 1 0 (hub_tail_leaf_0 _ 1 (by decide))
  · exact absurd rfl h
  · exact h2 (fun _ => true) 1 2 (hub_tail_12_one _) (hub_tail_12 _ rfl)
  · exact h1 (fun _ => false) 2 0 (hub_tail_leaf_0 _ 2 (by decide))
  · exact h2 (fun _ => false) 2 1 (hub_tail_21_one _) (hub_tail_21 _ rfl)
  · exact absurd rfl h

private theorem hub_diameter : MDP.diameter hub hub_stochastic = 2 := by
  refine le_antisymm (iSup_le fun s => iSup_le fun s' => iSup_le fun h => hub_iInf_le s s' h) ?_
  -- every policy needs at least two steps from leaf `1` to leaf `2`
  refine le_iSup_of_le 1 (le_iSup_of_le 2 (le_iSup_of_le (by decide) (le_iInf fun π => ?_)))
  calc (2 : ℝ≥0∞) = ∑ t ∈ Finset.range 2, MDP.hittingTimeTail hub hub_stochastic π 1 2 t := by
        simp [Finset.sum_range_succ, MDP.hittingTimeTail_zero, hub_tail_12_one, one_add_one_eq_two]
    _ ≤ MDP.expectedHittingTime hub hub_stochastic π 1 2 := sum_le_tsum _

example : MDP.diameter hub hub_stochastic = 2 := hub_diameter

example : MDP.Communicating hub hub_stochastic := by
  rw [MDP.Communicating, hub_diameter]
  simp

-- No single policy serves every pair: whatever its hub action, one leaf never reaches the other, so
-- taking one policy for all pairs would give `∞`, not the diameter `2`.
example (π : Fin 3 → Bool) :
    MDP.expectedHittingTime hub hub_stochastic π 1 2 = ∞ ∨
      MDP.expectedHittingTime hub hub_stochastic π 2 1 = ∞ := by
  cases hπ : π 0
  · left
    have hinv : ∀ t, MDP.hittingTimeTail hub hub_stochastic π 0 2 t = 1 ∧
        MDP.hittingTimeTail hub hub_stochastic π 1 2 t = 1 := by
      intro t
      induction t with
      | zero => exact ⟨MDP.hittingTimeTail_zero _ _ _ _ _, MDP.hittingTimeTail_zero _ _ _ _ _⟩
      | succ t ih =>
        constructor <;> rw [MDP.hittingTimeTail_succ] <;>
          simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, hπ, ih.1, ih.2]
    simp [MDP.expectedHittingTime, fun t => (hinv t).2]
  · right
    have hinv : ∀ t, MDP.hittingTimeTail hub hub_stochastic π 0 1 t = 1 ∧
        MDP.hittingTimeTail hub hub_stochastic π 2 1 t = 1 := by
      intro t
      induction t with
      | zero => exact ⟨MDP.hittingTimeTail_zero _ _ _ _ _, MDP.hittingTimeTail_zero _ _ _ _ _⟩
      | succ t ih =>
        constructor <;> rw [MDP.hittingTimeTail_succ] <;>
          simp [Finset.sum_filter, Fin.sum_univ_three, hub_prob, hπ, ih.1, ih.2]
    simp [MDP.expectedHittingTime, fun t => (hinv t).2]

/-! ## A hitting time with finite and infinite mass -/

/-- Three states: from the start `0` the only action moves to the target `1` or to the trap `2`,
each with probability `1/2`; the target and the trap are absorbing. -/
private noncomputable def fork : MDP (Fin 3) Unit ℝ where
  reward _ _ := 0
  prob x _ y := if x = 0 then (if y = 0 then 0 else 1 / 2) else if y = x then 1 else 0

private theorem fork_prob (x : Fin 3) (a : Unit) (y : Fin 3) :
    fork.prob x a y = if x = 0 then (if y = 0 then 0 else 1 / 2) else if y = x then 1 else 0 :=
  rfl

private theorem fork_stochastic : fork.Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · rw [fork_prob]
    split_ifs <;> norm_num
  · fin_cases x <;> norm_num [fork_prob, Fin.sum_univ_three]

-- The trap never reaches the target.
private theorem fork_tail_trap (t : ℕ) :
    MDP.hittingTimeTail fork fork_stochastic (fun _ => ()) 2 1 t = 1 := by
  induction t with
  | zero => exact MDP.hittingTimeTail_zero _ _ _ _ _
  | succ t ih =>
    rw [MDP.hittingTimeTail_succ]
    simp [Finset.sum_filter, Fin.sum_univ_three, fork_prob, ih]

-- From the start, the target is missed during the first `t + 1` steps exactly when the first step
-- goes to the trap.
private theorem fork_tail_succ (t : ℕ) :
    MDP.hittingTimeTail fork fork_stochastic (fun _ => ()) 0 1 (t + 1) = 1 / 2 := by
  rw [MDP.hittingTimeTail_succ]
  simp [Finset.sum_filter, Fin.sum_univ_three, fork_prob, fork_tail_trap]

-- The residual mass `P(T = ∞)`, the limit of `P(T > t)`, is `1/2`.
private theorem fork_iInf :
    ⨅ t, MDP.hittingTimeTail fork fork_stochastic (fun _ => ()) 0 1 t = 1 / 2 := by
  refine le_antisymm (iInf_le_of_le 1 (fork_tail_succ 0).le) (le_iInf fun t => ?_)
  cases t with
  | zero =>
    rw [MDP.hittingTimeTail_zero]
    norm_num
  | succ t => exact (fork_tail_succ t).ge

-- The target is reached at step `1` with probability `1/2`.
example : MDP.hittingTimeMass fork fork_stochastic (fun _ => ()) 0 1 1 = 1 / 2 := by
  have h := MDP.hittingTimeTail_eq_add_mass fork fork_stochastic (fun _ => ()) 0 1 0
  rw [MDP.hittingTimeTail_zero, fork_tail_succ 0] at h
  exact (ENNReal.add_right_inj (by norm_num)).1 (h.symm.trans (ENNReal.add_halves 1).symm)

example : ⨅ t, MDP.hittingTimeTail fork fork_stochastic (fun _ => ()) 0 1 t = 1 / 2 := fork_iInf

-- The masses of the finite times sum to `1/2`, the rest of the law being at `∞`.
example : ∑' k, MDP.hittingTimeMass fork fork_stochastic (fun _ => ()) 0 1 k = 1 / 2 := by
  have h := MDP.tsum_hittingTimeMass_add_iInf fork fork_stochastic (fun _ => ()) 0 1
  rw [fork_iInf] at h
  exact (ENNReal.add_left_inj (by norm_num)).1 (h.trans (ENNReal.add_halves 1).symm)

-- The expected hitting time is infinite, through the term `∞ · P(T = ∞)`.
example : MDP.expectedHittingTime fork fork_stochastic (fun _ => ()) 0 1 = ∞ := by
  rw [MDP.expectedHittingTime_eq_tsum_mul_add, fork_iInf, ENNReal.top_mul (by norm_num),
    add_top]

end Cslib.Algorithms.Lean.MarkovDecision
