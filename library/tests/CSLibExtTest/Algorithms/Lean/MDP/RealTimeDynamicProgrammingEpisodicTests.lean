/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RealTimeDynamicProgrammingEpisodic

/-!
# Tests for real-time dynamic programming over episodes

Two states `0` and `1`, two actions and episodes of `H = 2` steps that start in `0`. In `0` the
action `true` stays in `0` with reward `1` and the action `false` moves to `1` with reward `0`;
`1` is absorbing with reward `0`. The optimal values are `V*₁ = (1, 0)` and `V*₂ = (2, 0)`.

The initial table is `W₁ = (1, 2)` and `W₂ = (2, 0)`, whose total overestimate is `2`. In the
first episode both actions are greedy in `0` with two remaining steps, and the method moves to
`1`: it loses `2` and backs up `W₁(1)` to `0`. From then on the table is optimal and the method
loses nothing. The total loss over any positive number of episodes is `2`: the bound is attained.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RealTimeDynamicProgrammingEpisodic

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon
open Cslib.Algorithms.Lean.MarkovDecision.RealTimeDP MeasureTheory

/-- In `0`, `true` stays with reward `1` and `false` moves to `1` with reward `0`; `1` is
absorbing with reward `0`. -/
noncomputable def trap : MDP (Fin 2) Bool ℝ where
  reward s a := if s = 0 ∧ a then 1 else 0
  prob s a y := if s = 0 ∧ a then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0)

theorem trap_stochastic : trap.Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · simp only [trap]
    split_ifs <;> norm_num
  · fin_cases s <;> cases a <;> simp [trap]

theorem qValue_trap (V : Fin 2 → ℝ) (s : Fin 2) (a : Bool) :
    qValue trap 1 V s a = if s = 0 ∧ a then 1 + V 0 else V 1 := by
  fin_cases s <;> cases a <;> simp [qValue, trap]

theorem bellman_trap (V : Fin 2 → ℝ) (s : Fin 2) :
    bellman trap 1 V s = max (qValue trap 1 V s true) (qValue trap 1 V s false) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ => by cases a <;> simp
  · exact max_le (Finset.le_sup' (qValue trap 1 V s) (Finset.mem_univ true))
      (Finset.le_sup' (qValue trap 1 V s) (Finset.mem_univ false))

/-- The optimal table: `V*₁ = (1, 0)` and `V*₂ = (2, 0)`. -/
noncomputable def optTable (j : ℕ) (s : Fin 2) : ℝ :=
  if j = 1 then (if s = 0 then 1 else 0) else if j = 2 then (if s = 0 then 2 else 0) else 0

/-- The initial table: `W₁ = (1, 2)` and `W₂ = (2, 0)`. -/
noncomputable def initTable (j : ℕ) (s : Fin 2) : ℝ :=
  if j = 1 then (if s = 0 then 1 else 2) else if j = 2 then (if s = 0 then 2 else 0) else 0

theorem finiteHorizonValue_trap {j : ℕ} (hj : j ≤ 2) :
    finiteHorizonValue trap 1 j = optTable j := by
  have h1 : finiteHorizonValue trap 1 1 = optTable 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, finiteHorizonValue_succ, finiteHorizonValue_zero]
    funext s
    fin_cases s <;> norm_num [bellman_trap, qValue_trap, optTable]
  interval_cases j
  · funext s
    simp [finiteHorizonValue_zero, optTable]
  · exact h1
  · change finiteHorizonValue trap 1 (1 + 1) = optTable 2
    rw [finiteHorizonValue_succ, h1]
    funext s
    fin_cases s <;> norm_num [bellman_trap, qValue_trap, optTable]

/-- The states: `1` at time `1`, `0` otherwise. -/
def states (n : ℕ) (_ : Unit) : Fin 2 := if n = 1 then 1 else 0

/-- The policies: `false` with two remaining steps in the first episode, `true` otherwise. -/
def policies (k : ℕ) (_ : Unit) (j : ℕ) (_ : Fin 2) : Bool := !(k = 0 ∧ j = 2)

/-- The tables: the initial one, then the optimal one. -/
noncomputable def tables (k : ℕ) (_ : Unit) : ℕ → Fin 2 → ℝ :=
  if k = 0 then initTable else optTable

theorem states_zero (ω : Unit) : states 0 ω = 0 := rfl

theorem states_one (ω : Unit) : states 1 ω = 1 := rfl

theorem states_even (k : ℕ) (ω : Unit) : states (k * 2) ω = 0 := by
  simp only [states]
  exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem states_odd (k : ℕ) (ω : Unit) : states (k * 2 + 1) ω = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    rfl
  · simp only [states, hk]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- The filtration of the one-point probability space. -/
def ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

theorem policyValue_trap (k : ℕ) :
    finiteHorizonPolicyValue trap 1 (policies k ()) 2 0 = if k = 0 then 0 else 2 := by
  change qValue trap 1 (fun s => qValue trap 1 (fun _ => 0) s (policies k () 1 s)) 0
    (policies k () 2 0) = _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num [qValue_trap, policies]
  · simp [qValue_trap, policies, hk.ne']
    norm_num

-- The theorem applies: the total loss is at most `2`.
example (K : ℕ) : ∑ k ∈ Finset.range K, ∫ ω, (finiteHorizonValue trap 1 2 (states (k * 2) ω) -
      finiteHorizonPolicyValue trap 1 (policies k ω) 2 (states (k * 2) ω)) ∂Measure.dirac () ≤
      ∑ j ∈ Finset.range 2, ∑ s, (initTable (j + 1) s - finiteHorizonValue trap 1 (j + 1) s) := by
  refine sum_integral_loss_le_realTimeDynamicProgramming (ℱ := ℱ₀) trap_stochastic
    (W := tables) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun k i y hi => ?_)
    (fun _ => rfl) (fun s => by simp) (fun j hj => ?_) (fun k ω j s hj1 hj => ?_)
    (fun k ω i hi => ?_) (fun k ω j s h => ?_) K
  · obtain rfl : i = 0 := by omega
    rw [condExp_of_stronglyMeasurable (ℱ₀.le _) (by exact StronglyMeasurable.of_discrete)
      Integrable.of_finite]
    refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Nat.add_zero, states_even, states_odd]
    by_cases hk : k = 0
    · fin_cases y <;> simp [policies, trap, hk]
    · fin_cases y <;> simp [policies, trap, hk]
  · rw [finiteHorizonValue_trap hj]
    intro s
    interval_cases j <;> fin_cases s <;> norm_num [optTable, initTable]
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    all_goals by_cases hk : k = 0
    all_goals fin_cases s
    all_goals simp [bellman_trap, qValue_trap, tables, policies, initTable, optTable, hk]
    norm_num
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals by_cases hk : k = 0
    all_goals simp [bellman_trap, qValue_trap, tables, states_even, states_odd, states_zero,
      states_one, initTable, optTable, hk]
    all_goals norm_num
  · by_cases hk : k = 0
    · subst hk
      by_cases hjs : j = 1 ∧ s = 1
      · obtain ⟨rfl, rfl⟩ := hjs
        exact absurd rfl (h 1 (by norm_num) rfl)
      · simp only [tables]
        fin_cases s <;> simp_all [optTable, initTable]
    · simp [tables, hk]

-- The total loss over `K ≥ 1` episodes is `2`, the total initial overestimate.
example (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ∫ ω, (finiteHorizonValue trap 1 2 (states (k * 2) ω) -
      finiteHorizonPolicyValue trap 1 (policies k ω) 2 (states (k * 2) ω)) ∂Measure.dirac () =
      ∑ j ∈ Finset.range 2, ∑ s, (initTable (j + 1) s - finiteHorizonValue trap 1 (j + 1) s) ∧
    ∑ j ∈ Finset.range 2, ∑ s, (initTable (j + 1) s - finiteHorizonValue trap 1 (j + 1) s) =
      2 := by
  have hbound : ∑ j ∈ Finset.range 2, ∑ s,
      (initTable (j + 1) s - finiteHorizonValue trap 1 (j + 1) s) = 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two]
    rw [finiteHorizonValue_trap (by norm_num), finiteHorizonValue_trap (by norm_num)]
    norm_num [initTable, optTable]
  refine ⟨?_, hbound⟩
  rw [hbound]
  have hstate : ∀ k, states (k * 2) () = 0 := fun k => states_even k ()
  have hloss : ∀ k, ∫ ω, (finiteHorizonValue trap 1 2 (states (k * 2) ω) -
      finiteHorizonPolicyValue trap 1 (policies k ω) 2 (states (k * 2) ω)) ∂Measure.dirac () =
      if k = 0 then 2 else 0 := fun k => by
    rw [integral_dirac, hstate, policyValue_trap, finiteHorizonValue_trap (by norm_num)]
    split_ifs <;> norm_num [optTable]
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [Finset.sum_congr rfl fun k _ => hloss k, Finset.sum_range_succ']
  simp

end CSLibExtTest.Algorithms.Lean.MDP.RealTimeDynamicProgrammingEpisodic
