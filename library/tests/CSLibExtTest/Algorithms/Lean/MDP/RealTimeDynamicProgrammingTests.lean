/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RealTimeDynamicProgramming

/-!
# Tests for real-time dynamic programming

Two states `0` and `1` and two actions, with `γ = 1/2`. In state `0` the action `true` stays in
`0` with reward `1` and the action `false` moves to `1` with reward `0`; state `1` is absorbing,
with reward `r₁` for both actions.

* With `r₁ = 0` the optimal value is `(2, 0)`. From the optimistic table `(2, 1)` the method
  stays in `0` for ever: the theorem applies (on a one-point probability space), the value of
  `0` is right, and the state `1`, never visited, keeps the wrong value `1`.
* With `r₁ = 3` the optimal value is `(3, 6)` and the optimal action in `0` is to move. From the
  table `(0, 0)`, which is not optimistic, the method stays in `0` for ever, with the values
  `2 - 2 (1/2)^t`, and the action it chooses is never optimal: optimism cannot be dropped.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RealTimeDynamicProgramming

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.RealTimeDP
open Filter Topology MeasureTheory

/-- Two states and two actions: in `0`, `true` stays with reward `1` and `false` moves to `1`
with reward `0`; `1` is absorbing with reward `r₁`. -/
noncomputable def chain (r₁ : ℝ) : MDP (Fin 2) Bool ℝ where
  reward s a := if s = 0 then (if a then 1 else 0) else r₁
  prob s a y := if s = 0 then (if a then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0))
    else (if y = 1 then 1 else 0)

theorem chain_stochastic (r₁ : ℝ) : (chain r₁).Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · simp only [chain]
    split_ifs <;> norm_num
  · fin_cases s <;> cases a <;> simp [chain]

theorem qValue_chain (r₁ : ℝ) (V : Fin 2 → ℝ) (s : Fin 2) (a : Bool) :
    qValue (chain r₁) (1 / 2) V s a =
      if s = 0 then (if a then 1 + 1 / 2 * V 0 else 1 / 2 * V 1) else r₁ + 1 / 2 * V 1 := by
  fin_cases s <;> cases a <;> simp [qValue, chain]

theorem bellman_chain (r₁ : ℝ) (V : Fin 2 → ℝ) (s : Fin 2) :
    bellman (chain r₁) (1 / 2) V s =
      max (qValue (chain r₁) (1 / 2) V s true) (qValue (chain r₁) (1 / 2) V s false) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ => by cases a <;> simp
  · exact max_le (Finset.le_sup' (qValue (chain r₁) (1 / 2) V s) (Finset.mem_univ true))
      (Finset.le_sup' (qValue (chain r₁) (1 / 2) V s) (Finset.mem_univ false))

section Unvisited

theorem optimalValue_chain_zero :
    optimalValue (chain 0) (1 / 2) (chain_stochastic 0) (by norm_num) (by norm_num) = ![2, 0] :=
  (eq_optimalValue_of_bellman_eq (chain_stochastic 0) (by norm_num) (by norm_num) (funext fun s =>
    by fin_cases s <;> norm_num [bellman_chain, qValue_chain])).symm

/-- The filtration of the one-point probability space. -/
def ℱ₀ : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

-- The theorem applies; the state `0` gets its optimal value `2`.
example : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop
    (𝓝 (optimalValue (chain 0) (1 / 2) (chain_stochastic 0) (by norm_num) (by norm_num) 0)) := by
  have h := ae_tendsto_realTimeDynamicProgramming (γ := 1 / 2) (chain_stochastic 0) (by norm_num)
    (by norm_num) (μ := Measure.dirac ()) (ℱ := ℱ₀) (X := fun _ _ => (0 : Fin 2))
    (U := fun _ _ => true) (V := fun _ _ => ![2, 1]) (fun _ _ => trivial)
    (fun t y => by
      rw [condExp_of_stronglyMeasurable (ℱ₀.le t) (by exact StronglyMeasurable.of_discrete)
        (Integrable.of_finite)]
      refine Eventually.of_forall fun ω => ?_
      fin_cases y <;> simp [chain])
    (Eventually.of_forall fun _ => by
      rw [optimalValue_chain_zero]
      intro s
      fin_cases s <;> norm_num)
    (Eventually.of_forall fun _ t => by norm_num [bellman_chain, qValue_chain])
    (Eventually.of_forall fun _ t => ⟨by norm_num [bellman_chain, qValue_chain],
      fun s _ => rfl⟩)
  have h' := (ae_dirac_iff (by exact MeasurableSet.of_discrete)).1 h
  exact h'.1 0 (Frequently.of_forall fun _ => rfl)

-- The state `1` is never visited and keeps the wrong value `1`.
example : (![2, 1] : Fin 2 → ℝ) 1 ≠
    optimalValue (chain 0) (1 / 2) (chain_stochastic 0) (by norm_num) (by norm_num) 1 := by
  rw [optimalValue_chain_zero]
  norm_num

end Unvisited

section NotOptimistic

theorem optimalValue_chain_three :
    optimalValue (chain 3) (1 / 2) (chain_stochastic 3) (by norm_num) (by norm_num) = ![3, 6] :=
  (eq_optimalValue_of_bellman_eq (chain_stochastic 3) (by norm_num) (by norm_num) (funext fun s =>
    by fin_cases s <;> norm_num [bellman_chain, qValue_chain])).symm

/-- The tables `(2 - 2 (1/2)^t, 0)` of the run from `(0, 0)`. -/
noncomputable def tables (t : ℕ) : Fin 2 → ℝ := ![2 - 2 * (1 / 2) ^ t, 0]

theorem tables_greedy (t : ℕ) :
    qValue (chain 3) (1 / 2) (tables t) 0 true = bellman (chain 3) (1 / 2) (tables t) 0 := by
  rw [bellman_chain, qValue_chain, qValue_chain]
  have h : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  have h1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp only [tables, ite_true, ite_false, Bool.false_eq_true]
  norm_num
  nlinarith

theorem tables_update (t : ℕ) : tables (t + 1) 0 = bellman (chain 3) (1 / 2) (tables t) 0 ∧
    ∀ s, s ≠ 0 → tables (t + 1) s = tables t s := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [← tables_greedy, qValue_chain]
    simp only [tables, ite_true]
    norm_num
    ring
  · fin_cases s
    · exact absurd rfl hs
    · simp [tables]

-- The table `(0, 0)` is not optimistic.
example : ¬ optimalValue (chain 3) (1 / 2) (chain_stochastic 3) (by norm_num) (by norm_num) ≤
    tables 0 := by
  rw [optimalValue_chain_three]
  intro h
  have := h 0
  norm_num [tables] at this

-- The action chosen at every step, `true`, is not optimal in `0`.
example : qValue (chain 3) (1 / 2)
    (optimalValue (chain 3) (1 / 2) (chain_stochastic 3) (by norm_num) (by norm_num)) 0 true ≠
      optimalValue (chain 3) (1 / 2) (chain_stochastic 3) (by norm_num) (by norm_num) 0 := by
  rw [optimalValue_chain_three, qValue_chain]
  norm_num

end NotOptimistic

end CSLibExtTest.Algorithms.Lean.MDP.RealTimeDynamicProgramming
