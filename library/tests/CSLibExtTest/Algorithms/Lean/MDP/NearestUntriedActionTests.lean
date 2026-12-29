/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.NearestUntriedAction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for going to the nearest state with an untried action

* One state and three actions: every run of three phases takes exactly three steps and tries the
  three pairs.
* Two states and two actions: every run of four phases tries every pair in at most seven steps, and
  such a run exists when the two actions both switch the state.
* The chain with three states, from the first state: an explicit run of six phases that tries the
  action `1` before the action `0` in each state takes exactly nine steps; every run of six phases
  takes at most sixteen; every way of trying the action `1` at every state takes at least six.
* A world that is not strongly connected: an untried pair exists but no state with an untried action
  can be reached by known transitions from state `1`, so no phase can start there.

The runs of the first three tests exist: from every state on two states, and explicitly on the
chain. The chain and the switch are proved to satisfy every hypothesis.
-/

open Finset Cslib.Automata.Register.EffectiveSynthesis
open Cslib.Algorithms.Lean.MarkovDecision.NearestUntriedAction

namespace CSLibExtTest.Algorithms.Lean.MDP.NearestUntriedAction

/-! ### One state and two states -/

/-- **One state.** With one state and three actions, every run of three phases takes exactly three
steps and tries every pair. -/
theorem one_state (f : Fin 1 → Fin 3 → Fin 1) {pos : ℕ → Fin 1}
    {known : ℕ → Finset (Fin 1 × Fin 3)} {target : ℕ → Fin 1 × Fin 3} {len : ℕ → ℕ}
    (h : IsNearestUntriedRun f 0 3 pos known target len) :
    ∑ k ∈ range 3, (len k + 1) = 3 ∧ known 3 = univ := by
  obtain ⟨-, hlen, -, -, hN⟩ := nearest_untried_run f h
  refine ⟨?_, (hN rfl).1⟩
  have h0 : ∀ k < 3, len k = 0 := fun k hk => by
    have := hlen k hk
    simp at this
    omega
  simp [sum_range_succ, h0]

/-- **Two states.** With two states and two actions, every run of four phases takes at most seven
steps and tries every pair. -/
theorem two_states (f : Fin 2 → Fin 2 → Fin 2) {s₀ : Fin 2} {pos : ℕ → Fin 2}
    {known : ℕ → Finset (Fin 2 × Fin 2)} {target : ℕ → Fin 2 × Fin 2} {len : ℕ → ℕ}
    (h : IsNearestUntriedRun f s₀ 4 pos known target len) :
    ∑ k ∈ range 4, (len k + 1) ≤ 7 ∧ known 4 = univ := by
  obtain ⟨-, -, -, hsum, hN⟩ := nearest_untried_run f h
  exact ⟨by simpa using hsum, (hN rfl).1⟩

/-- **A run exists on two states.** When both actions switch the state, a run of four phases
exists from each state. -/
theorem two_states_run (s₀ : Fin 2) :
    ∃ pos known target len,
      IsNearestUntriedRun (fun s (_ : Fin 2) => s + 1) s₀ 4 pos known target len := by
  have hconn : ∀ s t : Fin 2, Relation.ReflTransGen (fun u v => ∃ _ : Fin 2, u + 1 = v) s t := by
    intro s t
    by_cases h : s = t
    · rw [h]
    · refine Relation.ReflTransGen.single ⟨0, ?_⟩
      revert s t
      decide
  simpa using exists_nearest_untried_run (fun s (_ : Fin 2) => s + 1) hconn s₀

/-! ### The chain with three states -/

/-- The positions of a run on the chain with three states. -/
def chainPos (k : ℕ) : Fin 3 := [0, 0, 1, 0, 2, 0, 2].getD k 0

/-- The tried pairs of the run. -/
def chainKnown (k : ℕ) : Finset (Fin 3 × Fin 2) :=
  [∅, {(0, 1)}, {(0, 1), (0, 0)}, {(0, 1), (0, 0), (1, 1)}, {(0, 1), (0, 0), (1, 1), (1, 0)},
    {(0, 1), (0, 0), (1, 1), (1, 0), (2, 1)}, univ].getD k ∅

/-- The pairs tried in the phases of the run. -/
def chainTarget (k : ℕ) : Fin 3 × Fin 2 :=
  [(0, 1), (0, 0), (1, 1), (1, 0), (2, 1), (2, 0)].getD k (0, 0)

/-- The lengths of the walks of the run. -/
def chainLen (k : ℕ) : ℕ := [0, 0, 0, 1, 0, 2].getD k 0

/-- **The chain with three states, from the first state.** The run that tries the action `1` before
the action `0` in each state takes exactly nine steps; every run of six phases takes at most sixteen
steps; every way of trying the action `1` at the three states takes at least six steps. -/
theorem chain_three :
    IsNearestUntriedRun (chain 3) 0 6 chainPos chainKnown chainTarget chainLen ∧
      ∑ k ∈ range 6, (chainLen k + 1) = 9 ∧
      (∀ pos known target len, IsNearestUntriedRun (chain 3) 0 6 pos known target len →
        ∑ k ∈ range 6, (len k + 1) ≤ 16) ∧
      ∀ (x : ℕ → Fin 3) (b : ℕ → Fin 2), x 0 = 0 → (∀ t, x (t + 1) = chain 3 (x t) (b t)) →
        ∀ T, (∀ i, ∃ t < T, x t = i ∧ b t = 1) → 6 ≤ T := by
  refine ⟨?_, by decide, fun pos known target len hrun => ?_, fun x b hx0 hx T hT => ?_⟩
  · refine ⟨rfl, rfl, fun k hk => ?_⟩
    unfold IsNearestPhase
    interval_cases k <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide
  · have := (nearest_untried_run (chain 3) hrun).2.2.2.1
    simpa using this
  · simpa using (chain_lower_bound 3 x b hx0 hx).2 T hT

/-! ### A world that is not strongly connected -/

/-- **A world that is not strongly connected.** When every action leads to the state `1` and both
actions of the state `1` are tried, an action of the state `0` is untried but no phase can start
from the state `1`. -/
theorem not_connected :
    ((0, 0) : Fin 2 × Fin 2) ∉ ({(1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) ∧
      ∀ t a d, ¬ IsNearestPhase (fun (_ : Fin 2) (_ : Fin 2) => (1 : Fin 2))
        {(1, 0), (1, 1)} 1 t a d := by
  refine ⟨by decide, fun t a d h => ?_⟩
  obtain ⟨hnew, hreach, -⟩ := h
  -- the known transitions never leave the state `1`
  have hstay : ∀ d, explore (knownNext (fun (_ : Fin 2) (_ : Fin 2) => (1 : Fin 2))
      {(1, 0), (1, 1)}) {1} d = {1} := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [explore_succ, ih]
      decide
  rw [hstay, mem_singleton] at hreach
  subst hreach
  revert hnew
  revert a
  decide

end CSLibExtTest.Algorithms.Lean.MDP.NearestUntriedAction
