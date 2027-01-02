/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.TranspositionTable

/-!
# Tests for depth-limited search with a table of budgets

* Five states, successors $0 \to 1, 2$, $1 \to 2$, $2 \to 3$, $3 \to 4$, goal $4$, limit $3$: the
  pass with the table finds a plan, which has at most three actions, while a pass that skips every
  state seen before returns no plan.
* Eight states, a chain $0 \to 1 \to \dots \to 5$ with an action from each of $0, \dots, 5$ to $6$,
  and $6 \to 7$, no goal, limit $5$: state $6$ is expanded $4 = 5 - 1$ times, $12$ expansions in
  total, and no plan is found, so every plan to a goal has more than five actions.
* Limit $0$: a start that is a goal gives the plan with no action, and no state is expanded.
-/

set_option autoImplicit false

namespace CSLibExtTest.Planning.TranspositionTable

open Cslib.Planning.DeterministicSearch
open Cslib.Planning.DeterministicSearch.TranspositionTable

-- A problem on the states `0, …, n` from lists of successors and a goal test.
private def graph (n : ℕ) (succ : Fin (n + 1) → List (Fin (n + 1)))
    (goal : Fin (n + 1) → Bool) : Problem (Fin (n + 1)) where
  initial := 0
  Action s := Fin (succ s).length
  step s a := (succ s).get a
  goal s := goal s = true
  goalDecidable _ := inferInstance
  stepCost _ _ := 1

@[instance_reducible]
private def graphActions (n : ℕ) (succ : Fin (n + 1) → List (Fin (n + 1)))
    (goal : Fin (n + 1) → Bool) (s : Fin (n + 1)) : FinEnum ((graph n succ goal).Action s) :=
  inferInstanceAs (FinEnum (Fin (succ s).length))

-- The pass that skips every state seen before.
private def visitedPass {State : Type*} [DecidableEq State] (P : Problem State)
    (actions : ∀ s, FinEnum (P.Action s)) :
    ℕ → (s : State) → (State → Bool) → Option (P.Solution s) × (State → Bool)
  | 0, s, V =>
    haveI := P.goalDecidable s
    if h : P.goal s then (some ⟨.nil s, h⟩, V) else (none, V)
  | n + 1, s, V =>
    haveI := P.goalDecidable s
    if h : P.goal s then (some ⟨.nil s, h⟩, V)
    else if V s then (none, V)
    else go s (fun a V' => visitedPass P actions n (P.step s a) V')
      (@FinEnum.toList _ (actions s)) (Function.update V s true)
where
  go (s : State) (f : (a : P.Action s) → (State → Bool) →
      Option (P.Solution (P.step s a)) × (State → Bool)) :
      List (P.Action s) → (State → Bool) → Option (P.Solution s) × (State → Bool)
    | [], V => (none, V)
    | a :: rest, V =>
      match f a V with
      | (some p, V') => (some ⟨.cons a p.1, p.2⟩, V')
      | (none, V') => go s f rest V'

private def fiveSucc : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => [1, 2]
  | ⟨1, _⟩ => [2]
  | ⟨2, _⟩ => [3]
  | ⟨3, _⟩ => [4]
  | _ => []

private def fiveGoal (s : Fin 5) : Bool := decide (s = 4)

-- The pass with the table finds a plan with limit 3.
example :
    (tablePass (graph 4 fiveSucc fiveGoal) (graphActions 4 fiveSucc fiveGoal) 3 0 0).1.isSome =
      true := by
  decide

-- The plan it finds has at most three actions.
example (p : (graph 4 fiveSucc fiveGoal).Solution 0)
    (hp : (tablePass (graph 4 fiveSucc fiveGoal) (graphActions 4 fiveSucc fiveGoal) 3 0 0).1 =
      some p) : p.1.length ≤ 3 :=
  tablePass_length_le _ hp

-- The pass that skips every state seen before returns no plan.
example :
    (visitedPass (graph 4 fiveSucc fiveGoal) (graphActions 4 fiveSucc fiveGoal) 3 0
      (fun _ => false)).1.isSome = false := by
  decide

private def chainSucc : Fin 8 → List (Fin 8)
  | ⟨0, _⟩ => [1, 6]
  | ⟨1, _⟩ => [2, 6]
  | ⟨2, _⟩ => [3, 6]
  | ⟨3, _⟩ => [4, 6]
  | ⟨4, _⟩ => [5, 6]
  | ⟨5, _⟩ => [6]
  | ⟨6, _⟩ => [7]
  | _ => []

private def noGoal (_ : Fin 8) : Bool := false

-- With limit 5, state 6 is expanded 4 times.
example :
    (tablePass (graph 7 chainSucc noGoal) (graphActions 7 chainSucc noGoal) 5 0 0).2.2 6 = 4 := by
  decide

-- With limit 5 there are 12 expansions in total.
example :
    ∑ t, (tablePass (graph 7 chainSucc noGoal) (graphActions 7 chainSucc noGoal) 5 0 0).2.2 t =
      12 := by
  decide

-- No plan is found, so every plan to a goal has more than five actions.
example (p : (graph 7 chainSucc noGoal).Solution 0) : 5 < p.1.length := by
  refine (tablePass_eq_none_iff (graphActions 7 chainSucc noGoal) 5 0).1 ?_ p
  have h : (tablePass (graph 7 chainSucc noGoal) (graphActions 7 chainSucc noGoal) 5 0 0).1.isSome =
      false := by
    decide
  exact Option.not_isSome_iff_eq_none.1 (by simp [h])

-- Limit 0 with a goal at the start: the plan with no action, and no expansion.
example :
    (tablePass (graph 4 fiveSucc (fun _ => true)) (graphActions 4 fiveSucc (fun _ => true))
      0 2 0).1.isSome = true ∧
    ∀ t, (tablePass (graph 4 fiveSucc (fun _ => true)) (graphActions 4 fiveSucc (fun _ => true))
      0 2 0).2.2 t = 0 := by
  decide

end CSLibExtTest.Planning.TranspositionTable
