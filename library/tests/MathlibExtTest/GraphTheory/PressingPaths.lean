/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import MathlibExt.GraphTheory.PressingPaths

/-! # Tests of legal presses, neighborhood complementation and winning lists on small paths -/

open PressingGame

private def path (color : Bool) : Position (Fin 2) where
  graph := SimpleGraph.pathGraph 2
  black := fun _ => color

-- An illegal first press rules out success without enumerating the vertices.
example {V : Type*} [DecidableEq V] (s : Position V) (v : V) (vs : List V) (h : s.black v = false) :
    ¬ s.Successful (v :: vs) := by
  simp [Position.Successful, List.foldlM, Position.press?, h]

-- A black pivot can be pressed, whereas the same vertex in white cannot.
example : ((path true).press? 0).isSome = true := rfl
example : (path false).press? 0 = none := rfl

-- Pressing the middle of 0—1—2 creates the missing edge 0—2 and isolates the pivot.
example :
    let s : Position (Fin 3) :=
      { graph := SimpleGraph.pathGraph 3, black := fun v => decide (v = 1) }
    ¬(SimpleGraph.pathGraph 3).Adj 0 2 ∧
      (s.press? 1).any (fun t =>
        let adj (v w : Fin 3) := @decide (t.graph.Adj v w) (t.decAdj v w)
        adj 0 2 && [0, 1, 2].all (fun v => !(adj 1 v))) = true := by
  decide

-- With a white edge the empty list leaves that edge intact; every nonempty list starts illegally.
example (xs : List (Fin 2)) : ¬ (path false).Successful xs := by
  cases xs with
  | nil =>
    intro h
    exact h.2 0 1 (by change (SimpleGraph.pathGraph 2).Adj 0 1; decide)
  | cons v vs =>
    simp [Position.Successful, List.foldlM, Position.press?, path]

-- Use each terminal position's stored adjacency decision to inspect its edges.
private instance instDecidableSuccessfulFinTwo (s : Position (Fin 2)) (xs : List (Fin 2)) :
    Decidable (s.Successful xs) := by
  unfold Position.Successful
  generalize xs.foldlM Position.press? s = result
  cases result with
  | none => exact isFalse id
  | some t =>
    letI := t.decAdj
    exact inferInstanceAs (Decidable ((∀ v, t.black v = false) ∧ ∀ x y, ¬t.graph.Adj x y))

-- Pressing either end of a black edge isolates and whitens both vertices.
private theorem single_success (v : Fin 2) : (path true).Successful [v] := by
  fin_cases v <;> decide

example : (solutionGraph (path true)).Adj ⟨[0], single_success 0⟩ ⟨[1], single_success 1⟩ := by
  refine ⟨?_, rfl, [], List.nil_sublist _, List.nil_sublist _, by decide⟩
  intro h
  have he : ([0] : List (Fin 2)) = [1] := congrArg Subtype.val h
  exact (by decide : ([0] : List (Fin 2)) ≠ [1]) he
