/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BipartiteInterchange
meta import MathlibExt.Combinatorics.SimpleGraph.BipartiteInterchange

open SimpleGraph.RyserInterchange

-- Row degrees 2,2,2,1 and column degrees 3,2,1,1, with two different input boards.
-- The degree-three column and degree-two rows rule out the perfect-matching case.
private def A : Board (Fin 4) (Fin 4)
  | 0 => {0, 2} | 1 => {0, 1} | 2 => {1, 3} | _ => {0}
private def B : Board (Fin 4) (Fin 4)
  | 0 => {0, 1} | 1 => {0, 2} | 2 => {0, 3} | _ => {1}
private def normal : Board (Fin 4) (Fin 4)
  | 0 => {0, 1} | 1 => {0, 1} | 2 => {0, 2} | _ => {3}
private def four : List (Fin 4) := [0, 1, 2, 3]
private def moves : List (Move (Fin 4) (Fin 4)) :=
  [((0, 1), (2, 1)), ((1, 2), (2, 1)), ((2, 3), (3, 0)),
   ((2, 3), (2, 3)), ((1, 3), (1, 2))]

-- Run the exported constructor, including its stable sorting and exact tie order. These guards
-- are execution tests; the endpoint and legality proofs below use only kernel-checked lemmas.
#guard decide (∀ i, canonical four (fun r => (A r).card) (column A Finset.univ) four i = normal i)
#guard solve four four A B == some moves
example : ∀ i, (replay A moves).map (fun X => X i) = some (B i) := by decide +kernel
example : Script A moves B := by
  apply (replay_spec ..).mp
  cases h : replay A moves with
  | none => exact (by decide +kernel : replay A moves ≠ none) h |>.elim
  | some X => congr 1; funext i
              have ok : ∀ j, (replay A moves).map (fun Y => Y j) = some (B j) := by decide +kernel
              simpa [h] using ok i
-- Check the public correctness certificate for the actual solver, independently of its choice
-- of this particular route.
example {l} (hit : solve four four A B = some l) : replay A l = some B ∧ l.length ≤ 14 := by
  simpa only [show 2 * (four.map (fun i => (A i).card)).sum = 14 by decide] using
    solve_some four four (by decide) (by decide) (by decide) (by decide) hit

example : switchGraph.Reachable A B := (graph_degree_iff A B).mpr (by
  intro v; cases v with
  | inl i =>
    rw [degree_left, degree_left]; exact (by decide +kernel : ∀ r, (A r).card = (B r).card) i
  | inr j =>
    rw [degree_right, degree_right]
    exact (by decide +kernel : ∀ c, column A Finset.univ c = column B Finset.univ c) j)

-- An already occupied replacement cell makes a rectangle illegal. Swapping two
-- labeled row neighborhoods keeps the sorted degree list but changes the labeled margins.
example : (replay A [((0, 1), (0, 1))]).isNone = true := by decide +kernel
private def bad (i : Fin 4) := A (Equiv.swap 0 3 i)
example : solve four four A bad = none := by decide +kernel
example : ¬switchGraph.Reachable A bad := (solve_none four four A bad).mp (by decide +kernel)
#guard solve ([] : List (Fin 0)) four (fun _ => ∅) (fun _ => ∅) == some []
