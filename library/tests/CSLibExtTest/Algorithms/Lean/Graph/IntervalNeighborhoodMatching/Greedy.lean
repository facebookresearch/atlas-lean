/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.IntervalNeighborhoodMatching.Greedy
meta import CSLibExt.Algorithms.Lean.Graph.IntervalNeighborhoodMatching.Greedy

/-! A flexible job must not take the only slot of a less flexible one. -/

namespace Cslib.Algorithms.Lean.IntervalNeighborhoodMatching.GreedyTests

open Finset BipartiteMatching

private def lo (i : Fin 3) : ℕ := if i = 2 then 1 else 0
private def hi (i : Fin 3) : ℕ := if i = 0 then 2 else if i = 1 then 0 else 1
private def expected : Finset (Fin 3 × Fin 3) := {(1,0),(2,1),(0,2)}

-- Establish the competing witness without relying on evaluation of the algorithm.
private theorem perfect : IsMatching (neighbors lo hi 3) expected := ⟨by decide,by decide,by decide⟩

example : (matching lo hi 3).card = 3 := by
  have lb := (matching_spec lo hi 3).2 expected perfect
  have size : expected.card = 3 := by decide
  have ok := (matching_spec lo hi 3).1
  have inj : Set.InjOn Prod.fst ((matching lo hi 3) : Set (Fin 3 × Fin 3)) :=
    fun p hp q hq => ok.left p hp q hq
  have bound := card_le_univ ((matching lo hi 3).image Prod.fst)
  rw [Fintype.card_fin,card_image_of_injOn inj] at bound; omega

private def check : IO Unit := do
  unless matching lo hi 3 == expected do throw (IO.userError "earliest deadline keeps all jobs")
  let tie := matching (fun _ : Fin 3 => 0) (fun _ => 1) 2
  unless tie == {(0,0),(1,1)} do throw (IO.userError "stable ties with an unmatched job")
  unless matching (fun _ : Fin 0 => 0) (fun _ => 0) 3 == ∅ do throw (IO.userError "no jobs")

#eval check

end Cslib.Algorithms.Lean.IntervalNeighborhoodMatching.GreedyTests
