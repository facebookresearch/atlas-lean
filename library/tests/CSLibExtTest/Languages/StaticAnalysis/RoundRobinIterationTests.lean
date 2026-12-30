/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.RoundRobinIteration
public meta import CSLibExt.Languages.StaticAnalysis.RoundRobinIteration
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Tests for round-robin iteration in reverse postorder

The flow graph `loop` has the edges `0 → 1 → 2 → 1`; its only back edge is `2 → 1`. Node `0`
generates the value `3` of the chain `0 < 1 < 2 < 3 < 4`, and node `2` caps values at `1`. Data
goes from `0` to `2` within the first pass, the second pass takes it around the loop, and the
third pass changes nothing.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.RoundRobinIterationTests

open Cslib.StaticAnalysis

/-- The flow graph `0 → 1 → 2 → 1`. -/
def loop : FlowGraph (Fin 3) where
  vertices := [0, 1, 2]
  vertices_nodup := by decide
  vertices_complete := by intro v; fin_cases v <;> simp
  adjacency := ![[1], [2], [1]]
  entry := 0
  reachable_entry := by
    have h1 : Relation.ReflTransGen (fun u v : Fin 3 => v ∈ ![[1], [2], [1]] u) 0 1 :=
      .single (by decide)
    intro v
    fin_cases v
    exacts [.refl, h1, h1.tail (by decide)]

/-- Node `0` generates `3`, node `1` keeps a value and node `2` caps it at `1`. -/
def transfer : Fin 3 → Fin 5 → Fin 5 := ![fun _ => 3, id, fun x => x ⊓ 1]

#guard loop.reversePostorder == [0, 1, 2]
#guard loop.traversal.parents == [(1, 0), (2, 1)]

-- Algorithm K. Before the first pass only the entry has a value.
#guard loop.roundsK transfer 0 = ![((0 : Fin 5) : WithTop (Fin 5)), ⊤, ⊤]
#guard loop.roundsK transfer 1 = fun n => ((![0, 3, 3] n : Fin 5) : WithTop (Fin 5))
#guard loop.roundsK transfer 2 = fun n => ((![0, 1, 1] n : Fin 5) : WithTop (Fin 5))
#guard loop.roundsK transfer 3 = loop.roundsK transfer 2

-- Algorithm MK already meets the transferred greatest element of node `2` in the first pass.
#guard loop.roundsMK transfer 0 = ![0, 4, 4]
#guard loop.roundsMK transfer 1 = ![0, 1, 1]
#guard loop.roundsMK transfer 2 = loop.roundsMK transfer 1

example : loop.IsBackEdge 2 1 ↔ loop.finishIndex 2 ≤ loop.finishIndex 1 :=
  loop.isBackEdge_iff_finishIndex_le (by simp [Cslib.Algorithms.Lean.DirectedAdjacency.Edge, loop])

-- On the finite chain, Algorithm K stops, at the meet-over-all-paths solution.
example : ∃ a : Fin 3 → Fin 5, loop.IsMeetOverAllPaths transfer a := by
  have hstop := loop.passCountK_lt_top transfer
  obtain ⟨a, -, ha⟩ := loop.isMeetOverAllPaths_of_passCountK_lt_top (by decide) hstop
  exact ⟨a, ha⟩

end Cslib.StaticAnalysis.RoundRobinIterationTests
