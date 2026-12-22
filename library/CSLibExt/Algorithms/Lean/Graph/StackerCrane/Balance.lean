/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Decision
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# A cover that must repeat a directed service arc

The at-least-once convention is mathematically consequential when given arc prices
are independent of undirected travel. In this directed graph the two returns from
vertex one to vertex zero cannot both be serviced without using the outbound arc again.
-/

public section
namespace Cslib.Algorithms.Lean.StackerCrane
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

/-- **Arrivals and departures balance at every vertex in a closed list of moves.**
Counts are of traversals, including repetitions, not numbers of distinct incident arcs.

Source: count equality on the shifted endpoint traces, proved here. -/
theorem traversal_balance {M : Catalog} {c : List (Id M)} (closed : ∃ v, Walk M v v c) (u : ℕ) :
    (c.map (dst M)).count u = (c.map (src M)).count u := by
  obtain ⟨v,h⟩ := closed; have eq := congrArg (List.count u) h
  simp only [List.count_cons,List.count_append,List.count_nil] at eq; split at eq <;> omega

-- The bound 5 allows a closed walk using the sole outbound move from zero twice.
/-- **Four service arcs with two distinct returns to zero.** `repeatInstance` has three vertices,
directed edges `0 → 1`, `1 → 0`, `1 → 2` and `2 → 0`, each of length 1, no undirected edges, and
bound 5.

Source: small separating example constructed here. -/
@[expose] def repeatInstance : StackerCraneInstance :=
  (3,[(0,1,1),(1,0,1),(1,2,1),(2,0,1)],[],5)

-- Vertex zero has two incoming required arcs but just one outgoing required arc.
/-- **At-least-once is not exactly-once.** `repeatInstance` satisfies `StackerCraneFeasible`, and no
closed walk covering its required moves traverses each move at most once.

Source: original example proved here using balance of the replayed trace. -/
theorem service_repetition : StackerCraneFeasible repeatInstance ∧
    ∀ c, Tour (moves repeatInstance) (required repeatInstance) c → ¬c.Nodup := by
  let M := moves repeatInstance
  let c₀ : List (Fin 4) := [0,1,0,2,3]
  have witness : Walk M 0 0 c₀ := rfl
  have all (j : Fin 4) : j ∈ c₀ := by fin_cases j <;> decide
  constructor
  · exact ⟨c₀,(closed_iff_mod ..).mp ⟨0,witness⟩,fun j _ => all j,by decide⟩
  · intro c valid nd
    have perm : c.Perm (List.finRange M.length) :=
      (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr fun j => by
        have mark : j ∈ required repeatInstance := Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
        simp [valid.2 j mark]
    have h := traversal_balance valid.1 0
    rw [(perm.map (dst M)).count_eq 0,(perm.map (src M)).count_eq 0] at h
    change 2 = 1 at h; omega

end Cslib.Algorithms.Lean.StackerCrane
