/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.QueryCharacteristic

/-!
# Tests for the characteristic of a conjunctive query

Queries over relations `R`, `S` and `T` (relations `0`, `1` and `2`), with variables
`x, y, z = 0, 1, 2`:
* The path query `Q(x, y, z) :- R(x, y), S(y, z)` is connected and has characteristic
  `3 + 2 - 4 - 1 = 0`.
* The triangle query `Q(x, y, z) :- R(x, y), S(y, z), T(z, x)` is connected and has characteristic
  `3 + 3 - 6 - 1 = -1`.
* `Q(x, y, z) :- R(x, y), S(z)` has two connected components and characteristic
  `3 + 2 - 3 - 2 = 0`.
* `Q(x) :- R(x, x)` has total arity `2`, as both positions count, and characteristic
  `1 + 1 - 2 - 1 = -1`.
* `Q(x) :- R(x, y)` is not full, `Q(x, y) :- R(x), R(y)` has a self-join and `Q(x) :- R(x, 7)` has a
  constant, so none of them satisfies `Query.IsFullSelfJoinFree`.
-/

@[expose] public section

namespace Cslib.Databases.QueryCharacteristicTests

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- A variable of a query as a vertex of its hypergraph. -/
def vertex (Q : Query) (v : ℕ) (hv : v ∈ Q.varOrder) : Q.hypergraph.vertexSet :=
  ⟨v, List.mem_toFinset.mpr hv⟩

/-- Two variables of a common atom are joined by a path. -/
theorem reachable_of_mem {Q : Query} {x y : Q.hypergraph.vertexSet}
    (h : ∃ a ∈ Q.body, (x : ℕ) ∈ a.2.flatMap Term.vars ∧ (y : ℕ) ∈ a.2.flatMap Term.vars) :
    Q.variableGraph.Reachable x y := by
  obtain ⟨a, ha, hx, hy⟩ := h
  by_cases hxy : x = y
  · rw [hxy]
  · exact SimpleGraph.Adj.reachable
      ⟨hxy, _, ⟨a, ha, rfl⟩, by simpa using hx, by simpa using hy⟩

/-- A query is connected if some variable shares an atom with every variable. -/
theorem isConnected_of_hub {Q : Query} (v : ℕ) (hv : v ∈ Q.varOrder)
    (h : ∀ w ∈ Q.varOrder, ∃ a ∈ Q.body,
      v ∈ a.2.flatMap Term.vars ∧ w ∈ a.2.flatMap Term.vars) : Q.IsConnected :=
  Q.isConnected_iff.mpr <| (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨vertex Q v hv, fun w => reachable_of_mem (h w (List.mem_toFinset.mp w.2))⟩

/-! ### The path query -/

/-- `Q(x, y, z) :- R(x, y), S(y, z)`. -/
def pathQuery : Query :=
  ⟨[.var 0, .var 1, .var 2], [(0, [.var 0, .var 1]), (1, [.var 1, .var 2])]⟩

/-- The path query is full and self-join-free. -/
theorem isFullSelfJoinFree_pathQuery : pathQuery.IsFullSelfJoinFree := by
  constructor <;> decide

/-- The path query is connected: `y` shares an atom with every variable. -/
theorem isConnected_pathQuery : pathQuery.IsConnected :=
  isConnected_of_hub 1 (by decide) (by decide)

/-- The path query has characteristic `3 + 2 - 4 - 1 = 0`. -/
theorem characteristic_pathQuery : pathQuery.characteristic = 0 := by
  rw [isConnected_pathQuery.characteristic_eq]
  decide

/-! ### The triangle query -/

/-- `Q(x, y, z) :- R(x, y), S(y, z), T(z, x)`. -/
def triangleQuery : Query :=
  ⟨[.var 0, .var 1, .var 2],
    [(0, [.var 0, .var 1]), (1, [.var 1, .var 2]), (2, [.var 2, .var 0])]⟩

/-- The triangle query is full and self-join-free. -/
theorem isFullSelfJoinFree_triangleQuery : triangleQuery.IsFullSelfJoinFree := by
  constructor <;> decide

/-- The triangle query is connected: `x` shares an atom with every variable. -/
theorem isConnected_triangleQuery : triangleQuery.IsConnected :=
  isConnected_of_hub 0 (by decide) (by decide)

/-- The triangle query has characteristic `3 + 3 - 6 - 1 = -1`. -/
theorem characteristic_triangleQuery : triangleQuery.characteristic = -1 := by
  rw [isConnected_triangleQuery.characteristic_eq]
  decide

/-! ### A query with two connected components -/

/-- `Q(x, y, z) :- R(x, y), S(z)`. -/
def splitQuery : Query :=
  ⟨[.var 0, .var 1, .var 2], [(0, [.var 0, .var 1]), (1, [.var 2])]⟩

/-- `Q(x, y, z) :- R(x, y), S(z)` is full and self-join-free. -/
theorem isFullSelfJoinFree_splitQuery : splitQuery.IsFullSelfJoinFree := by
  constructor <;> decide

/-- No path leaves the component of `z`. -/
theorem eq_two_iff_of_reachable {v w : splitQuery.hypergraph.vertexSet}
    (h : splitQuery.variableGraph.Reachable v w) : (v : ℕ) = 2 ↔ (w : ℕ) = 2 := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih =>
    rw [ih]
    obtain ⟨-, _, ⟨a, ha, rfl⟩, hb, hc⟩ := hadj
    simp only [splitQuery, List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain rfl | rfl := ha <;> simp [Term.vars] at hb hc <;> omega

/-- `Q(x, y, z) :- R(x, y), S(z)` has the two connected components `{x, y}` and `{z}`. -/
theorem componentCount_splitQuery : splitQuery.componentCount = 2 := by
  let G := splitQuery.variableGraph
  let x := vertex splitQuery 0 (by decide)
  let z := vertex splitQuery 2 (by decide)
  refine Nat.card_eq_two_iff.mpr ⟨G.connectedComponentMk x, G.connectedComponentMk z, ?_, ?_⟩
  · intro h
    simpa [x, z, vertex] using eq_two_iff_of_reachable (SimpleGraph.ConnectedComponent.exact h)
  · refine Set.eq_univ_of_forall (SimpleGraph.ConnectedComponent.forall.mpr fun w => ?_)
    have key : ∀ w ∈ splitQuery.varOrder,
        (∃ a ∈ splitQuery.body, w ∈ a.2.flatMap Term.vars ∧ 0 ∈ a.2.flatMap Term.vars) ∨
        ∃ a ∈ splitQuery.body, w ∈ a.2.flatMap Term.vars ∧ 2 ∈ a.2.flatMap Term.vars := by
      decide
    exact (key w (List.mem_toFinset.mp w.2)).imp
      (fun h => SimpleGraph.ConnectedComponent.sound (reachable_of_mem h))
      (fun h => SimpleGraph.ConnectedComponent.sound (reachable_of_mem h))

/-- `Q(x, y, z) :- R(x, y), S(z)` is not connected. -/
theorem not_isConnected_splitQuery : ¬ splitQuery.IsConnected := by
  simp [Query.IsConnected, componentCount_splitQuery]

/-- `Q(x, y, z) :- R(x, y), S(z)` has characteristic `3 + 2 - 3 - 2 = 0`. -/
theorem characteristic_splitQuery : splitQuery.characteristic = 0 := by
  rw [Query.characteristic, componentCount_splitQuery]
  decide

/-! ### A repeated variable -/

/-- `Q(x) :- R(x, x)`. -/
def loopQuery : Query :=
  ⟨[.var 0], [(0, [.var 0, .var 0])]⟩

/-- `Q(x) :- R(x, x)` is full and self-join-free. -/
theorem isFullSelfJoinFree_loopQuery : loopQuery.IsFullSelfJoinFree := by
  constructor <;> decide

/-- `Q(x) :- R(x, x)` is connected. -/
theorem isConnected_loopQuery : loopQuery.IsConnected :=
  isConnected_of_hub 0 (by decide) (by decide)

/-- `Q(x) :- R(x, x)` has characteristic `1 + 1 - 2 - 1 = -1`. -/
theorem characteristic_loopQuery : loopQuery.characteristic = -1 := by
  rw [isConnected_loopQuery.characteristic_eq]
  decide

/-! ### Queries outside the class -/

/-- `Q(x) :- R(x, y)` is not full. -/
example : ¬ (⟨[.var 0], [(0, [.var 0, .var 1])]⟩ : Query).IsFullSelfJoinFree :=
  fun h => absurd h.full (by decide)

/-- `Q(x, y) :- R(x), R(y)` has a self-join. -/
example : ¬ (⟨[.var 0, .var 1], [(0, [.var 0]), (0, [.var 1])]⟩ : Query).IsFullSelfJoinFree :=
  fun h => absurd h.selfJoinFree (by decide)

/-- `Q(x) :- R(x, 7)` has a constant. -/
example : ¬ (⟨[.var 0], [(0, [.var 0, .const 7])]⟩ : Query).IsFullSelfJoinFree :=
  fun h => absurd h.consts_eq_nil (by decide)

end Cslib.Databases.QueryCharacteristicTests
