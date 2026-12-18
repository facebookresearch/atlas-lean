/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EliminationDegreeSequenceDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.EliminationDegreeSequence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EliminationDegreeSequenceInstance) :
    eliminationDegreeSequenceDec (bitEncode i) = true ↔
      WellFormed i ∧ EliminationDegreeSequenceFeasible i := by
  simp [eliminationDegreeSequenceDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- The edge `0 - 1` with the degree sequence `ds`. -/
private abbrev edge (ds : List ℕ) : EliminationDegreeSequenceInstance := (2, [(0, 1)], ds)

/-- In the edge, `u` and `v` are adjacent exactly when they differ. -/
private theorem edge_adj (ds : List ℕ) (u v : Fin 2) : (Graph (edge ds)).Adj u v ↔ u ≠ v := by
  unfold Graph
  rw [adj_iff]
  dsimp only [edge]
  revert u v
  decide

/-- Eliminating `0` first: `0` has the later neighbour `1`, and `1` has none. -/
private theorem one_zero_feasible : EliminationDegreeSequenceFeasible (edge [1, 0]) := by
  refine ⟨id, Function.injective_id, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · have : {u : Fin 2 | id 0 < id u ∧ (Graph (edge [1, 0])).Adj u 0} = {1} := by
      ext u
      rw [Set.mem_ofPred_eq, edge_adj]
      fin_cases u <;> decide
    rw [this, Set.ncard_singleton]
    rfl
  · have : {u : Fin 2 | id 1 < id u ∧ (Graph (edge [1, 0])).Adj u 1} = ∅ := by
      ext u
      rw [Set.mem_ofPred_eq, edge_adj]
      fin_cases u <;> decide
    rw [this, Set.ncard_empty]
    rfl

/-- Whichever vertex is eliminated first has the other as a later neighbour, so the sequence
`0, 0` is impossible. -/
private theorem zeros_infeasible : ¬ EliminationDegreeSequenceFeasible (edge [0, 0]) := by
  rintro ⟨f, hf, hd⟩
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.mp hf) 0
  obtain ⟨u, huv⟩ : ∃ u : Fin 2, u ≠ v := ⟨if v = 0 then 1 else 0, by fin_cases v <;> decide⟩
  have hlt : f v < f u := by
    rw [hv]
    exact Fin.pos_iff_ne_zero.mpr fun h => huv (hf (h.trans hv.symm))
  have hmem : u ∈ {u : Fin 2 | f v < f u ∧ (Graph (edge [0, 0])).Adj u v} :=
    ⟨hlt, (edge_adj _ u v).2 huv⟩
  have := (Set.ncard_eq_zero (Set.toFinite _)).mp ((hd v).trans (by rw [hv]; rfl))
  rw [this] at hmem
  exact hmem

/-- `edge [1, 0]` is well formed. -/
private theorem one_zero_wellFormed : WellFormed (edge [1, 0]) := by unfold WellFormed; decide

/-- The decision problem accepts the encoding of `edge [1, 0]`. -/
example : eliminationDegreeSequenceDec (bitEncode (edge [1, 0])) = true := by
  simp [eliminationDegreeSequenceDec, bitDecode_bitEncode, one_zero_wellFormed, one_zero_feasible]

/-- It rejects the encoding of the well-formed instance `edge [0, 0]`. -/
example : WellFormed (edge [0, 0]) ∧ eliminationDegreeSequenceDec (bitEncode (edge [0, 0])) =
    false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [eliminationDegreeSequenceDec, bitDecode_bitEncode, zeros_infeasible]

/-- Malformed: the sequence `[1]` is one entry short. A missing entry reads as `0` (`getD`), so
the elimination of `0` first still meets it and the feasibility predicate alone accepts the
instance. -/
example : EliminationDegreeSequenceFeasible (edge [1]) ∧ ¬ WellFormed (edge [1]) := by
  refine ⟨⟨id, Function.injective_id, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩,
    by unfold WellFormed; decide⟩
  · have : {u : Fin 2 | id 0 < id u ∧ (Graph (edge [1])).Adj u 0} = {1} := by
      ext u
      rw [Set.mem_ofPred_eq, edge_adj]
      fin_cases u <;> decide
    rw [this, Set.ncard_singleton]
    rfl
  · have : {u : Fin 2 | id 1 < id u ∧ (Graph (edge [1])).Adj u 1} = ∅ := by
      ext u
      rw [Set.mem_ofPred_eq, edge_adj]
      fin_cases u <;> decide
    rw [this, Set.ncard_empty]
    rfl

/-- Malformed: the entry `5` exceeds `n - 1 = 1`, and the edge listed twice. -/
example : ¬ WellFormed (edge [1, 5]) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], [1, 0]) : EliminationDegreeSequenceInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : eliminationDegreeSequenceDec [true] = false := by
  have h : bitDecode (α := EliminationDegreeSequenceInstance) [true] = none := rfl
  simp [eliminationDegreeSequenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.EliminationDegreeSequence
