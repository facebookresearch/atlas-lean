/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSetDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, bound `1`. -/
private abbrev edge : SplitConnectedDominatingSetInstance := (2, [(0, 1)], 1)

/-- Two vertices without an edge, bound `1`. -/
private abbrev apart : SplitConnectedDominatingSetInstance := (2, [], 1)

example (i : SplitConnectedDominatingSetInstance) :
    splitConnectedDominatingSetDec (bitEncode i) = true ↔
      WellFormed i ∧ SplitConnectedDominatingSetFeasible i := by
  simp [splitConnectedDominatingSetDec, bitDecode_bitEncode]

/-- A graph on one vertex is connected. -/
private theorem connected_single {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.induce (({v} : Finset (Fin n)) : Set (Fin n))).Connected :=
  have : Nonempty (({v} : Finset (Fin n)) : Set (Fin n)) := ⟨⟨v, by simp⟩⟩
  ⟨fun a b => by
    rw [Subtype.ext (show (a : Fin n) = b by
      have ha := a.2; have hb := b.2
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      rw [ha, hb])]⟩

/-- The edge is a split graph (its two ends form a clique) and one end dominates it. -/
private theorem edge_wellFormed : WellFormed edge := by
  refine ⟨by decide, ⟨Set.univ, fun a _ b _ hab => ?_, by simp⟩, by decide⟩
  fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem edge_feasible : SplitConnectedDominatingSetFeasible edge := by
  refine ⟨{⟨0, by decide⟩}, (Finset.card_singleton _).le, fun v => ?_, connected_single _ _⟩
  fin_cases v
  · exact Or.inl (by simp)
  · exact Or.inr ⟨⟨0, by decide⟩, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

/-- Two vertices without an edge: `{0}` is a clique and `{1}` independent, so the graph is
split, but no single vertex dominates it. -/
private theorem apart_wellFormed : WellFormed apart :=
  ⟨by decide, ⟨{⟨0, by decide⟩}, Set.pairwise_singleton _ _, fun a _ b _ _ h => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩, by decide⟩

private theorem apart_infeasible : ¬ SplitConnectedDominatingSetFeasible apart := by
  rintro ⟨S, hS, hdom, -⟩
  have : S = Finset.univ := Finset.eq_univ_of_forall fun v => by
    rcases hdom v with hv | ⟨u, -, hu⟩
    · exact hv
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  rw [this] at hS
  exact absurd hS (by decide)

/-- The decision problem accepts the encoding of `edge`. -/
example : splitConnectedDominatingSetDec (bitEncode edge) = true := by
  simp [splitConnectedDominatingSetDec, bitDecode_bitEncode, edge_wellFormed, edge_feasible]

/-- It rejects the encoding of the well-formed instance `apart`. -/
example : WellFormed apart ∧ splitConnectedDominatingSetDec (bitEncode apart) = false :=
  ⟨apart_wellFormed, by simp [splitConnectedDominatingSetDec, bitDecode_bitEncode, apart_infeasible]⟩

/-- Malformed: the bound `0`, although the edge has a split partition. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : SplitConnectedDominatingSetInstance) :=
  fun h => absurd h.2.2 (by decide)

/-- Malformed: a loop. -/
example : ¬ WellFormed ((2, [(0, 0)], 1) : SplitConnectedDominatingSetInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : splitConnectedDominatingSetDec [true] = false := by
  have h : bitDecode (α := SplitConnectedDominatingSetInstance) [true] = none := rfl
  simp [splitConnectedDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet
