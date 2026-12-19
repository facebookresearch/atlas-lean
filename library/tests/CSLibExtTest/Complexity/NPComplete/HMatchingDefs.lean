/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HMatchingDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HMatching

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (m : ℕ) (hs : List (ℕ × ℕ)) (i : HMatchingInstance) :
    hMatchingDec m hs (bitEncode i) = true ↔ WellFormed i ∧ HMatchingFeasible m hs i := by
  simp [hMatchingDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Two disjoint edges `0 1` and `2 3` with bound `K`. -/
private abbrev twoEdges (K : ℕ) : HMatchingInstance := (4, [(0, 1), (2, 3)], K)

/-- The `j`-th copy of the edge `0 1` sits on `2j, 2j + 1`. -/
private def place (j : Fin 2) (a : Fin 2) : Fin 4 := ⟨a + 2 * j, by omega⟩

/-- Each placed copy of the edge is a copy in the two disjoint edges. -/
private def copyAt (j : Fin 2) :
    (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Copy (Graph (twoEdges 2)) :=
  ⟨⟨place j, fun {a b} h => by
    rw [edgeGraph_adj] at h
    rw [Graph, edgeGraph_adj]
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all [place]⟩,
    fun a b h => by
      change place j a = place j b at h
      simp only [place, Fin.mk.injEq] at h
      exact Fin.ext (by omega)⟩

/-- With `H` the edge `K_2`, the two disjoint edges are two vertex-disjoint copies: the decision
problem accepts `K = 2`. -/
example : hMatchingDec 2 [(0, 1)] (bitEncode (twoEdges 2)) = true := by
  have hw : WellFormed (twoEdges 2) := by unfold WellFormed; decide
  have hf : HMatchingFeasible 2 [(0, 1)] (twoEdges 2) := by
    refine ⟨copyAt, fun j j' hne => Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have := congrArg Fin.val hb
    change (place j' b).val = (place j a).val at this
    apply hne
    fin_cases j <;> fin_cases j' <;> fin_cases a <;> fin_cases b <;> simp_all [place]
  simp [hMatchingDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` with bound `2`. -/
private abbrev path : HMatchingInstance := (3, [(0, 1), (1, 2)], 2)

/-- Two vertex-disjoint edges need four vertices, and the path has three: the decision problem
rejects `K = 2`. -/
example : WellFormed path ∧ hMatchingDec 2 [(0, 1)] (bitEncode path) = false := by
  have hf : ¬ HMatchingFeasible 2 [(0, 1)] path := by
    rintro ⟨f, hdisj⟩
    have hinj : Function.Injective fun p : Fin 2 × Fin 2 => f p.1 p.2 := by
      rintro ⟨j, a⟩ ⟨j', b⟩ h
      simp only at h
      by_cases hj : j = j'
      · subst hj
        rw [(f j).injective h]
      · exact absurd ⟨b, h.symm⟩ (Set.disjoint_left.1 (hdisj hj) ⟨a, rfl⟩)
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  exact ⟨by unfold WellFormed; decide, by simp [hMatchingDec, bitDecode_bitEncode, hf]⟩

/-- No copies at all is vacuously feasible, but `K` must be positive. -/
example : HMatchingFeasible 2 [(0, 1)] ((2, [(0, 1)], 0) : HMatchingInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : HMatchingInstance) :=
  ⟨⟨fun j => j.elim0, fun j => j.elim0⟩, by unfold WellFormed; decide⟩

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : HMatchingInstance) :=
    by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hMatchingDec 2 [(0, 1)] [true] = false := by
  have h : bitDecode (α := HMatchingInstance) [true] = none := rfl
  simp [hMatchingDec, h]

end MetaMathlibExt.Complexity.NPComplete.HMatching
