/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticNumberK33FreeDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# CHROMATIC NUMBER for K₃,₃-free graphs: tests of the definitions

`HasK33Subdivision` holds for `K₃,₃` and for the graph that arises from it by subdividing every
edge, so both are malformed instances although they are bipartite. It fails for every graph with
fewer than six vertices.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChromaticNumberK33FreeDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)
open ChromaticNumberK33Free

theorem dec_eq_true_iff (i : GraphColoringInstance) :
    chromaticNumberK33FreeDec (bitEncode i) = true ↔ WellFormed i ∧ GraphColoringFeasible i := by
  simp [chromaticNumberK33FreeDec, bitDecode_bitEncode]

/-- `K₃,₃` with the sides `0, 1, 2` and `3, 4, 5`. -/
def k33 : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

theorem hasK33Subdivision_k33 (K : ℕ) : HasK33Subdivision (Graph (6, k33, K)) := by
  have h : ∀ i j : Fin 3, (Graph (6, k33, K)).Adj (![0, 1, 2] i) (![3, 4, 5] j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, k33]
  have hinj : Function.Injective (Sum.elim ![0, 1, 2] ![3, 4, 5] : _ → Fin 6) := by decide
  refine ⟨![0, 1, 2], ![3, 4, 5], fun i j => (h i j).toWalk, hinj, fun i j => ?_,
    fun i j i' j' _ => ?_, fun i j k => ?_⟩
  · simpa [SimpleGraph.Walk.isPath_def] using (h i j).ne
  · simp [SimpleGraph.InternallyDisjoint]
  · simp

example (K : ℕ) : chromaticNumberK33FreeDec (bitEncode ((6, k33, K) : GraphColoringInstance)) =
    false :=
  Bool.eq_false_iff.mpr fun h => ((dec_eq_true_iff _).mp h).1.2.2 (hasK33Subdivision_k33 K)

/-- `K₃,₃` with every edge subdivided once: the vertex `6 + 3 i + j` is on the path from `i` to
`3 + j`. -/
def subdivided : List (ℕ × ℕ) :=
  [(0, 6), (6, 3), (0, 7), (7, 4), (0, 8), (8, 5), (1, 9), (9, 3), (1, 10), (10, 4), (1, 11),
    (11, 5), (2, 12), (12, 3), (2, 13), (13, 4), (2, 14), (14, 5)]

/-- The vertex on the path from `i` to `3 + j`. -/
def mid (i j : Fin 3) : Fin 15 := ⟨6 + 3 * i + j, by omega⟩

theorem hasK33Subdivision_subdivided (K : ℕ) :
    HasK33Subdivision (Graph (15, subdivided, K)) := by
  have h₁ : ∀ i j : Fin 3, (Graph (15, subdivided, K)).Adj (![0, 1, 2] i) (mid i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, subdivided, mid]
  have h₂ : ∀ i j : Fin 3, (Graph (15, subdivided, K)).Adj (mid i j) (![3, 4, 5] j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, subdivided, mid]
  have hinj : Function.Injective (Sum.elim ![0, 1, 2] ![3, 4, 5] : _ → Fin 15) := by decide
  have hne : ∀ i j : Fin 3, (![0, 1, 2] i : Fin 15) ≠ ![3, 4, 5] j := by decide
  have hmid : ∀ i j i' j' : Fin 3, (i, j) ≠ (i', j') → mid i j ≠ mid i' j' := by decide
  have ha : ∀ i j k : Fin 3, (![0, 1, 2] k : Fin 15) ≠ mid i j := by decide
  have hb : ∀ i j k : Fin 3, (![3, 4, 5] k : Fin 15) ≠ mid i j := by decide
  refine ⟨![0, 1, 2], ![3, 4, 5], fun i j => .cons (h₁ i j) (.cons (h₂ i j) .nil), hinj,
    fun i j => ?_, fun i j i' j' h => ?_, fun i j k => ?_⟩
  · simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨(h₁ i j).ne, hne i j⟩, (h₂ i j).ne⟩
  · simpa [SimpleGraph.InternallyDisjoint] using hmid i' j' i j h.symm
  · simpa using ⟨ha i j k, hb i j k⟩

example (K : ℕ) :
    chromaticNumberK33FreeDec (bitEncode ((15, subdivided, K) : GraphColoringInstance)) = false :=
  Bool.eq_false_iff.mpr fun h =>
    ((dec_eq_true_iff _).mp h).1.2.2 (hasK33Subdivision_subdivided K)

/-- The six branch vertices are different, so a graph with fewer vertices has no subdivision. -/
theorem not_hasK33Subdivision_of_lt {n : ℕ} (hn : n < 6) (G : SimpleGraph (Fin n)) :
    ¬ HasK33Subdivision G := by
  rintro ⟨a, b, -, h, -⟩
  have := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

-- A triangle is well formed with three colors and malformed without colors.
example : WellFormed (3, [(0, 1), (0, 2), (1, 2)], 3) :=
  ⟨⟨by decide, by decide⟩, by decide, not_hasK33Subdivision_of_lt (by decide) _⟩

example : ¬ WellFormed (3, [(0, 1), (0, 2), (1, 2)], 0) := fun h => absurd h.2.1 (by decide)

-- A bit string that is not an encoding is a no-instance.
example : chromaticNumberK33FreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [chromaticNumberK33FreeDec, h]

end CSLibExtTest.Complexity.NPComplete.ChromaticNumberK33FreeDefs
