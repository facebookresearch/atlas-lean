/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingBipartiteDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MaximumInducedMatching.MaximumInducedMatchingInstance) :
    maximumInducedMatchingBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧ MaximumInducedMatching.MaximumInducedMatchingFeasible i := by
  simp [maximumInducedMatchingBipartiteDec, bitDecode_bitEncode]

/-- The edge `0 - 1`, asking for one edge. -/
private abbrev one : MaximumInducedMatching.MaximumInducedMatchingInstance :=
  (2, [(0, 1)], 1)

/-- The path `0 - 1 - 2 - 3`, asking for two edges. -/
private abbrev path4 : MaximumInducedMatching.MaximumInducedMatchingInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 2)

/-- The edge is an induced matching with one edge. -/
private theorem one_feasible : MaximumInducedMatching.MaximumInducedMatchingFeasible one :=
  ⟨[(0, 1)], List.Sublist.refl _, le_rfl, by simp, by simp⟩

/-- The path `0 - 1 - 2 - 3` has no induced matching with two edges: two adjacent edges share a
vertex, and the end edges are joined by `1 - 2`. -/
private theorem path4_not_feasible :
    ¬ MaximumInducedMatching.MaximumInducedMatchingFeasible path4 := by
  rintro ⟨M, hM, hlen, hdis, hind⟩
  have key : ∀ M ∈ [(0, 1), (1, 2), (2, 3)].sublists, 2 ≤ M.length →
      ¬ ((∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
          e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
        ∀ e ∈ [(0, 1), (1, 2), (2, 3)], ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
          ¬ ((e.1 = e1.1 ∨ e.1 = e1.2) ∧ (e.2 = e2.1 ∨ e.2 = e2.2) ∨
            (e.2 = e1.1 ∨ e.2 = e1.2) ∧ (e.1 = e2.1 ∨ e.1 = e2.2))) := by
    decide
  exact key M (List.mem_sublists.2 hM) hlen ⟨hdis, hind⟩

/-- A graph on `Fin n` is bipartite when the parity of its vertices is a proper coloring. -/
private theorem isBipartite_of_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, G.Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2) : G.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => (⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun {u v} huv heq => h u v huv (congrArg Fin.val heq))⟩

/-- The decision problem accepts the edge `0 - 1`. -/
example : maximumInducedMatchingBipartiteDec (bitEncode one) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by unfold MaximumInducedMatching.WellFormed; decide,
    isBipartite_of_parity fun u v h => ?_, by decide⟩, one_feasible⟩
  revert h
  fin_cases u <;> fin_cases v <;> simp [Cslib.Complexity.Karp.edgeGraph]

/-- It rejects the bipartite path `0 - 1 - 2 - 3` asking for two edges. -/
example : WellFormed path4 ∧ maximumInducedMatchingBipartiteDec (bitEncode path4) = false := by
  refine ⟨⟨by unfold MaximumInducedMatching.WellFormed; decide,
    isBipartite_of_parity fun u v h => ?_, by decide⟩, by
    simp [maximumInducedMatchingBipartiteDec, bitDecode_bitEncode, path4_not_feasible]⟩
  revert h
  fin_cases u <;> fin_cases v <;> simp [Cslib.Complexity.Karp.edgeGraph]

/-- The triangle on `0, 1, 2`, asking for one edge. -/
private abbrev triangle : MaximumInducedMatching.MaximumInducedMatchingInstance :=
  (3, [(0, 1), (1, 2), (2, 0)], 1)

/-- It rejects the triangle, which has an induced matching with one edge but is not bipartite:
only well formedness rejects it. -/
example : MaximumInducedMatching.MaximumInducedMatchingFeasible triangle ∧
    maximumInducedMatchingBipartiteDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := by
    rintro ⟨-, ⟨c⟩, -⟩
    have h01 := c.valid (show (Cslib.Complexity.Karp.edgeGraph 3 triangle.2.1).Adj 0 1 by
      simp [Cslib.Complexity.Karp.edgeGraph])
    have h12 := c.valid (show (Cslib.Complexity.Karp.edgeGraph 3 triangle.2.1).Adj 1 2 by
      simp [Cslib.Complexity.Karp.edgeGraph])
    have h02 := c.valid (show (Cslib.Complexity.Karp.edgeGraph 3 triangle.2.1).Adj 0 2 by
      simp [Cslib.Complexity.Karp.edgeGraph])
    generalize c 0 = a at h01 h02
    generalize c 1 = b at h01 h12
    generalize c 2 = d at h12 h02
    revert a b d
    decide
  exact ⟨⟨[(0, 1)], by simp, le_rfl, by simp, by simp⟩, by
    simp [maximumInducedMatchingBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`. -/
example :
    ¬ WellFormed ((2, [(0, 1)], 0) : MaximumInducedMatching.MaximumInducedMatchingInstance) :=
  fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumInducedMatchingBipartiteDec [true] = false := by
  have h : bitDecode (α := MaximumInducedMatching.MaximumInducedMatchingInstance) [true] = none := rfl
  simp [maximumInducedMatchingBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite
