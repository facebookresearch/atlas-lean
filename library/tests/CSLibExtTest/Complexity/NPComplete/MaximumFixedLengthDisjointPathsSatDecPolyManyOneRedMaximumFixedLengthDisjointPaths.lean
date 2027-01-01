/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsSatDecPolyManyOneRedMaximumFixedLengthDisjointPaths

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths

open MetaMathlibExt.BitstringEncoding (bitEncode)

private abbrev chain : MaximumFixedLengthDisjointPathsInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)], 0, 5, 1, 5)

/-- A split two-vertex digraph with one arc gives a feasible path of length five. -/
example : maximumFixedLengthDisjointPathsDec (bitEncode chain) = true := by
  have hW : WellFormed chain := by unfold WellFormed; decide
  have hP : MaximumFixedLengthDisjointPathsFeasible chain := by
    let p : (Graph chain).Walk ⟨0, by decide⟩ ⟨5, by decide⟩ :=
      .cons (v := ⟨1, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
        (.cons (v := ⟨2, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
          (.cons (v := ⟨3, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
            (.cons (v := ⟨4, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
              (.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil))))
    exact ⟨by decide, by decide, fun _ => p, fun a b _ => Subsingleton.elim a b,
      fun _ => ⟨by simp [p, SimpleGraph.Walk.cons_isPath_iff], by simp [p]⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim⟩
  simp [maximumFixedLengthDisjointPathsDec, hW, hP]

/-- Coincident terminals make the encoded instance malformed. -/
example : maximumFixedLengthDisjointPathsDec (bitEncode
    ((6, chain.2.1, 0, 0, 1, 5) : MaximumFixedLengthDisjointPathsInstance)) = false := by
  have h : ¬WellFormed (6, chain.2.1, 0, 0, 1, 5) := by unfold WellFormed; decide
  simp [maximumFixedLengthDisjointPathsDec, h]

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

/-- The polynomial-time reduction preserves acceptance, rejection, and rejection of an
undecodable SAT input. -/
example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
    maximumFixedLengthDisjointPathsDec (reduce (encodeCNF [[(0, true)]])) = true ∧
    maximumFixedLengthDisjointPathsDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    maximumFixedLengthDisjointPathsDec (reduce []) = false := by
  obtain ⟨reduce, hp, h⟩ := satDec_polyManyOneRed_maximumFixedLengthDisjointPaths
  refine ⟨reduce, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    have e : C = [(0, true)] := by simpa using hC
    subst C
    exact ⟨0, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, he⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hy, hf⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    rw [he] at hf
    contradiction
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
