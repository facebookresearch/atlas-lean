/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarThreeDimensionalMatchingNPComplete
import CSLibExt.Complexity.NPComplete.ExactHittingSetMemNP

/-! # Tests for planar three-dimensional matching -/

namespace CSLibExtTest.Complexity.NPComplete.PlanarThreeDimensionalMatching

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PlanarThreeDimensionalMatching
open MetaMathlibExt.Complexity.NPComplete.ExactHittingSet
  (exactHittingSetDec exactHittingSet_mem_NP)
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
  (ThreeDimensionalMatchingInstance)

-- The verifier has an accepting certificate even for the graph with no vertices.
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    ComplexityTheory.IsPolyTime R ∧ ∃ w, w.length ≤ p.eval
      (bitEncode ((0, []) : ThreeDimensionalMatchingInstance)).length ∧
      R (bitEncode ((0, []) : ThreeDimensionalMatchingInstance), w) := by
  obtain ⟨p, R, hR, h⟩ := planarThreeDimensionalMatching_npComplete.1
  refine ⟨p, R, hR, (h _).mp ?_⟩
  simp only [planarThreeDimensionalMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by simp [MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching.WellFormed],
    by simp, Or.inl (by rintro ⟨i⟩; exact Fin.elim0 (show Fin 0 from i))⟩,
    [], List.Sublist.refl _, rfl, by simp⟩

-- Duplicate triples are malformed even when one of them alone would be a matching.
example : planarThreeDimensionalMatchingDec
    (bitEncode ((1, [(0, 0, 0), (0, 0, 0)]) : ThreeDimensionalMatchingInstance)) = false := by
  simp [planarThreeDimensionalMatchingDec, WellFormed]

example : Cslib.CookLevin.PolyManyOneRed exactHittingSetDec planarThreeDimensionalMatchingDec :=
  planarThreeDimensionalMatching_npComplete.2 _ exactHittingSet_mem_NP

end CSLibExtTest.Complexity.NPComplete.PlanarThreeDimensionalMatching
