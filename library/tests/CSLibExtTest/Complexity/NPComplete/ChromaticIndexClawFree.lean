/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticIndexClawFree

/-! # Tests for edge coloring on claw-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree

open MetaMathlibExt.BitstringEncoding
open EdgeColoring (EdgeColoringInstance)

example : chromaticIndexClawFreeDec (bitEncode ((2, [(0, 1)], 1) : EdgeColoringInstance)) =
    true := by
  simp only [chromaticIndexClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold EdgeColoring.WellFormed; decide, ?_, by decide⟩, [0], rfl, by decide, ?_⟩
  · rintro ⟨c, a, b, d, ca, cb, -, ab, -⟩
    change Fin 2 at c a b d
    omega
  · intro a ha b hb hab
    change a < 1 at ha
    change b < 1 at hb
    omega

-- Even with no edges the palette must be positive.
example : chromaticIndexClawFreeDec (bitEncode ((0, [], 0) : EdgeColoringInstance)) = false := by
  simp [chromaticIndexClawFreeDec, WellFormed]

-- Malformed bit strings and reversed duplicate edges are rejected.
example : chromaticIndexClawFreeDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := by decide
  simp [chromaticIndexClawFreeDec, h]

example : chromaticIndexClawFreeDec (bitEncode ((2, [(0, 1), (1, 0)], 2) : EdgeColoringInstance)) =
    false := by
  simp [chromaticIndexClawFreeDec, WellFormed, EdgeColoring.WellFormed]

-- An induced claw is excluded even with a separate color available for every edge.
private abbrev claw : EdgeColoringInstance := (4, [(0, 1), (0, 2), (0, 3)], 3)

example : chromaticIndexClawFreeDec (bitEncode claw) = false := by
  have h : ¬ WellFormed claw := by
    intro hw
    apply hw.2.1
    refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [claw, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] <;> decide
  simp [chromaticIndexClawFreeDec, h]

#print axioms chromaticIndexClawFree_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree
