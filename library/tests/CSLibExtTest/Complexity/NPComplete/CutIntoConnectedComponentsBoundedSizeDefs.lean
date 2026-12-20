/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeDefs

/-!
# Boundary cases for CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE
-/

namespace CSLibExtTest.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete GraphColoring CutIntoConnectedComponentsBoundedSize

-- Two isolated vertices are allowed: each part consists of one vertex.
example : cutIntoConnectedComponentsBoundedSizeDec
    (bitEncode ((2, [], 1) : GraphColoringInstance)) = true := by
  simp only [cutIntoConnectedComponentsBoundedSizeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [CutIntoConnectedComponentsBoundedSize.WellFormed, GraphColoring.WellFormed],
    {0}, by decide, by decide, ?_, ?_⟩
  · rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨0, by simp⟩⟩⟩
    have h : ∀ u v : ↥({0} : Finset (Fin 2)), u = v := by decide
    rw [h u v]
  · rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨1, by decide⟩⟩⟩
    have h : ∀ u v : ↥(({0} : Finset (Fin 2))ᶜ), u = v := by decide
    rw [h u v]

-- A single vertex cannot supply two nonempty parts, even with a large bound.
example : cutIntoConnectedComponentsBoundedSizeDec
    (bitEncode ((1, [], 5) : GraphColoringInstance)) = false := by
  simp only [cutIntoConnectedComponentsBoundedSizeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, -, -, h, k⟩
  obtain ⟨⟨u, hu⟩⟩ := h.nonempty
  obtain ⟨⟨v, hv⟩⟩ := k.nonempty
  exact Finset.mem_compl.mp hv ((Subsingleton.elim u v) ▸ hu)

-- Reverse duplicates and truncated inputs are rejected.
example : cutIntoConnectedComponentsBoundedSizeDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : GraphColoringInstance)) = false := by
  simp [cutIntoConnectedComponentsBoundedSizeDec, CutIntoConnectedComponentsBoundedSize.WellFormed,
    GraphColoring.WellFormed]

example : cutIntoConnectedComponentsBoundedSizeDec [true] = false := rfl

end CSLibExtTest.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize
