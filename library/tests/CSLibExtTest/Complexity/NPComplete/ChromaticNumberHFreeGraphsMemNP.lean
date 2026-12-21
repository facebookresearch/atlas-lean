/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsMemNP

/-! # Tests for coloring graphs with a fixed forbidden induced subgraph -/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

open BitstringEncoding
open GraphColoring (GraphColoringInstance Graph)

-- Five isolated vertices fit in neither of the four-vertex exceptions.
example : chromaticNumberHFreeGraphsDec (⊥ : SimpleGraph (Fin 5)) ∈ Cslib.Complexity.NP := by
  apply chromaticNumberHFreeGraphs_mem_NP <;> rintro ⟨f⟩ <;>
    simpa using Fintype.card_le_of_injective f f.injective

-- Colorability of the empty graph does not override the strict positivity requirement.
example (H : SimpleGraph (Fin 5)) :
    chromaticNumberHFreeGraphsDec H (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  simp [chromaticNumberHFreeGraphsDec, bitDecode_bitEncode, WellFormed]

example {h : ℕ} (H : SimpleGraph (Fin h)) : chromaticNumberHFreeGraphsDec H [true] = false := by
  have bad : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [chromaticNumberHFreeGraphsDec, bad]

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
