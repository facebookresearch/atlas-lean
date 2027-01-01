/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.GraphIsomorphism

namespace Cslib.Complexity

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions

-- No constraints remain on the graph isomorphism, but both edge lists are still checked.
example (n : ℕ) (E F : List (ℕ × ℕ)) :
    simpleGraphIsoDec (bitEncode (n, E, F)) = true ↔
      WellFormed (n, E, F, []) ∧ Nonempty (Graph₁ (n, E, F, []) ≃g Graph₂ (n, E, F, [])) := by
  simp only [simpleGraphIsoDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    graphIsomorphismWithRestrictionsDec, decide_eq_true_eq]
  exact and_congr_right' ⟨fun ⟨π, _⟩ => ⟨π⟩, fun ⟨π⟩ => ⟨π, by simp⟩⟩

example : simpleGraphIsoDec [true] = false := by rfl

end Cslib.Complexity
