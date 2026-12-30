/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.Pigeonhole
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClasses

/-!
# Tests for the Wilf classes of weak ascent sequences

There are 715 quadruples of patterns but at most 229 counting sequences, so at least four different
quadruples are avoided by equally many weak ascent sequences of every length.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace AscentSequenceQuadruplePatternsWeakAscentWilfClasses

open MetaMathlibExt

/-- The numbers of weak ascent sequences that avoid the patterns of `P`. -/
private noncomputable abbrev numbers (P : Finset (List ℕ)) (n : ℕ) : ℕ :=
  (weakAscentAvoiders P n).ncard

example : (numbers '' ↑(lengthThreePatterns.powersetCard 4)).ncard = 228 ∨
    (numbers '' ↑(lengthThreePatterns.powersetCard 4)).ncard = 229 :=
  weakAscent_wilf_classes_quadruples

example : ∃ f : ℕ → ℕ,
    3 < {P | P ∈ lengthThreePatterns.powersetCard 4 ∧ numbers P = f}.ncard := by
  classical
  have h : ((lengthThreePatterns.powersetCard 4).image numbers).card ≤ 229 := by
    rw [← Set.ncard_coe_finset, Finset.coe_image]
    rcases weakAscent_wilf_classes_quadruples with h | h
    · exact h.le.trans (by decide)
    · exact h.le
  obtain ⟨f, -, hf⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := 3)
    (fun P => Finset.mem_image_of_mem numbers) (by
      rw [Finset.card_powersetCard, card_lengthThreePatterns, show Nat.choose 13 4 = 715 by decide]
      omega)
  refine ⟨f, hf.trans_eq ?_⟩
  rw [← Set.ncard_coe_finset, Finset.coe_filter]

end AscentSequenceQuadruplePatternsWeakAscentWilfClasses
end MathlibExtTest.Combinatorics.Enumerative
