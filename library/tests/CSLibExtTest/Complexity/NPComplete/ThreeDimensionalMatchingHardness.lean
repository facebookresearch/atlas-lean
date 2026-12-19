/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for SAT reduction to 3-DIMENSIONAL MATCHING -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching

-- Exact statement of the retired `theorem_wanted`.
example :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDimensionalMatchingDec :=
  satDec_polyManyOneRed_threeDimensionalMatching

-- Corollary: 3-DIMENSIONAL MATCHING is NP-hard via Cook-Levin.
example : Cslib.Complexity.NPHard threeDimensionalMatchingDec := fun L hL => by
  obtain ⟨f, hf, hfeq⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL
  obtain ⟨g, hg, hgeq⟩ := satDec_polyManyOneRed_threeDimensionalMatching
  exact ⟨g ∘ f, hf.comp hg, fun x => (hfeq x).trans (hgeq (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
