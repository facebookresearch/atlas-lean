/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FreeCoordinateImageDistance
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Linear output distance on a partially fixed source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, oblivious bit-fixing example, p. 173. Vadhan gives a bit-fixing source as an example of min-entropy. The finite abelian-group result calculates the output loss rather than assuming a uniform output or reconstructing the input. -/

open MathlibExt.Probability.FreeCoordinateImageDistance
namespace FreeCoordinateImageDistanceTest
-- A fixed coordinate supplies the offset for the zero map: both seeds reach that one symbol.
example : copies (0 : ZMod 2 →+ ZMod 2) 1 1 = 2 ∧ copies (0 : ZMod 2 →+ ZMod 2) 1 0 = 0 := by
  decide +kernel

-- For the zero map, the offsets 0 and 1 differ outside the image, so `cosets` gives
-- disjoint output supports.
example : ∀ y, copies (0 : ZMod 2 →+ ZMod 2) 0 y = 0 ∨ copies (0 : ZMod 2 →+ ZMod 2) 1 y = 0 :=
  (cosets (0 : ZMod 2 →+ ZMod 2) 0 1).2.2 (by simp)

-- `distance` for the zero map: only one of the two outputs is attained, so the distance is 1/2.
example : (∑ y, |(copies (0 : ZMod 2 →+ ZMod 2) 0 y : ℝ) / Fintype.card (ZMod 2) -
    1 / Fintype.card (ZMod 2)|) / 2 = 1 / 2 := by
  rw [distance, show @Finset.filter (ZMod 2) (fun y ↦ y - 0 ∈ (0 : ZMod 2 →+ ZMod 2).range)
    (fun _ ↦ Classical.propDecidable _) Finset.univ = {0} from ?_]
  · norm_num
  · ext y; simp

-- `distance` for the identity map: every output is attained, so the distance is 0.
example : (∑ y, |(copies (AddMonoidHom.id (ZMod 2)) 0 y : ℝ) / Fintype.card (ZMod 2) -
    1 / Fintype.card (ZMod 2)|) / 2 = 0 := by
  rw [distance, show @Finset.filter (ZMod 2) (fun y ↦ y - 0 ∈ (AddMonoidHom.id (ZMod 2)).range)
    (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ from ?_]
  · norm_num
  · ext y; simp
end FreeCoordinateImageDistanceTest
