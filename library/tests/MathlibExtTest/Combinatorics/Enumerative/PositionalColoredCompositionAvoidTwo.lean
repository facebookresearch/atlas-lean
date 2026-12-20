/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionAvoidTwo

namespace MetaMathlibExt.PositionalColoredCompositionAvoidTwoTest

private theorem compositionsTwo : (Finset.univ : Finset (Composition 2)) =
    {Composition.single 2 (by decide), Composition.ones 2} := by
  symm
  apply Finset.eq_univ_of_card
  rw [composition_card]
  decide

private theorem compositionsThree : (Finset.univ : Finset (Composition 3)) =
    {Composition.single 3 (by decide), ⟨[1, 2], by simp, rfl⟩,
      ⟨[2, 1], by simp, rfl⟩, Composition.ones 3} := by
  symm
  apply Finset.eq_univ_of_card
  rw [composition_card]
  decide

-- The empty composition contributes the empty product.
example : (∑ c : Composition 0, (c.blocks.map fun p => if 2 ≤ p then p - 1 else p).prod) = 1 := by
  rw [colorTwoRestrictedCompositions_eq_even, positionalColoredCompositionCount_zero]

-- A part of size 2 has only one allowed restricted color, as does a part of size 1.
example : (∑ c : Composition 2, (c.blocks.map fun p => if 2 ≤ p then p - 1 else p).prod) = 2 := by
  rw [compositionsTwo]
  decide

-- At total 3, [3] allows color 3 and [1, 2] admits even color 2. Swapping the
-- positional parity changes the count; equality does not follow from an unweighted sum.
example : (∑ c : Composition 3, (c.blocks.map fun p => if 2 ≤ p then p - 1 else p).prod) = 5 ∧
    positionalColoredCompositionCount 2 0 3 = 5 ∧
    positionalColoredCompositionCount 2 1 3 = 7 := by
  simp only [positionalColoredCompositionCount, compositionsThree]
  decide

end MetaMathlibExt.PositionalColoredCompositionAvoidTwoTest
