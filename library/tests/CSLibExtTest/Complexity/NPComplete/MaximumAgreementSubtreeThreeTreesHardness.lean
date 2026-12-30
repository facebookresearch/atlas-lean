/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesHardness
import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to MAXIMUM AGREEMENT SUBTREE for three trees -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesHardness

open MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees
open Cslib.Complexity Cslib.CookLevin

-- One edge on two vertices gives three rows of two leaves.
example : target 2 [(0, 1)] 3 =
    (6, [[0, 1, 2, 3, 4, 5], [0], [1], [2], [3], [4], [5], [0, 2], [1, 3]],
      [[0, 1, 2, 3, 4, 5], [0], [1], [2], [3], [4], [5], [2, 4], [3, 5]],
      [[0, 1, 2, 3, 4, 5], [0], [1], [2], [3], [4], [5], [0, 1]], 5) := by
  decide

-- The edge number one uses the row number two.
example : rungs 3 [(0, 1), (1, 2)] = [(0, 1), (7, 8)] := by decide

example : WellFormed (target 3 [(0, 1)] 2) :=
  target_wellFormed (by decide) (by simp [Proper])

-- The vertices 0 and 2 are independent: take the even rows of their columns and the odd row of
-- the column of 1.
example : MaximumAgreementSubtreeThreeTreesFeasible (target 3 [(0, 1)] 2) :=
  ⟨({0, 2, 4, 6, 8} : Finset (Fin 9)), by decide, by decide, by decide⟩

example : ¬MaximumAgreementSubtreeThreeTreesFeasible (target 3 [(0, 1)] 3) := by
  rw [target_iff (by decide) (by simp [Proper]) le_rfl]
  rintro ⟨S, hS, hk, hs⟩
  obtain rfl := Finset.eq_of_subset_of_card_le hS hk
  exact hs (0, 1) (by decide) (by decide)

-- Without edges, all three vertices are independent, and there is no fourth one.
example : MaximumAgreementSubtreeThreeTreesFeasible (target 3 [] 3) :=
  ⟨Finset.univ, by decide, by decide, by decide⟩

example : ¬MaximumAgreementSubtreeThreeTreesFeasible (target 3 [] 4) :=
  fun ⟨Y, hY, _⟩ => absurd (hY.trans Y.card_le_univ) (by decide)

-- The number of vertices is cut to the length of the input, and then three vertices are added.
example : emit ([true, false, false], 2, [(0, 1)], 1, 0) = target 5 [(0, 1)] 4 := by decide

example : emit ([true], 2, [], 1, 0) = target 4 [] 4 := by decide

-- Strings that encode no formula go to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, decodeCNF x = none → maximumAgreementSubtreeThreeTreesDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumAgreementSubtreeThreeTrees
  exact ⟨f, hf, fun x hx => (h x).symm.trans (DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx)⟩

example : NPComplete maximumAgreementSubtreeThreeTreesDec :=
  .mk maximumAgreementSubtreeThreeTrees_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_maximumAgreementSubtreeThreeTrees)

end CSLibExtTest.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesHardness
