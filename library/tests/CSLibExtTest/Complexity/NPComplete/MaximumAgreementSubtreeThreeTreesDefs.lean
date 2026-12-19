/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The rooted tree on leaves `0, 1, 2` that groups `0` with `1`. -/
private abbrev t01 : List (List ℕ) := [[0, 1, 2], [0], [1], [2], [0, 1]]

/-- The rooted tree on leaves `0, 1, 2` that groups `1` with `2`. -/
private abbrev t12 : List (List ℕ) := [[0, 1, 2], [0], [1], [2], [1, 2]]

/-- The first tree is a hierarchy on the three leaves. -/
private theorem t01_hier : IsHierarchy Finset.univ (clusters 3 t01) := by
  unfold IsHierarchy; decide

/-- The second tree is a hierarchy on the three leaves. -/
private theorem t12_hier : IsHierarchy Finset.univ (clusters 3 t12) := by
  unfold IsHierarchy; decide

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumAgreementSubtreeThreeTreesInstance) :
    maximumAgreementSubtreeThreeTreesDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumAgreementSubtreeThreeTreesFeasible i := by
  simp [maximumAgreementSubtreeThreeTreesDec, bitDecode_bitEncode]

/-- Restricting the grouping `{0, 1}` to the leaves `{0, 2}` leaves the singleton `{0}`. -/
example : restrict (clusters 3 t01) {0, 2} = {{0, 2}, {0}, {2}} := by decide

/-- Three copies of one tree agree on all three leaves. -/
private theorem same_feasible :
    MaximumAgreementSubtreeThreeTreesFeasible (3, t01, t01, t01, 3) :=
  ⟨Finset.univ, by decide, rfl, rfl⟩

/-- The decision problem accepts three copies of one tree with bound `3`. -/
example : maximumAgreementSubtreeThreeTreesDec (bitEncode (3, t01, t01, t01, 3)) = true := by
  have hw : WellFormed (3, t01, t01, t01, 3) := ⟨by decide, t01_hier, t01_hier, t01_hier⟩
  simp [maximumAgreementSubtreeThreeTreesDec, bitDecode_bitEncode, hw, same_feasible]

/-- Two different trees still agree on the leaves `{0, 2}`. -/
private theorem differ2_feasible :
    MaximumAgreementSubtreeThreeTreesFeasible (3, t01, t12, t01, 2) :=
  ⟨{0, 2}, by decide, by decide, by decide⟩

/-- The decision problem accepts two different trees with bound `2`. -/
example : maximumAgreementSubtreeThreeTreesDec (bitEncode (3, t01, t12, t01, 2)) = true := by
  have hw : WellFormed (3, t01, t12, t01, 2) := ⟨by decide, t01_hier, t12_hier, t01_hier⟩
  simp [maximumAgreementSubtreeThreeTreesDec, bitDecode_bitEncode, hw, differ2_feasible]

/-- On all three leaves the groupings `{0, 1}` and `{1, 2}` disagree. -/
private theorem differ3_infeasible :
    ¬ MaximumAgreementSubtreeThreeTreesFeasible (3, t01, t12, t01, 3) := by
  rintro ⟨Y, hY, h1, -⟩
  obtain rfl : Y = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hY))
  exact absurd h1 (by decide)

/-- The decision problem rejects two different trees with bound `3`. -/
example : WellFormed (3, t01, t12, t01, 3) ∧
    maximumAgreementSubtreeThreeTreesDec (bitEncode (3, t01, t12, t01, 3)) = false := by
  refine ⟨⟨by decide, t01_hier, t12_hier, t01_hier⟩, ?_⟩
  simp [maximumAgreementSubtreeThreeTreesDec, bitDecode_bitEncode, differ3_infeasible]

/-- A cluster list without singletons is no hierarchy, but three equal copies agree. -/
private theorem rootOnly_feasible :
    MaximumAgreementSubtreeThreeTreesFeasible (3, [[0, 1, 2]], [[0, 1, 2]], [[0, 1, 2]], 3) :=
  ⟨Finset.univ, by decide, rfl, rfl⟩

/-- Well-formedness requires hierarchies, so the decision problem rejects it. -/
example : ¬ WellFormed (3, [[0, 1, 2]], [[0, 1, 2]], [[0, 1, 2]], 3) ∧
    maximumAgreementSubtreeThreeTreesDec
      (bitEncode (3, [[0, 1, 2]], [[0, 1, 2]], [[0, 1, 2]], 3)) = false := by
  have hroot : ¬ IsHierarchy (Finset.univ : Finset (Fin 3)) (clusters 3 [[0, 1, 2]]) := by
    unfold IsHierarchy; decide
  have hw : ¬ WellFormed (3, [[0, 1, 2]], [[0, 1, 2]], [[0, 1, 2]], 3) := fun h => hroot h.2.1
  exact ⟨hw, by simp [maximumAgreementSubtreeThreeTreesDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a leaf `5` out of range. -/
example : ¬ WellFormed (3, t01 ++ [[5]], t01, t01, 1) := by
  have h5 : ¬ ∀ T ∈ [t01 ++ [[5]], t01, t01], ∀ c ∈ T, ∀ x ∈ c, x < 3 := by decide
  exact fun h => h5 h.1

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumAgreementSubtreeThreeTreesDec [true] = false := by
  have h : bitDecode (α := MaximumAgreementSubtreeThreeTreesInstance) [true] = none := rfl
  simp [maximumAgreementSubtreeThreeTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees
