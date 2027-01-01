/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.HalfCousins
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of half-cousin kinship at the boundaries and in a half-sibling pedigree -/

open MathlibExt.Biology.StatisticalGenetics.Kinship

namespace MathlibExtTest.HalfCousins

example (f : unitInterval) : halfCousinKinship none f = 0 := rfl

example : halfCousinKinship (some 0) 1 = 1 := by norm_num [halfCousinKinship]

example : halfCousinKinship (some 3) 0 = halfCousinKinship (some 4) 1 :=
  (halfCousinKinship_eq_iff_of_lt (by decide : 3 < 4) unitInterval.zero_mem
    unitInterval.one_mem).mpr ⟨rfl, rfl, rfl⟩

-- Half siblings 3 and 4 have the common mother 0 and unrelated fathers 1 and 2.
private def family : Pedigree 6 where
  parents := ![none, none, none, some ![1, 0], some ![2, 0], some ![3, 4]]
  parents_lt := by
    intro i g h k
    fin_cases i <;> simp at h <;> subst h <;> fin_cases k <;> decide

private noncomputable def assigned (i : Fin 6) : unitInterval :=
  if i = 0 then ⟨1 / 7, by norm_num [unitInterval]⟩ else 0

private theorem halfSibs : family.HalfCousins assigned (assigned 0) 3 4 (some 2) := by
  have h01 : family.kinship 0 1 = 0 := family.kinship_of_lt_of_parents_eq_none (by decide) rfl
  have h02 : family.kinship 0 2 = 0 := family.kinship_of_lt_of_parents_eq_none (by decide) rfl
  have h12 : family.kinship 1 2 = 0 := family.kinship_of_lt_of_parents_eq_none (by decide) rfl
  have h03 : family.HalfCousins assigned (assigned 0) 0 3 (some 1) :=
    .child (g := ![1, 0]) (by decide) rfl 1 (.top rfl) h01 ((family.kinship_comm 1 0).trans h01)
  refine .child (g := ![2, 0]) (by decide) rfl 1 h03.swap ?_ ?_
  · change family.kinship 3 2 = 0
    rw [family.kinship_of_gt_of_parents_eq_some (g := ![1, 0]) (by decide) rfl]
    norm_num [h02, h12]
  · exact (family.kinship_comm 2 0).trans h02

example : family.kinshipWithFounders assigned 3 4 = 1 / 7 :=
  halfSibs.kinship.trans halfCousinKinship_two_fixed

example : family.inbreedingWithFounders assigned 5 = 1 / 7 := by
  exact halfSibs.stationary_child (i := 5) (g := ![3, 4]) rfl (by norm_num [assigned])

example : family.kinshipWithFounders (fun _ => 0) 3 4 = family.geneDropKinship 3 4 := by
  rw [Pedigree.kinshipWithFounders_zero, Pedigree.geneDropKinship_eq_kinship]

end MathlibExtTest.HalfCousins
