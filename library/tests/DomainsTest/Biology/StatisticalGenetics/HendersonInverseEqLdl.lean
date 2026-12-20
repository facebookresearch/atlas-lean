/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.HendersonInverseEqLdl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of Henderson's relationship-matrix factorization

An eight-animal pedigree exercises founders, each single-parent case, two-parent cases and
nonzero inbreeding corrections.
-/

namespace DomainsTest.Biology.StatisticalGenetics.HendersonInverseEqLdl

open WantedExt.Biology.StatisticalGenetics.HendersonInverseWanted Matrix

private def pedigree : Pedigree 8 where
  sire := ![none, none, some 0, some 0, some 2, some 4, none, some 4]
  dam := ![none, none, some 1, some 1, some 3, none, some 4, some 2]
  sire_lt := by decide
  dam_lt := by decide
  sire_ne_dam := by decide

private noncomputable def relationship : Matrix (Fin 8) (Fin 8) ℝ :=
  ![![1, 0, 1/2, 1/2, 1/2, 1/4, 1/4, 1/2],
    ![0, 1, 1/2, 1/2, 1/2, 1/4, 1/4, 1/2],
    ![1/2, 1/2, 1, 1/2, 3/4, 3/8, 3/8, 7/8],
    ![1/2, 1/2, 1/2, 1, 3/4, 3/8, 3/8, 5/8],
    ![1/2, 1/2, 3/4, 3/4, 5/4, 5/8, 5/8, 1],
    ![1/4, 1/4, 3/8, 3/8, 5/8, 1, 5/16, 1/2],
    ![1/4, 1/4, 3/8, 3/8, 5/8, 5/16, 1, 1/2],
    ![1/2, 1/2, 7/8, 5/8, 1, 1/2, 1/2, 11/8]]

private theorem tabular : pedigree.IsTabular relationship := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    change relationship j i = relationship i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro j
    fin_cases j <;> norm_num [relationship, Pedigree.inbreeding, pedigree]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [relationship, Pedigree.parentEntry, pedigree] at *

example : pedigree.mendelianVar relationship =
    ![1, 1, 1/2, 1/2, 1/2, 11/16, 11/16, 7/16] := by
  funext i
  fin_cases i <;>
    norm_num [Pedigree.mendelianVar, Pedigree.inbreeding, pedigree, relationship]

example : ∀ i, 0 < pedigree.mendelianVar relationship i :=
  (Domains.Biology.StatisticalGenetics.HendersonInverseEqLdl.eq_ldl_of_isTabular pedigree
    relationship tabular).1

example : relationship = (1 - pedigree.parentMatrix)⁻¹ *
    diagonal (pedigree.mendelianVar relationship) * ((1 - pedigree.parentMatrix)⁻¹)ᵀ :=
  (Domains.Biology.StatisticalGenetics.HendersonInverseEqLdl.eq_ldl_of_isTabular pedigree
    relationship tabular).2

end DomainsTest.Biology.StatisticalGenetics.HendersonInverseEqLdl
