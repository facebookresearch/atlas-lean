/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PlasmaAllelicFraction
import Mathlib.Tactic.NormNum

/-!
# Tests for the expected maternal-plasma allelic fraction
-/

namespace DomainsTest.Biology.StatisticalGenetics.PlasmaAllelicFraction

open Domains.Biology.StatisticalGenetics.PlasmaAllelicFraction
open MaternalInheritanceState

-- A trisomic state has three fetal copies of the locus and a euploid state two.
example : fetalCopies twoHomologOne = 3 ∧ fetalCopies homologOne = 2 := by norm_num

-- The single-parental-homolog state `H₁₁` carries two maternally inherited copies of homolog I,
-- and the both-parental-homologs state `H₁₂` one.
example : homologOneCopies twoHomologOne = 2 ∧ homologOneCopies bothHomologs = 1 := by
  norm_num

-- At a fetal fraction of one tenth the trisomic single-parental-homolog states are furthest from
-- one half, the euploid states about half as far, and the both-parental-homologs state exactly
-- one half.
example : plasmaHomologOneFraction twoHomologOne (1 / 10) = 23 / 42 ∧
    plasmaHomologOneFraction homologOne (1 / 10) = 21 / 40 ∧
    plasmaHomologOneFraction bothHomologs (1 / 10) = 1 / 2 ∧
    plasmaHomologOneFraction homologTwo (1 / 10) = 19 / 40 ∧
    plasmaHomologOneFraction twoHomologTwo (1 / 10) = 19 / 42 := by
  norm_num [plasmaHomologOneFraction_def]

-- The closed forms of the theorem at that fetal fraction.
example : (1 : ℝ) / 2 + (1 / 10) / (2 + 1 / 10) = 23 / 42 ∧
    (1 : ℝ) / 2 + (1 / 10) / 4 = 21 / 40 := by norm_num

-- A vanishing fetal fraction leaves every state at one half.
example (t : MaternalInheritanceState) : plasmaHomologOneFraction t 0 = 1 / 2 := by
  cases t <;> norm_num [plasmaHomologOneFraction_def]

end DomainsTest.Biology.StatisticalGenetics.PlasmaAllelicFraction
