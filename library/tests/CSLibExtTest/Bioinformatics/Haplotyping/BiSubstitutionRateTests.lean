/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Haplotyping.BiSubstitutionRate
import Mathlib.Tactic.NormNum

/-! # Bi-substitution rates for one read with a gap -/

namespace Cslib.Bioinformatics.Haplotyping.BiSubstitutionRateTests

open scoped unitInterval

private def fragment : ReadData 1 3 where
  allele _ j := if j = 1 then none else some (decide (j = 0))
  err _ _ := 0
  err_nonneg _ _ := le_rfl
  err_lt_one _ _ := zero_lt_one
  covers _ := ⟨0, by decide⟩

private def hap : Fin 3 → Bool := fun _ => false
private def origin : Fin 1 → Bool := fun _ => false

-- The two orientations tie. The sole observed call at site zero is wrong.
example : ∃ g, g ≠ hap ∧ fragment.profiledMEC g < fragment.profiledMEC hap := by
  have hrate : 1 / 2 < (fragment.siteErrors hap origin 0 : ℝ) / (fragment.observedReads 0).card := by
    rw [show fragment.siteErrors hap origin 0 = 1 by decide,
      show (fragment.observedReads 0).card = 1 by decide]
    norm_num
  obtain ⟨g, _, hne, hlt⟩ :=
    (fragment.biSubstitutionRate_mecFailure (by decide) hap origin 0).1 (by decide) 0 hrate
  exact ⟨g, hne, hlt⟩

-- The gap contributes a factor of one. At both observed sites the only safe count is zero.
example (p : I) : (fragment.errorLaw p).real {e | ∀ j,
    ((fragment.withErrors hap origin e).siteErrors hap origin j : ℝ) /
      (fragment.observedReads j).card ≤ 1 / 2} = (1 - (p : ℝ)) ^ 2 := by
  rw [(fragment.biSubstitutionRate_mecFailure (by decide) hap origin p).2]
  have h₀ : (fragment.observedReads 0).card = 1 := by decide
  have h₁ : (fragment.observedReads 1).card = 0 := by decide
  have h₂ : (fragment.observedReads 2).card = 1 := by decide
  norm_num [Fin.prod_univ_three, h₀, h₁, h₂, sq]

end Cslib.Bioinformatics.Haplotyping.BiSubstitutionRateTests
