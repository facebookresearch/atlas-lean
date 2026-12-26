/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.GassmannFluidSubstitution
import Mathlib.Tactic.NormNum

/-!
# Checks for Gassmann fluid substitution
-/

open WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted

-- At equal mineral and fluid moduli the ratio formula is singular, but the upper bound is sharp.
example : gassmannKsat 2 6 6 (1 / 3) = 6 := by
  have h := gassmann_poroelastic_fluid_substitution 2 6 6 (1 / 3) 1 2 1
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h.2.1]
  norm_num

-- Zero shear is allowed: axial and lateral stresses agree under unit axial strain.
example : undrainedPrincipalStress 2 6 3 (1 / 3) 0 1 1 =
    undrainedPrincipalStress 2 6 3 (1 / 3) 0 1 0 := by
  obtain ⟨_, _, _, _, _, hμ, _⟩ := gassmann_moduli_and_wave_speeds 2 6 3 (1 / 3) 0 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  simpa [div_eq_zero_iff, sub_eq_zero] using hμ

-- With unit dry shear, the same loading has a stress difference of two.
example :
    let σ := undrainedPrincipalStress 2 6 3 (1 / 3) 1
    σ 1 1 = 6 ∧ σ 1 0 = 4 := by
  obtain ⟨_, _, _, _, _, hμ, hσ, _, hbulk, _⟩ := gassmann_moduli_and_wave_speeds 2 6 3 (1 / 3) 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [hμ, hbulk] at hσ
  norm_num [hσ]
