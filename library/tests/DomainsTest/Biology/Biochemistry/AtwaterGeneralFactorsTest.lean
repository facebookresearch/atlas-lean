/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.AtwaterGeneralFactors
import Mathlib.Tactic.NormNum

/-! # Tests of the Atwater general factors -/

open Domains.Biology.Biochemistry.AtwaterGeneralFactors

-- Mixed portions use separate carbohydrate, fat and protein inputs.
example : energyKcal 2 3 5 = 55 := by norm_num [energyKcal]

example : energyKcal 0 0 0 = 0 := by norm_num [energyKcal]

example : energyKcal 2 3 5 / (2 + 3 + 5) = 11 / 2 := by
  rw [energyKcal_per_gram (by norm_num)]
  norm_num

-- The endpoints need not have all three masses positive.
example : energyKcal 2 0 5 / (2 + 0 + 5) = 4 :=
  (energyKcal_per_gram_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.1.2 rfl

example : energyKcal 0 3 0 / (0 + 3 + 0) = 9 :=
  (energyKcal_per_gram_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2 ⟨rfl, rfl⟩

-- The energy share of fat is not the fat mass fraction.
example : 9 * 3 / energyKcal 2 3 5 = 27 / 55 := by
  rw [(energyKcal_shares (by norm_num [energyKcal])).2]
  norm_num

-- The exchange is allowed at the boundary where all of the source component is removed.
example : energyKcal (2 - 2) (3 + 2) 5 - energyKcal 2 3 5 = 5 * 2 :=
  energyKcal_replace_carb_with_fat (by norm_num)

example : energyKcal 2 (3 + 5) (5 - 5) - energyKcal 2 3 5 = 5 * 5 :=
  energyKcal_replace_protein_with_fat (by norm_num)
