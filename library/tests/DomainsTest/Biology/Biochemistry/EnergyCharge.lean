/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.EnergyCharge
import Mathlib.Tactic.NormNum

/-!
# Adenylate energy charge checks

Concrete pools: ATP, ADP and AMP at concentrations `2`, `1` and `1` have energy charge `5 / 8`,
which lies between `0` and `1`, and single-nucleotide pools have energy charges `0`, `1 / 2`
and `1`.
-/

namespace DomainsTest.Biology.Biochemistry.EnergyCharge

open Domains.Biology.Biochemistry.EnergyCharge

/-- The pool `(2, 1, 1)` has energy charge `5 / 8`. -/
example : energyCharge 2 1 1 = 5 / 8 := by
  norm_num [energyCharge]

/-- The energy charge of the pool `(2, 1, 1)` lies in `[0, 1]`. -/
example : 0 ≤ energyCharge 2 1 1 ∧ energyCharge 2 1 1 ≤ 1 :=
  ⟨energyCharge_nonneg (by norm_num) (by norm_num) (by norm_num),
    energyCharge_le_one (by norm_num) (by norm_num) (by norm_num)⟩

/-- Pools of AMP, ADP and ATP alone, each at concentration `3`. -/
example : energyCharge 0 0 3 = 0 ∧ energyCharge 0 3 0 = 1 / 2 ∧ energyCharge 3 0 0 = 1 :=
  ⟨energyCharge_amp 3, energyCharge_adp (by norm_num), energyCharge_atp (by norm_num)⟩

end DomainsTest.Biology.Biochemistry.EnergyCharge
