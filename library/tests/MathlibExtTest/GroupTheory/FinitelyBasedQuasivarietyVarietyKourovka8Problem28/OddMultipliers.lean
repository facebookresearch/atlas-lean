/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.OddMultipliers

open MathlibExt.GroupTheory.QuasivarietyTests

example : IsUnit (fold (2^0) 1) := fold_unit 0 (map_one _)

example : Match (diff (-1) 1) (diff (-3) 1) := by
  have h := (classTest_eq_iff (diff (-1) 1) (diff (-1) 1)).mp (fun _ => rfl)
  exact h.step

example : ¬ Match (diff 2 1) (diff 3 1) := by
  intro h
  exact (by decide : ¬ ((2 : ℤ)^1 ∣ 2 ↔ (2 : ℤ)^1 ∣ 3)) (h.dvd_iff one_ne_zero 1)
