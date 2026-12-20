/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GenLeonardoEqLeonardoPKOne

open MetaMathlibExt MathlibExt.NumberTheory.LeonardoPWanted

-- Both computations are independent of the comparison theorem.
example : genLeonardo (3 : ℤ) 2 = 5 := by
  norm_num [genLeonardo_two]

example : leonardoPK 1 3 2 = 5 := by
  calc
    _ = leonardoPK 1 3 (1 + 0) + leonardoPK 1 3 0 + 3 := leonardoPK_recurrence 1 3 0
    _ = _ := by
      norm_num only [Nat.add_zero, leonardoPK_of_le 1 3 1 le_rfl,
        leonardoPK_of_le 1 3 0 (Nat.zero_le 1)]

-- Client: the comparison also works for k = 0.
example : genLeonardo (0 : ℤ) 4 = leonardoPK 1 0 4 :=
  genLeonardo_eq_leonardoPK_one 0 4
