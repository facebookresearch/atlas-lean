/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionSeven
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

open MetaMathlibExt PowerSeries

-- The empty overpartition survives even when every positive part is forbidden.
example : coeff 0 (Nat.Partition.genFun (fun i _ => if 1 ∣ i then (0 : ℤ) else 2)) = 1 := by
  rw [coeff_genFun_regularOverpartition, regularOverpartitionCount_zero, Nat.cast_one]

-- The zero fibre of the two-square map consists only of the origin.
example : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (0 : ℤ)} = 1 := by
  have h := coeff_squareThetaSeries_sq 0
  rw [Nat.cast_zero, coeff_zero_eq_constantCoeff_apply, map_pow,
    ← coeff_zero_eq_constantCoeff_apply, coeff_squareThetaSeries_small.1, one_pow] at h
  exact_mod_cast h.symm

example : Nat.ModEq 7 (regularOverpartitionCount 7 4) 0 :=
  (regularOverpartition_seven_ramanujan_congruences 0).1

-- Largest admissible offset for each bounded family.
example (n : ℕ) : Nat.ModEq 7 (regularOverpartitionCount 7 (64 * n + 36)) 0 :=
  (regularOverpartition_seven_ramanujan_congruences n).2.1 36 (by decide) (by decide)

example (n : ℕ) : Nat.ModEq 7 (regularOverpartitionCount 7 (256 * n + 228)) 0 :=
  (regularOverpartition_seven_ramanujan_congruences n).2.2.1 228 (by decide) (by decide)

example (n : ℕ) : Nat.ModEq 7 (regularOverpartitionCount 7 (1024 * n + 996)) 0 :=
  (regularOverpartition_seven_ramanujan_congruences n).2.2.2 996 (by decide) (by decide)
