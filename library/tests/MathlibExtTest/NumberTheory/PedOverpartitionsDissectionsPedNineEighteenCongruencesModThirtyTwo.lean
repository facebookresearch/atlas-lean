/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedOverpartitionsDissectionsPedNineEighteenCongruencesModThirtyTwo

/-!
# Tests for the congruences modulo 32 for `ped_{9,18}`

Each of the eight parts of `MetaMathlibExt.pedNineEighteen_congruences_mod_thirtyTwo`, specialised
to small values of `α` and `β` with the arithmetic progressions written out explicitly.
-/

open MetaMathlibExt PowerSeries

/-- Part (94) with `α = 0`. -/
example (n : ℕ) : pedNineEighteen (729 * n + 61) ≡ pedNineEighteen (81 * n + 7) [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 0 n).1
  convert h using 2

/-- Part (94) with `α = 1`. -/
example (n : ℕ) :
    pedNineEighteen (59049 * n + 4921) ≡ pedNineEighteen (6561 * n + 547) [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 1 0 n).1
  convert h using 2

/-- Part (95) with `α = β = 0`. -/
example (n : ℕ) :
    pedNineEighteen (54 * n + 16) ≡ coeff n (16 * qEulerProduct 1 ^ 7) [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 0 n).2.1
  convert h using 2

/-- Part (95) with `α = 0` and `β = 1`. -/
example (n : ℕ) :
    pedNineEighteen (1350 * n + 394) ≡ coeff n (16 * qEulerProduct 1 ^ 7) [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 1 n).2.1
  convert h using 2

/-- Part (96) with `α = β = 0` and `i = 3`. -/
example (n : ℕ) : pedNineEighteen (270 * (5 * n + 3) + 124) ≡ 0 [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 0 n).2.2.1 3 (by decide)
  convert h using 2

/-- Part (97) with `α = β = 0`. -/
example (n : ℕ) :
    pedNineEighteen (54 * n + 43) ≡
      coeff n (16 * qEulerProduct 1 * qEulerProduct 6 ^ 3) [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 0 n).2.2.2.1
  convert h using 2

/-- Part (98) with `α = β = 0` and `j = 4`. -/
example (n : ℕ) : pedNineEighteen (270 * (5 * n + 4) + 259) ≡ 0 [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 0 n).2.2.2.2.1 4 (by decide)
  convert h using 2

/-- Part (99) with `α = 0` and with `α = 1`. -/
example (n : ℕ) :
    pedNineEighteen (54 * n + 52) ≡ 0 [ZMOD 32] ∧
      pedNineEighteen (4374 * n + 4192) ≡ 0 [ZMOD 32] := by
  constructor
  · have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 0 n).2.2.2.2.2.1
    convert h using 2
  · have h := (pedNineEighteen_congruences_mod_thirtyTwo 1 0 n).2.2.2.2.2.1
    convert h using 2

/-- Part (100) with `α = β = 0`. -/
example (n : ℕ) :
    pedNineEighteen (54 * n + 25) ≡
      coeff n (16 * qEulerProduct 2 * qEulerProduct 3 ^ 3) [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 0 n).2.2.2.2.2.2.1
  convert h using 2

/-- Part (101) with `α = β = 0` and `k = 0`. -/
example (n : ℕ) : pedNineEighteen (270 * (5 * n) + 79) ≡ 0 [ZMOD 32] := by
  have h := (pedNineEighteen_congruences_mod_thirtyTwo 0 0 n).2.2.2.2.2.2.2 0 (by decide)
  convert h using 2
