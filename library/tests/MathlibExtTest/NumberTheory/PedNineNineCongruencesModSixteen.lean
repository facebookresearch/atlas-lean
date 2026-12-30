/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedNineNineCongruencesModSixteen

/-!
# Tests for the congruences modulo 16 for `ped_{9,9}`

Each part of `MetaMathlibExt.pedNineNine_congruences_mod_sixteen`, specialised to small values of
`α`, `β` and `γ` with the arithmetic progressions written out explicitly.
-/

open MetaMathlibExt PowerSeries

/-- Both parts of (49) with `α = 0`. -/
example (n : ℕ) :
    pedNineNine (2916 * n + 1579) ≡ 0 [ZMOD 16] ∧ pedNineNine (324 * n + 175) ≡ 0 [ZMOD 16] := by
  have h := pedNineNine_congruences_mod_sixteen 0 0 0 n
  exact ⟨by convert h.1 using 2, by convert h.2.1 using 2⟩

/-- Part (50) with `α = 0`. -/
example (n : ℕ) : pedNineNine (2916 * n + 850) ≡ pedNineNine (324 * n + 94) [ZMOD 16] := by
  have h := (pedNineNine_congruences_mod_sixteen 0 0 0 n).2.2.1
  convert h using 2

/-- Both parts of (51) with `α = 0`. -/
example (n : ℕ) :
    pedNineNine (486 * n + 445) ≡ 0 [ZMOD 16] ∧ pedNineNine (54 * n + 49) ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_congruences_mod_sixteen 0 0 0 n).2.2.2
  exact ⟨by convert h.1 using 2, by convert h.2.1 using 2⟩

/-- Both parts of (52) with `α = 0`. -/
example (n : ℕ) :
    pedNineNine (1458 * n + 1336) ≡ 0 [ZMOD 16] ∧ pedNineNine (162 * n + 148) ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_congruences_mod_sixteen 0 0 0 n).2.2.2.2.2
  exact ⟨by convert h.1 using 2, by convert h.2.1 using 2⟩

/-- Part (53) with `α = 0` and `β = 1`. -/
example (n : ℕ) :
    pedNineNine (8100 * n + 2362) ≡ coeff n (8 * qEulerProduct 1 ^ 7) [ZMOD 16] := by
  have h := (pedNineNine_congruences_mod_sixteen 0 1 0 n).2.2.2.2.2.2.2.1
  convert h using 2

/-- Part (54) with `α = β = 0` and `i = 2`. -/
example (n : ℕ) : pedNineNine (1620 * (5 * n + 2) + 742) ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_congruences_mod_sixteen 0 0 0 n).2.2.2.2.2.2.2.2.1 2 (by decide)
  convert h using 2

/-- Part (55) with `α = 0` and `γ = 1`. -/
example (n : ℕ) :
    pedNineNine (5292 * n + 1102) ≡ coeff n (8 * qEulerProduct 1 ^ 5) [ZMOD 16] := by
  have h := (pedNineNine_congruences_mod_sixteen 0 0 1 n).2.2.2.2.2.2.2.2.2.1
  convert h using 2

/-- Part (56) with `α = γ = 0` and `j = 3`. -/
example (n : ℕ) : pedNineNine (756 * (7 * n + 3) + 346) ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_congruences_mod_sixteen 0 0 0 n).2.2.2.2.2.2.2.2.2.2 3 (by decide)
  convert h using 2
