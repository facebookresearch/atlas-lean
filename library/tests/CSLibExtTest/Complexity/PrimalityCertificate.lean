/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PrimalityCertificate
meta import CSLibExt.Complexity.PrimalityCertificate
import Mathlib.Tactic.NormNum.Prime

/-! # Checks of primality certificates -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.PolynomialEncoding

-- `2` needs no line; `3 = 2 + 1` and `7 = 2 * 3 + 1` have the bases `2` and `3`.
#guard primalityCheck [] 2
#guard primalityCheck [(2, [2])] 3
#guard primalityCheck [(3, [2, 3]), (2, [2])] 7
#guard primalityCheck [(5, [2, 2, 2, 2, 2, 3]), (2, [2])] 97

-- The factor `3` has no line, the base `2` has order `3` modulo `7`, and `6` is not certified.
#guard !primalityCheck [(3, [2, 3])] 7
#guard !primalityCheck [(2, [2, 3]), (2, [2])] 7
#guard !primalityCheck [(3, [6])] 7

-- A line for another number does not help, and one wrong line spoils the certificate.
#guard !primalityCheck [(2, [2])] 7
#guard !primalityCheck [(3, [2, 3]), (2, [2]), (1, [2, 2])] 7

-- The base `2` passes Fermat's test for the composite number `561 = 2 ^ 4 * 5 * 7 + 1`.
#guard 2 ^ 560 % 561 = 1
#guard !primalityCheck [(2, [2, 2, 2, 2, 5, 7]), (2, [2, 2]), (3, [2, 3]), (2, [2])] 561

-- Degenerate numbers: the line `(a, [0])` has number `1`, and no line has number `0`.
#guard !primalityCheck [] 0
#guard !primalityCheck [(1, [0])] 1

example (c : List (ℕ × List ℕ)) : primalityCheck c 91 = false :=
  Bool.eq_false_iff.2 fun h => absurd (prime_of_primalityCheck h) (by norm_num)

example : ∃ c, primalityCheck c 65537 = true ∧ (bitEncode c).length ≤ 17 * Nat.size 65537 ^ 2 :=
  exists_primalityCheck (by norm_num)

example : IsPolyTime fun p : List (ℕ × List ℕ) × ℕ => primalityCheck p.1 p.2 :=
  (polyRaw_primalityCheck PolyRaw.fst PolyRaw.snd).isPolyTime
