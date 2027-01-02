/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExplicitGameVerifier.BitInput
import MathlibExt.GameTheory.ExplicitGameVerifier.OperationCount
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Exact regressions for shared opponent probabilities and the binary verifier. -/

namespace MathlibExtTest.GameTheory.SharedEquilibriumVerifier

open MathlibExt.GameTheory.ExplicitGame
open MetaMathlibExt.BitstringEncoding

private def radix : Fin 2 → ℕ := ![2, 3]

private def weights (i : Fin 2) (a : Fin (radix i)) : ℚ :=
  if i.val = 0 then (if a.val = 0 then 1 / 4 else 3 / 4)
  else if a.val = 0 then 1 / 2 else if a.val = 1 then 1 / 3 else 1 / 6

-- Asymmetric radices and factors distinguish lexicographic order, a lost
-- prefix factor, and accidental reuse of one child's mass for its sibling.
example : (prefixMass radix weights 1).map Prod.snd =
    [1 / 8, 1 / 12, 1 / 24, 3 / 8, 1 / 4, 1 / 8] := by
  decide +kernel

example : prefixMultiplications radix = 8 ∧
    (prefixMass radix weights 1).length = 6 := by
  decide +kernel

example : (profileIndex radix (fun i => ⟨if i.val = 0 then 1 else 0, by
    fin_cases i <;> decide⟩)).val = 3 := by
  decide +kernel

private def payoffFields : List (Bool × ℕ × ℕ) :=
  [(false, 0, 1), (true, 9, 1), (false, 0, 1),
    (false, 2, 1), (true, 20, 1), (false, 0, 1),
    (false, 0, 1), (true, 1, 1), (false, 0, 1),
    (false, 4, 1), (false, 5, 1), (false, 6, 1)]

private def probabilityFields : List (Bool × ℕ × ℕ) :=
  [(false, 1, 1), (false, 0, 1), (false, 1, 2), (false, 0, 1), (false, 1, 2)]

private def packet (tol : List (Bool × ℕ × ℕ)) : VerificationPacket :=
  ([2, 3], payoffFields, probabilityFields, tol)

-- The currently unplayed row is worth exactly one. Ordinary epsilon-Nash
-- accepts at that boundary, not below it. Checking support alone fails here.
example : verifyBits (bitEncode (packet [(false, 1, 1)])) = true ∧
    verifyBits (bitEncode (packet [(false, 9, 10)])) = false ∧
    verifyBits (bitEncode (packet [])) = false := by
  decide +kernel

-- An actual exact equilibrium: the first player plays row 1, the second
-- plays column 2; the first player's unused row ties at that column.
example : verifyBits (bitEncode (⟨[2, 3], payoffFields,
    [(false, 0, 1), (false, 1, 1), (false, 0, 1), (false, 0, 1), (false, 1, 1)], []⟩ :
    VerificationPacket)) = true := by
  decide +kernel

private def singletonPayoffs : List (Bool × ℕ × ℕ) := [(true, 6, 1)]

private def singletonPacket (table tol : List (Bool × ℕ × ℕ)) : VerificationPacket :=
  ([1], table, [(false, 1, 1)], tol)

-- The valid singleton is an exact equilibrium. Each malformed variant
-- changes just one field, so rejection requires that field's validation.
example : verifyBits (bitEncode (singletonPacket singletonPayoffs [(false, 1, 0)])) = false ∧
    verifyBits (bitEncode (singletonPacket [] [])) = false := by
  decide +kernel

example : verifyBits (bitEncode (([1], [(false, 0, 1)], [(false, 1, 2)], []) :
    VerificationPacket)) = false := by
  decide +kernel

-- Singleton action sets remain legal: the radix ≥ 2 hypothesis is only
-- for the sharper arithmetic count, not for correctness or decoding.
example : verifyBits (bitEncode (singletonPacket singletonPayoffs [])) = true := by
  decide +kernel

end MathlibExtTest.GameTheory.SharedEquilibriumVerifier
