/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.OverlapPolynomialRecovery
import Mathlib.Algebra.Field.ZMod

/-! # Polynomial recovery with both an incorrect stored value and an absent node -/

namespace Cslib.CodingTheory.OverlapPolynomialRecoveryTests

open ReedSolomon Finset Polynomial

private abbrev F := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def samples : Finset F := {0, 1, 2, 3, 4, 5}
private def query : Finset F := {0, 1, 2, 3, 6, 7}
private def stored : Finset F := {0, 1, 2, 3, 4, 5, 6}
private def value (x : stored) : F := if x.val = 6 then 0 else x.val + 1

-- Six queries for a polynomial of degree below two allow two errors. Exactly two query nodes
-- lie outside the designated samples: the value at 6 is wrong and 7 has no entry.
example (order : Fin 6 ≃ query) (fill : F → F) :
    decodeOverlap order 2 stored value fill = some (X + 1 : F[X]) := by
  apply decodeOverlap_eq_some order (by decide) stored samples (by decide) (by decide)
  · exact (degree_add_le ..).trans_lt (by simp)
  · intro x
    have h6 : ∀ z ∈ samples, z ≠ (6 : F) := by decide
    simp [value, h6 x.val x.property]
  · decide

-- The table does not inadvertently store the missing node or the correct value at 6.
example : (7 : F) ∉ stored ∧ value ⟨6, by decide⟩ ≠ (6 : F) + 1 ∧
    (query \ samples).card = 2 := by decide

end Cslib.CodingTheory.OverlapPolynomialRecoveryTests
