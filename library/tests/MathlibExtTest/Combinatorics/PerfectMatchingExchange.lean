/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.PerfectMatchingExchange
import Mathlib.Data.Fintype.Fin

/-!
# Tests for exchanges of partners in perfect matchings

The three perfect matchings of `Fin 4`, and an exchange from the matching `{0, 1}, {2, 3}` to the
matching `{0, 2}, {1, 3}`.
-/

namespace PerfectMatchingExchangeTest

open Finset WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

/-- The matching with pairs `{0, 1}` and `{2, 3}`. -/
def σ : Pairing (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩

example : Fintype.card (Pairing (Fin 4)) = 3 := by decide

/-- After exchanging the partners of `1` and `2`, the partner of `0` is `2`. -/
example : (σ.conj 1 2).1 0 = 2 ∧ (σ.conj 1 2).1 1 = 3 := by decide

/-- Given one revealed pair, the matching of the other two elements is determined. -/
example : Pairing.Closed σ {2, 3} ∧ #(Pairing.agree σ {2, 3}) = 1 := by
  constructor
  · unfold Pairing.Closed; decide
  · decide

/-- With nothing revealed, each of the three partners of `0` has one matching in three. -/
example : (3 : ℝ) = ((4 : ℝ) - 1) * #((Pairing.agree σ univ).filter fun τ => τ.1 0 = 3) := by
  have h := Pairing.card_agree_eq (Pairing.closed_univ σ) (mem_univ 0) (mem_univ 3)
    (show (3 : Fin 4) ≠ 0 by decide)
  have h1 : #(Pairing.agree σ univ) = 3 := by decide
  rw [h1] at h
  simpa using h

end PerfectMatchingExchangeTest
