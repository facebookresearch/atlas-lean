/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests

/-!
# Testing compositional checks on decoded data
-/

namespace CSLibExtTest.Computability.Complexity.PolynomialEncoding.DecodedTests

open Cslib.Complexity.PolynomialEncoding.Decoded
open MetaMathlibExt BitstringEncoding _root_.Computability ComplexityTheory

private abbrev Input := List ℕ × ℕ

-- A missing entry contributes the default. The sum counts the selected entry twice.
example : Reads (fun x : Input => ((x.1.getD x.2 7) :: x.1).sum + 1) :=
  ((source.left.getD source.right 7).cons source.left).total.add (fixed 1)

example : Reads (fun x : Input × ℕ => x.1.1.getD x.1.2 0) := by
  have h : Reads (fun y : Input => y.1.getD y.2 0) := source.left.getD source.right 0
  exact source.left.comp h

-- Nested universal and existential tests can use both the current value and the input.
example : Tests (fun x : Input => x.1.length = x.2 ∧
    ∀ a ∈ x.1, a < x.1.length → ∃ b ∈ x.1, a ≤ b ∧ ¬ x.2 < b) := by
  refine (source.left.lenEq source.right).both (source.left.all ?_)
  refine (source.right.ltLen source.left.left).imp (source.left.left.ex ?_)
  exact (source.left.right.le source.right).both (source.left.left.right.lt source.right).neg

-- The pair rule must work with raw fields, not only canonical encodings.
example : ∃ g : List Bool → Bool, IsPolyTime g ∧ ∀ a b : List Bool,
    g (delimit a ++ b) = true ↔ decodeNat a = decodeNat b := by
  have h : Tests (fun x : ℕ × ℕ => x.1 = x.2) := source.left.eq source.right
  obtain ⟨g, hg, he⟩ := h.pair
  exact ⟨g, hg, fun a b => he (a := decodeNat a) (y := decodeNat b) rfl rfl⟩

end CSLibExtTest.Computability.Complexity.PolynomialEncoding.DecodedTests
