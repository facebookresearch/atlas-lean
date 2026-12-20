/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.IrreducibleAlphabetCount

/-! # Boundary, composite degree, and non-prime alphabet checks -/

open Polynomial Finset

namespace FiniteField.IrreducibleAlphabetCountTests

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable abbrev I (K : Type*) [Field K] (s : ℕ) :=
  Set.ncard {f : K[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = s}

private lemma card_two : Nat.card (ZMod 2) = 2 := Nat.card_eq_fintype_card.trans (ZMod.card 2)

-- At q=s=2 there is one irreducible; the factor of two in the uniform lower bound is sharp.
example : I (ZMod 2) 2 = 1 := by
  have h := monic_irreducible_count_remainder (ZMod 2) 2 (by decide)
  change 2 * I (ZMod 2) 2 + _ ≤ _ ∧ _ ≤ 2 * I (ZMod 2) 2 + _ at h
  norm_num [card_two, sum_range_succ] at h
  omega

-- Proper degree fibers exclude at least two and at most six elements of the 16-element field.
-- Their complement has size divisible by four, forcing exactly three binary quartics.
example : I (ZMod 2) 4 = 3 := by
  have h := monic_irreducible_count_remainder (ZMod 2) 4 (by decide)
  change 4 * I (ZMod 2) 4 + _ ≤ _ ∧ _ ≤ 4 * I (ZMod 2) 4 + _ at h
  norm_num [card_two, sum_range_succ] at h
  omega

-- Both the field order and the polynomial degree are composite in this example.
example : let K := GaloisField 2 2
    669 ≤ I K 6 ∧ I K 6 ≤ 682 := by
  intro K
  have h := monic_irreducible_count_remainder K 6 (by decide)
  have hq : Nat.card K = 4 := GaloisField.card 2 2 (by decide)
  change 6 * I K 6 + _ ≤ _ ∧ _ ≤ 6 * I K 6 + _ at h
  norm_num [hq, sum_range_succ] at h
  omega

-- The uniform estimate is available directly over the non-prime alphabet as well.
example : let K := GaloisField 2 2
    4096 ≤ 2 * (6 * I K 6) ∧ 6 * I K 6 ≤ 4096 := by
  intro K
  have hq : Nat.card K = 4 := GaloisField.card 2 2 (by decide)
  simpa [I, hq] using (monic_irreducible_count_bounds K 6 (by decide)).2

end FiniteField.IrreducibleAlphabetCountTests
