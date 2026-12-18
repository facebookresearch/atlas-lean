/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.BinaryTrinomialAlphabet
import Mathlib.Tactic

open Polynomial MathlibExt.Combinatorics.Coding

namespace MathlibExtTest.Combinatorics.Coding.BinaryTrinomialAlphabet

-- The first lift beyond Φ₃ gives a six-bit alphabet, not just a polynomial with no roots.
example : let f := (X ^ 6 + X ^ 3 + 1 : (ZMod 2)[X])
    Irreducible f ∧ IsField (AdjoinRoot f) ∧ CharP (AdjoinRoot f) 2 ∧
      Nat.card (AdjoinRoot f) = 64 :=
  ⟨irreducible_binary_trinomial 1, binary_trinomial_field_card 1⟩

-- Squaring the small irreducible trinomial instead produces a reducible degree-four
-- polynomial: the result would fail if the middle exponent were allowed to be arbitrary.
example : ¬ Irreducible (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) := by
  let f := (X ^ 2 + X + 1 : (ZMod 2)[X])
  have hf : ¬ IsUnit f := by simpa [f] using (irreducible_binary_trinomial 0).not_isUnit
  have hsq : f * f = X ^ 4 + X ^ 2 + 1 := by
    rw [← sq]
    change (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 = _
    rw [add_pow_char _ _ 2, add_pow_char _ _ 2]
    ring
  exact fun h ↦ (h.isUnit_or_isUnit hsq.symm).elim hf hf

end MathlibExtTest.Combinatorics.Coding.BinaryTrinomialAlphabet
