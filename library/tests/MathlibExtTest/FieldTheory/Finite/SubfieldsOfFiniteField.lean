/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.SubfieldsOfFiniteField

/-!
# Tests for the subfields of a finite field

The field with `16` elements has exactly one subfield with `4` elements, and every subfield of it
has `2`, `4` or `16` elements.
-/

namespace MathlibExtTest.FieldTheory.Finite.SubfieldsOfFiniteField

open MetaMathlibExt

private theorem card_galoisField_two_four : Nat.card (GaloisField 2 4) = 2 ^ 4 :=
  GaloisField.card 2 4 (by norm_num)

example : ∃! K : Subfield (GaloisField 2 4), Nat.card K = 2 ^ 2 :=
  (subfield_card_eq_prime_pow_dvd_and_existsUnique 2 4 (by norm_num) _
    card_galoisField_two_four).2 2 (by norm_num) (by norm_num)

example (K : Subfield (GaloisField 2 4)) : ∃ d, 0 < d ∧ d ∣ 4 ∧ Nat.card K = 2 ^ d :=
  (subfield_card_eq_prime_pow_dvd_and_existsUnique 2 4 (by norm_num) _
    card_galoisField_two_four).1 K

end MathlibExtTest.FieldTheory.Finite.SubfieldsOfFiniteField
