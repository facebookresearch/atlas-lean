/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.ZMod.FieldIffPrime
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for prime moduli of integer residue fields and domains

`ZMod 7` is a field and `ZMod 6` is not; `ZMod 6` is not an integral domain, `ZMod 1` is not a
field, and `ZMod 13` is an integral domain.
-/

namespace MathlibExtTest.Data.ZMod.FieldIffPrime

open MetaMathlibExt

example : IsField (ZMod 7) :=
  (ZMod.isField_iff_prime_and_isDomain_iff_prime.1 7 (by norm_num)).mpr (by norm_num)

example : ¬ IsField (ZMod 6) := fun h =>
  absurd ((ZMod.isField_iff_prime_and_isDomain_iff_prime.1 6 (by norm_num)).mp h) (by norm_num)

example : ¬ IsDomain (ZMod 6) := fun h =>
  absurd ((ZMod.isField_iff_prime_and_isDomain_iff_prime.2 6 (by norm_num)).mp h) (by norm_num)

example : ¬ IsField (ZMod 1) := fun h =>
  absurd ((ZMod.isField_iff_prime_and_isDomain_iff_prime.1 1 (by norm_num)).mp h) (by norm_num)

example : IsDomain (ZMod 13) :=
  (ZMod.isField_iff_prime_and_isDomain_iff_prime.2 13 (by norm_num)).mpr (by norm_num)

end MathlibExtTest.Data.ZMod.FieldIffPrime
