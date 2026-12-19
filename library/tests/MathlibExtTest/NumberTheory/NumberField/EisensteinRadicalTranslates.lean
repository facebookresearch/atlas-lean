/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.EisensteinRadicalTranslates

open Polynomial Ideal

example : ¬((X + C (10 : ℤ)) ^ (3 ^ (1 : ℕ)) - C 10).IsEisensteinAt (span {(3 : ℤ)}) := by
  intro h
  exact ((eisenstein_radical_translate_iff Nat.prime_three 0 10 10 (by decide)).mp h).2
    (by decide +kernel)

#print axioms eisenstein_radical_translate_iff
