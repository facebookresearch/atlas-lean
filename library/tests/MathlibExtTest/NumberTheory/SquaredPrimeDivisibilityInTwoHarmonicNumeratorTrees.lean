/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquaredPrimeDivisibilityInTwoHarmonicNumeratorTrees

import Mathlib

open MetaMathlibExt

example (n : ℕ) (hn : 0 < n) : (169 : ℤ) ∣ (harmonic n).num ↔ n = 12 :=
  ((squared_prime_divisibility_in_two_harmonic_numerator_trees).2 n hn).2
