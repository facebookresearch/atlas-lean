/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NewformDimensionsAtMixedPowersOfTwoAndThree

import Mathlib

open Finset

example (r : ℕ) :
    (∑ i ∈ range (2 * r + 1 + 1), (Nat.totient (3 ^ min i (2 * r + 1 - i)) : ℚ)) =
      2 * (3 : ℚ) ^ r :=
  (MetaMathlibExt.newform_dimensions_at_mixed_powers_of_two_and_three.1 3 (by decide) r).2
