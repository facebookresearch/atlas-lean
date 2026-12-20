/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianPrimeConductorClassNumbersThroughSeventeen

open NumberField Module MetaMathlibExt

example {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2) {i : K}
    (hi : i ^ 2 = -1) : Nat.card (ClassGroup (orderOfConductor K 11))=6 := by
  have t := gaussian_prime_conductor_class_numbers_through_seventeen hK hi
  exact congrArg (fun l : List ℕ ↦ l[4]!) t
