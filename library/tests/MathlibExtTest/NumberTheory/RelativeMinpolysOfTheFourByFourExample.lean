/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RelativeMinpolysOfTheFourByFourExample

import Mathlib.Algebra.Field.ZMod

open MetaMathlibExt

example : ∃ s : Set (Fin 4 → ZMod 3), s.ncard = 36 := by
  let primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨_, counts, _⟩ :=
    relative_minimal_polynomials_of_the_vectors_in_conrads_four_by_four_example
      (ZMod 3)
  exact ⟨_, (counts 2 1).trans (by decide)⟩
