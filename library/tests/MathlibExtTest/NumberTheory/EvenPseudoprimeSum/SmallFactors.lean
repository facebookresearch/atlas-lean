/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.SmallFactors

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset

example (h : MathlibExt.NumberTheory.IsEvenPseudoprime (2 * 107663)) :
    (∑ m ∈ ({107663} : Finset ℕ), 1 / (2 * (m : ℝ))) < 27 / 100000 := by
  apply Small.reciprocal _ (by simpa)
  intro m hm p hp
  obtain rfl := mem_singleton.mp hm
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  rw [show (107663 : ℕ) = 23 * 31 * 151 by decide] at hdiv
  have hpr := Nat.prime_of_mem_primeFactors hp
  rcases hpr.dvd_mul.mp hdiv with hsmall | hlast
  · exact (Nat.le_of_dvd (by decide) hsmall).trans_lt (by decide)
  exact (Nat.le_of_dvd (by decide) hlast).trans_lt (by decide)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
