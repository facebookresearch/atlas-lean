/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherHarmonicDenPowers

open MathlibExt.NumberTheory

example : multiplicity 2 (higherHarmonic 10 2).den = 6 :=
  multiplicity_two_den_reciprocal_squares 10 (by decide)

#print axioms multiplicity_den_higherHarmonic
#print axioms prime_dvd_harmonic_den_of_lt_double
#print axioms multiplicity_two_den_reciprocal_squares
