/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HarmonicDenominatorPlateau

open MathlibExt.NumberTheory

example : (harmonic 14).den = (harmonic 13).den :=
  harmonic_den_two_mul_prime (by decide : Nat.Prime 7) (by decide)

#print axioms harmonic_den_two_mul_prime
#print axioms exists_harmonic_den_plateau_after
