/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConjugationAndFrobeniusNineteenOnTheQuintic

open MetaMathlibExt Polynomial

example : let f := (X^5-4*X-1:ℤ[X]).map (Int.castRingHom ℚ)
    Fintype.card (f.rootSet ℝ)=3 :=
  complex_conjugation_and_frobenius_at_nineteen_on_the_quintic_x_five_minus_four_x_minus_one.2.1
