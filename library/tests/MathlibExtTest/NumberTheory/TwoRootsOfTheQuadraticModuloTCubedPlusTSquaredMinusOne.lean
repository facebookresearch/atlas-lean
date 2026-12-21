/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoRootsOfTheQuadraticModuloTCubedPlusTSquaredMinusOne

open Polynomial MetaMathlibExt

example : Irreducible (X^3+X^2-1 : (ZMod 3)[X]) ∧
    Nat.card (AdjoinRoot (X^3+X^2-1 : (ZMod 3)[X]))=27 :=
  ⟨two_roots_of_the_quadratic_modulo_t_cubed_plus_t_squared_minus_one.1,
    two_roots_of_the_quadratic_modulo_t_cubed_plus_t_squared_minus_one.2.1⟩
