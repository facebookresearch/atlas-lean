/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoNonsquaresInTheCubicFieldOf27Elements

open Polynomial MetaMathlibExt

example : Irreducible (X^3-X+1 : (ZMod 3)[X]) ∧
    Nat.card (AdjoinRoot (X^3-X+1 : (ZMod 3)[X]))=27 :=
  ⟨two_nonsquares_in_the_cubic_field_of_27_elements.1,
    two_nonsquares_in_the_cubic_field_of_27_elements.2.1⟩
