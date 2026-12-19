/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ContrastingSquareClassesInTheFieldOf125Elements

open Polynomial MetaMathlibExt

example : Irreducible (X^3+X+1 : (ZMod 5)[X]) ∧
    Nat.card (AdjoinRoot (X^3+X+1 : (ZMod 5)[X]))=125 :=
  ⟨contrasting_square_classes_in_the_field_of_125_elements.1,
    contrasting_square_classes_in_the_field_of_125_elements.2.1⟩
