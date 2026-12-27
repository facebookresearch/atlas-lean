/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourthRootOfTwoPrimeIdealFibersAtSevenAndSeventyThree

open MetaMathlibExt Polynomial Ideal

example :
    let f : ℤ[X] := X ^ 4 - 2
    let t := AdjoinRoot.root f
    Nat.card (AdjoinRoot f ⧸ span {(7 : AdjoinRoot f), t ^ 2 + 4}) = 49 :=
  (fourth_root_of_two_prime_ideal_fibers_at_seven_and_seventy_three.1.1 2).2
