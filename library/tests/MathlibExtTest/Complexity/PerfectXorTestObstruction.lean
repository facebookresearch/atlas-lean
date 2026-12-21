/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PerfectXorTestObstruction

open BooleanCube Finset
open scoped BigOperators

example {R : Type*} [Fintype R] (x y z : R → BoolCube 3) (v : R → Bool)
    (h : ∀ i : Fin 3, (univ.filter (fun r => cubeVal (x r i)*cubeVal (y r i)*cubeVal (z r i) =
      cubeVal (v r))).card = Fintype.card R) :
    (univ.filter fun r => cubeChi 3 univ (x r)*cubeChi 3 univ (y r)*cubeChi 3 univ (z r) =
      cubeVal (v r)).card = Fintype.card R := by
  exact (perfect_xor_test_obstruction x y z v (1/2) h univ (by decide)).1
