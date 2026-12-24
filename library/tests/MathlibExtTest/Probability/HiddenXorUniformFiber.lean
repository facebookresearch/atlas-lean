/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenXorUniformFiber
import Mathlib.Tactic

/-! # Uniform XOR observations under a hidden sample count

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.5(2), p. 75. Vadhan’s exercise asks for a lower bound on binary pairwise independent families. The cube-density classification for a hidden number of draws is local. -/

namespace HiddenXorUniformFiberTest
open MathlibExt.Probability.HiddenXorUniformFiber BooleanCube

example : candidate (n := 2) (1/2) {{0},{1}} (fun _ ↦ true)=0 := by
  norm_num [candidate,cubeChi,cubeVal,Finset.sum_insert]

end HiddenXorUniformFiberTest
