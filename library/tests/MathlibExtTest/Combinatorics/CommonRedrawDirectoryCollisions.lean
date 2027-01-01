/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CommonRedrawDirectoryCollisions
import Mathlib.Tactic

/-! # Collision-only calibration under a common bucket redraw

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hash tables and collisions, pp. 66–67. Vadhan uses collision counts for static hashing. The unobserved common redraw law and recovery from collision probabilities are derived here. -/

namespace CommonRedrawDirectoryCollisionsTest
open MathlibExt.Combinatorics.CommonRedrawDirectoryCollisions
example (d : Bool → Bool) (h : d false=false) (g : d true=true) :
    collide d (fun _ ↦ 1/2) (1/2) false true=3/8 := by norm_num [collide,Fintype.sum_bool,h,g]
end CommonRedrawDirectoryCollisionsTest
