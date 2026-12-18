/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineMembershipNormGap
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (A : Finset (BoolCube n)) (ha : A.Nonempty) {x y z : BoolCube n}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (out : cubeMul (cubeMul x y) z ∉ A) :
    (3/2:ℝ) ≤ ∑ S, |boolFourierCoeff n (fun t => if t ∈ A then 1 else 0) S| :=
  (affine_membership_norm_gap A ha).2 fun h => out (h x hx y hy z hz)
