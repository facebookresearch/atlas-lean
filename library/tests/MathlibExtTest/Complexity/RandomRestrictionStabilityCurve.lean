/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomRestrictionStabilityCurve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (p : ℝ) (hp : 0<p) :
    let wt := fun (z : BoolCube n) => ∏ i,if z i then p else 1-p
    let A := fun z : BoolCube n => univ.filter fun i => z i=true
    (𝔼 x,f x)^2=∑ z,wt z*(𝔼 y : BoolCube n,boolNoiseStab ((p-1)/p)
      (fun x => f (fun i => if i∈A z then x i else y i))) := by
  intro wt A; have eq := (random_restriction_stability_curve f p).2 hp 0
  simpa only [boolNoiseStab_zero,zero_sub,neg_add_eq_sub] using eq
