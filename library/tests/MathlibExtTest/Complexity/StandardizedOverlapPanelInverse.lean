/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StandardizedOverlapPanelInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let E := fun f : ℚ → ℚ => (4*f 0+f 1)/5
    let joint := fun (i j : ℕ) => E fun a => E fun b => E fun c => E fun d =>
      (a+b-2/5)^i*(a+c+d-3/5)^j
    joint 1 1=4/25 ∧ joint 2 1=12/125 ∧ joint 1 2=12/125 ∧
      joint 2 2-joint 2 0*joint 0 2-2*(joint 1 1)^2=4/625 := by
  intro E joint; norm_num [joint,E]

open Real in
example :
    let c : ℝ := 1/3; let u : ℝ := 1/4; let w : ℝ := 1/6; let z : ℝ := 1/72
    let g := 2*c^2/(u*w-c*z); let b := u*sqrt (g*w/u)/c
    g*w/u=4 ∧ g*u/w=9 ∧ c*g=2 ∧ (1-b/sqrt (4+b^2))/2=1/5 := by
  intro c u w z g b; norm_num [c,u,w,z,g,b]
