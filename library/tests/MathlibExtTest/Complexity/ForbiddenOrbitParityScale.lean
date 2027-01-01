/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ForbiddenOrbitParityScale
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example :
    let f := fun x y : ℝ => if x<0 then -sqrt (x*y) else sqrt (x*y)
    let u := f (1/4) (1/9); let v := f (1/18) (1/8); let w := f 0 0
    let g := u+v-w
    g^2=1/16 ∧ (1+w/g)/2=1/2 ∧ (1-v/g)/2=1/3 ∧ (1-u/g)/2=1/6 := by
  intro f u v w g; have U : u=1/6 := by
    norm_num [u,f]
  have V : v=1/12 := by
    norm_num [v,f]
  norm_num [g,U,V,w,f]
