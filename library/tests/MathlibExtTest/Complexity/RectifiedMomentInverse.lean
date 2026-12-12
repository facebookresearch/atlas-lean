/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RectifiedMomentInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t s : ℝ) (ts : t < s) (t1 : t < 1) (s2 : s < 2) :
    let x := fun u (j : Bool) => max ((if j then 2 else 1)-u) 0
    let R := fun u => (∑ j,(x u j)^2)/(∑ j,x u j)^2
    R t < R s := by
  have cert := rectified_moment_inverse (fun _ : Bool => (1:ℝ)) (fun j => if j then 2 else 1)
    (by simp) t s ts ⟨true, by simpa using s2⟩
  simpa using cert.2.2.1.mpr ⟨false,true,by simpa using t1,by norm_num⟩
