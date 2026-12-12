/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConstantRunSplitRegret
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I J : Type*} [Fintype I] [Fintype J] (a : I → ℝ) (b : J → ℝ) (p : I → ℝ)
    (q : J → ℝ) (hp : ∀ i,0≤p i) (hq : ∀ j,0≤q j) (l : 0<∑ i,p i) (r : 0<∑ j,q j)
    (z m : ℝ) (hm : 0<m) (neq : (∑ i,p i*(a i-z))≠0) :
    let u := fun t => z+(∑ i,p i*(a i-z))/((∑ i,p i)+t*m)
    let v := fun t => z+(∑ j,q j*(b j-z))/((∑ j,q j)+(1-t)*m)
    let B := fun t => (∑ i,p i*(a i-u t)^2)+t*m*(z-u t)^2+
      (∑ j,q j*(b j-v t)^2)+(1-t)*m*(z-v t)^2
    min (B 0) (B 1)<B (1/2) := by
  intro u v B; have h := (constant_run_split_regret a b p q hp hq l r z m hm).2.2 (1/2)
    ⟨by norm_num,by norm_num⟩
  exact h.1.lt_of_ne (fun e => neq ((h.2.mp e.symm).1))
