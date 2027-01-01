/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MergedFisherProfileInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (A B U V : ℝ) (pA : 0 < A) (pB : 0 < B) (pU : -1 < U) (UV : U < V) :
    let f := fun t : ℝ => (A*U)^2/(A*(1+t*U))+(B*V)^2/(B*(1+t*V))-
      (A*U+B*V)^2/(A*(1+t*U)+B*(1+t*V))
    f 0=1/6 → f (1/3)=108/665 → f (2/3)=27/160 → f 1=4/21 →
      A=1/4 ∧ B=1/2 ∧ U= -1/2 ∧ V=1/2 := by
  intro f h i j k
  have z := merged_fisher_profile_inverse A B U V (1/4) (1/2) (-1/2) (1/2)
    pA pB (by norm_num) (by norm_num) pU (by norm_num) UV (by norm_num)
  apply z.mp; intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> change f _=_ <;> norm_num [h,i,j,k]
