/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnsignedInspectionInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (q : ℕ → ℝ) (out : ∀ i,2 < i → q i=0)
    (a : q 0=1/2) (b : q 1=1/4) (c : q 2=1/4) :
    let tail := fun (p : ℕ → ℝ) j => ∑ t∈range 3,p (j+2*t)
    let count := fun j : ℕ => if j=0 then (1:ℝ) else 2
    let Z := fun p => ∑ j∈range 3,count j*tail p j
    ∀ p : ℕ → ℝ, ((∀ i,0≤p i) ∧ (∀ i,2 < i → p i=0) ∧ (∑ i∈range 3,p i)=1 ∧
      0<Z p ∧ ∀ j,count j*tail p j/Z p=q j) → p 0=3/5 := by
  intro tail count Z p hp
  have h := (unsigned_inspection_inverse 2 q out (by norm_num [sum_range_succ,a,b,c])).2.2 p hp 0
  norm_num [sum_range_succ,a,b,c,out 3 (by decide),out 4 (by decide)] at h; exact h
