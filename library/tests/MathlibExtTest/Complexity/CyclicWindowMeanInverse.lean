/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CyclicWindowMeanInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun i : ℕ => if Even i then (1/8:ℝ) else 3/8
    let q := fun _ : ℕ => (1/4:ℝ)
    let m := fun (f : ℕ → ℝ) i => (f (i+2)-f i)/(f i+f (i+1)+f (i+2))
    p≠q ∧ (∀ i,m p i=m q i) ∧ ¬(p 0*q 1=q 0*p 1) := by
  intro p q m
  have data i : m p i=m q i := by simp [m,p,q,Nat.even_add]
  have sum : (∑ i∈range 4,p i)=1 := by norm_num [p,Finset.sum_range_succ]
  have h := cyclic_window_mean_inverse 4 p q
    (by intro i; dsimp only [p]; split_ifs <;> norm_num) (by intro i; norm_num [q])
    sum (by norm_num [q,Finset.sum_range_succ]) (by intro i; simp [p,q,Nat.even_add,show Even 4 from ⟨2,rfl⟩]) data
  have ne : p≠q := by intro e; have b := congrFun e 0; norm_num [p,q] at b
  exact ⟨ne,data,fun e => ne (h (Or.inr e))⟩
