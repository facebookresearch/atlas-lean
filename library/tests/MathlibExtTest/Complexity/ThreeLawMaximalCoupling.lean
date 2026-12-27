/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeLawMaximalCoupling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun i : Fin 3 => if i=0 then (0:ℝ) else 1/2
    let q := fun i : Fin 3 => if i=1 then (0:ℝ) else 1/2
    let r := fun i : Fin 3 => if i=2 then (0:ℝ) else 1/2
    ¬∃ w : Fin 3 → Fin 3 → Fin 3 → ℝ,(∀ i j k,0≤w i j k) ∧ ∀ i,
      (∑ j,∑ k,w i j k)=p i ∧ (∑ j,∑ k,w j i k)=q i ∧ (∑ j,∑ k,w j k i)=r i ∧
      (∑ k,w i i k)=min (p i) (q i) ∧ (∑ k,w k i i)=min (q i) (r i) ∧
      (∑ k,w i k i)=min (p i) (r i) := by
  intro p q r law
  have h := (three_law_maximal_coupling p q r (by intro i; dsimp [p]; split <;> norm_num)
    (by intro i; dsimp [q]; split <;> norm_num) (by intro i; dsimp [r]; split <;> norm_num)
    (by norm_num [p,Fin.sum_univ_succ]) (by norm_num [q,Fin.sum_univ_succ])
    (by norm_num [r,Fin.sum_univ_succ])).mpr law
  norm_num [p,q,r,Fin.sum_univ_succ] at h
