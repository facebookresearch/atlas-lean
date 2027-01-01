/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnimodalBernoulliDivisor
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let z : ℕ → ℝ := fun i => if i=0 ∨ i=3 then 2 else 1
    (∑ i∈range 4,z i*(-1:ℝ)^i)=0 ∧ ¬∃ y : ℕ → ℝ,y 0=z 0 ∧
      (∀ i < 3,y (i+1)+y i=z (i+1)) ∧ ∀ i≤3,0≤y i := by
  intro z; refine ⟨by norm_num [z,Finset.sum_range_succ],?_⟩
  rintro ⟨y,h,s,n⟩; have v := s 0 (by decide); have p := n 1 (by decide)
  norm_num [z] at h v; linarith only [h,v,p]

example (p : ℕ → ℝ) (p0 : p 0=1/8) (p1 : p 1=1/2) (p2 : p 2=3/8) :
    let fit := fun y : ℕ → ℝ => y 0=p 0 ∧ (∀ i < 2,y (i+1)+y i=p (i+1)) ∧ y 2=0 ∧ ∀ i≤2,0≤y i
    ∃ y,fit y := by
  intro fit; have h := unimodal_bernoulli_divisor 2 p 1 (by norm_num)
    (by intro i hi; interval_cases i <;> norm_num [p0,p1,p2]) 1 (by decide)
    (by intro i hi; interval_cases i; norm_num [p0,p1])
    (by intro i hi hj; interval_cases i; norm_num [p1,p2])
  simpa [fit] using h.1.mpr (by norm_num [Finset.sum_range_succ,p0,p1,p2])
