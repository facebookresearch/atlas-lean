/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LatticeLaplaceModeSwitches
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ f : ℝ → Bool → ℕ → ℝ,
    f (1/8) true 0<f (1/8) false 0 ∧ f (1/2) false 0<f (1/2) true 0 ∧
    f (7/8) true 0<f (7/8) false 0 ∧ f (1/4) false 0=f (1/4) true 0 ∧
    ∀ q∈Set.Ioo (0:ℝ) 1,∀ s n,0<n → f q s n<f q s 0 := by
  obtain ⟨S,l,r,m,k,_,pk,_,_,h⟩ := lattice_laplace_mode_switches {1/4,3/4}
  let f := fun (q : ℝ) (b : Bool) (n : ℕ) => m*(q^n+q^(n+1))+
    ∑ j∈S,if b then r j*q^(n-j+(j-n))+l j*q^(n+j+1) else l j*q^(n-j+(j-n))+r j*q^(n+j+1)
  have gap q (pq : q∈Set.Ioo (0:ℝ) 1) : f q false 0-f q true 0=k*(1-q)*((q-1/4)*(q-3/4)) := by
    have e := (h q pq).1
    rw [Finset.prod_insert (by norm_num : (1/4:ℝ)∉({3/4}:Finset ℝ)),Finset.prod_singleton] at e
    exact e
  have uv (p q : ℕ) (h : (0:ℝ)<p/q) (u : (p:ℝ)/q<1) := gap ((p:ℝ)/q) ⟨h,u⟩
  refine ⟨f,?_,?_,?_,?_,fun q pq => (h q pq).2.2⟩
  · linarith only [uv 1 8 (by norm_num) (by norm_num),pk]
  · linarith only [uv 1 2 (by norm_num) (by norm_num),pk]
  · linarith only [uv 7 8 (by norm_num) (by norm_num),pk]
  · linarith only [uv 1 4 (by norm_num) (by norm_num)]
