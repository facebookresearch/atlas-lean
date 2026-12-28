/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoRowHellingerProductFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ) (pa : ∀ i,0<a i)
    (s : (∑ i,(a i)^2)+(∑ i,(a i)^2)=1) :
    ∀ u v (z : I → ℝ),0≤u → 0≤v → u^2+v^2=1 → (∀ i,0≤z i) → (∑ i,(z i)^2)=1 →
      (∑ i,(u*a i+v*a i)*z i)=1 → u=v := by
  classical
  let A := ∑ i,(a i)^2
  have AA : A=1/2 := by change A+A=1 at s; linarith only [s]
  have C : (∑ i,a i*a i)=A := by simp [A,sq]
  obtain ⟨_,_,_,all⟩ := two_row_hellinger_product_fit a a pa pa s
  intro u v z pu pv norm pz sz hit; have h := (all u v z ⟨pu,pv,norm,pz,sz⟩).2
  simp only [C,show (∑ i,(a i)^2)=1/2 from AA] at h
  rw [AA] at h; norm_num at h; obtain ⟨e,f,_⟩ := h.mp hit; linarith only [e,f]
