/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwiceRotatedTernaryHistogram
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p h : ℝ × ℝ) (ok : ∀ a∈({p,h} : Finset (ℝ × ℝ)),0<a.1 ∧ 0<a.2 ∧ a.1+a.2<1) :
    let blur := fun (a b : ℝ × ℝ) => (a.1*b.1+a.2*(1-b.1-b.2)+(1-a.1-a.2)*b.2,
      a.1*b.2+a.2*b.1+(1-a.1-a.2)*(1-b.1-b.2))
    let x : ℝ × ℝ := (33/100,39/100); let y : ℝ × ℝ := (311/1000,349/1000)
    blur p h=x → blur x h=y → p=(1/2,3/10) ∧ h=(2/5,1/2) := by
  intro blur x y a b; have z := (twice_rotated_ternary_histogram x y (by norm_num [x])).2 p h
  obtain ⟨P,Q,_,_,_⟩ := z.mp ⟨⟨(ok p (by simp)).1,(ok p (by simp)).2.1,by linarith [(ok p (by simp)).2.2]⟩,
    ⟨(ok h (by simp)).1,(ok h (by simp)).2.1,by linarith [(ok h (by simp)).2.2]⟩,a,b⟩
  norm_num [x,y] at P Q; exact ⟨P,Q⟩
