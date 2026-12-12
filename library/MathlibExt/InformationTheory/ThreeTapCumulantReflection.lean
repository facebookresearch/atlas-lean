/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Four asymmetric lag cumulants of a three-tap filter with real taps leave at most
one reflection.**
Normalize the first filter tap to one, write $u,v$ for the next two taps with $v\ne0$, and
let the independent centered innovations have nonzero third cumulant $k$. At each lag one
and two observe both ordered mixed third cumulants: the earlier output is squared in the
first and the later one in the second. Shared innovations give the sums of products of the
three filter taps, with taps outside the filter taken as zero. Identical readings force
identical $v$ and $k$. They also force identical middle taps unless $v=1$; in that case the
only other possible middle tap is $-1-u$, and that choice always gives the same readings.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses estimation of a noisy linear system.
Proved here: the ambiguity of three normalized filter taps from two ordered cumulants per lag.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_tap_cumulant_reflection (u v k U V K : ℝ) (hv : v ≠ 0) (hk : k ≠ 0) :
    let a := fun (r s : ℝ) (i : ℕ) => if i=0 then 1 else if i=1 then r else if i=2 then s else 0
    let X := fun r s g (j : ℕ) => g*∑ i∈range 3,(a r s i)^2*a r s (i+j)
    let Y := fun r s g (j : ℕ) => g*∑ i∈range 3,a r s i*(a r s (i+j))^2
    (X u v k 1=X U V K 1 ∧ Y u v k 1=Y U V K 1 ∧ X u v k 2=X U V K 2 ∧ Y u v k 2=Y U V K 2) ↔
      V=v ∧ K=k ∧ (U=u ∨ (v=1 ∧ U+u= -1)) := by
  intro a X Y
  have one r s g : X r s g 1=g*(r+r^2*s) ∧ Y r s g 1=g*(r^2+r*s^2) := by
    dsimp only [X,Y]; simp [sum_range_succ,a]
  have two r s g : X r s g 2=g*s ∧ Y r s g 2=g*s^2 := by
    dsimp only [X,Y]; simp [a]
  rw [(one _ _ _).1,(one _ _ _).1,(one _ _ _).2,(one _ _ _).2,
    (two _ _ _).1,(two _ _ _).1,(two _ _ _).2,(two _ _ _).2]
  constructor
  · rintro ⟨a₁,a₂,b₁,b₂⟩; have vv : V=v := by
      apply mul_left_cancel₀ (mul_ne_zero hk hv); calc
        (k*v)*V = (K*V)*V := by rw [b₁]
        _ = k*v^2 := by linarith only [b₂]
        _ = (k*v)*v := by ring
    subst V; have kk : K=k := (mul_right_cancel₀ hv b₁).symm; subst K
    have f := mul_left_cancel₀ hk a₁; have g := mul_left_cancel₀ hk a₂
    have diff : (u-U)*(1-v)*(v^2+v+1)=0 := by linear_combination f-v*g
    have pos : 0<v^2+v+1 := by nlinarith only [sq_nonneg (2*v+1)]
    refine ⟨rfl,rfl,?_⟩
    rcases mul_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right pos.ne') with e|e
    · exact Or.inl (sub_eq_zero.mp e).symm
    · have id : v=1 := (sub_eq_zero.mp e).symm; rw [id] at f
      have h : (U-u)*(U+u+1)=0 := by linarith only [f]
      rcases mul_eq_zero.mp h with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr ⟨id,by linarith only [h]⟩
  · rintro ⟨rfl,rfl,rfl|⟨rfl,h⟩⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · have e : U= -1-u := by linarith only [h]
      rw [e]; constructor
      · ring
      · refine ⟨?_,rfl,rfl⟩; ring

end InformationTheory
