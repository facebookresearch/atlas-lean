/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Two-confirmation reporting has a twofold switching-rate ambiguity.**
A binary Markov source changes from minus to plus with probability $a$ and from plus to
minus with probability $b$. Assume $0<a,b<1$ and count each hold from its confirming switch.
Switch the held report only after two consecutive observations of the opposite sign.
The mean minus and plus holding times are $(1+a)/(a(1-b))$ and $(1+b)/(b(1-a))$. Two interior
models give the same means exactly when their rates coincide or the other pair is
$((1-b)/(1+b),(1-a)/(1+a))$. Given a just-confirmed switch to minus, the probability of an
upward switch in the next two ticks is $a(1-b)$, which separates the alternatives unless they
coincide.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.12, p. 464 (stationary binary Markov noise).
Proved here: the holding-time inverse and the additional short-time observation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem confirmation_switch_duality (a b : ℝ) (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) :
    let U := fun (a b : ℝ) => a*(1-b)/(1+a)
    let f := fun x : ℝ => (1-x)/(1+x)
    (∀ X Y : ℝ,X=1+(1-a)*X+a*Y → Y=1+b*X → X=1/U a b) ∧
      (∀ X Y : ℝ,X=1+(1-b)*X+b*Y → Y=1+a*X → X=1/U b a) ∧
      f a∈Set.Ioo 0 1 ∧ f b∈Set.Ioo 0 1 ∧ ∀ x y : ℝ,x∈Set.Ioo 0 1 → y∈Set.Ioo 0 1 →
      ((U x y=U a b ∧ U y x=U b a) ↔ (x=a ∧ y=b) ∨ (x=f b ∧ y=f a)) ∧
      ((U x y=U a b ∧ x*(1-y)=a*(1-b)) ↔ x=a ∧ y=b) := by
  intro U f
  have mean (r s : ℝ) (hr : r∈Set.Ioo (0:ℝ) 1) (hs : s∈Set.Ioo (0:ℝ) 1)
      (X Y : ℝ) (e : X=1+(1-r)*X+r*Y) (z : Y=1+s*X) : X=1/U r s := by
    rw [z] at e; dsimp only [U]; field_simp [hr.1.ne',(sub_pos.mpr hs.2).ne']; linarith only [e]
  have inside (x : ℝ) (h : x∈Set.Ioo (0:ℝ) 1) : f x∈Set.Ioo 0 1 := by
    have den : 0<1+x := by linarith only [h.1]
    exact ⟨div_pos (sub_pos.mpr h.2) den,(div_lt_one den).mpr (by linarith only [h.1])⟩
  refine ⟨mean _ _ ha hb,mean _ _ hb ha,inside _ ha,inside _ hb,?_⟩
  intro x y hx hy
  have ap := ha.1; have bp := hb.1; have xp := hx.1
  have eq (x y a b : ℝ) (hx : 0<x) (ha : 0<a) (h : U x y=U a b) :
      (x-a)*(1-b)=x*(1+a)*(y-b) := by
    dsimp only [U] at h; field_simp at h; linarith only [h]
  have swap (a b : ℝ) (ha : 0<a) (hb : 0<b) : U (f b) (f a)=U a b := by
    have z : 1+f b=2/(1+b) := by dsimp only [f]; field_simp; ring
    dsimp only [U]; rw [z]; dsimp only [f]; field_simp; ring
  constructor
  · constructor
    · rintro ⟨p,q⟩; have h := eq _ _ _ _ hx.1 ha.1 p; have j := eq _ _ _ _ hy.1 hb.1 q
      by_cases e : x=a
      · left; refine ⟨e,?_⟩; rw [e,sub_self,zero_mul] at h
        have n := mul_ne_zero ha.1.ne' (by positivity : 1+a≠0)
        exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left n)
      · right; have prod : (x-a)*((1-a)*(1-b)-x*y*(1+a)*(1+b))=0 := by
          linear_combination (1-a)*h+x*(1+a)*j
        have det := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr e)
        have n : 1+a*b≠0 := by positivity
        dsimp only [f]; constructor
        · apply (eq_div_iff (by positivity)).mpr; apply sub_eq_zero.mp
          apply (mul_eq_zero.mp (show (1+a*b)*(x*(1+b)-(1-b))=0 by
            linear_combination (1+b)*h-det)).resolve_left n
        · apply (eq_div_iff (by positivity)).mpr; apply sub_eq_zero.mp
          apply (mul_eq_zero.mp (show (1+a*b)*(y*(1+a)-(1-a))=0 by
            linear_combination (1+a)*j-det)).resolve_left n
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨rfl,rfl⟩
      · exact ⟨swap _ _ ha.1 hb.1,swap _ _ hb.1 ha.1⟩
  · constructor
    · rintro ⟨p,e⟩; dsimp only [U] at p; rw [e] at p
      have nz := mul_ne_zero ha.1.ne' (sub_pos.mpr hb.2).ne'
      have e2 := (div_eq_div_iff (by positivity : 1+x≠0) (by positivity : 1+a≠0)).mp p
      have d : 1+x=1+a := (mul_left_cancel₀ nz e2).symm
      have same : x=a := by linarith only [d]
      rw [same] at e; have z := mul_left_cancel₀ ha.1.ne' e
      exact ⟨same,by linarith only [z]⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end InformationTheory
