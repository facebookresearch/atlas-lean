/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Two gaps and a triple collision identify a three-site law up to reversal.**
For positive masses $a,b,c$ at three successive integers, let $u$ and $v$ be half the
probabilities of iid pair distances one and two. Then $v=ac$ and $u=b(a+c)$. Pair gaps
alone allow the endpoint sum to equal its original value or its complement. The triple
collision probability determines which sum is right: $a+c=(1-3u-T)/(3v)$, where
$T=a^3+b^3+c^3$. The only remaining ambiguity exchanges the endpoints.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks for the probability of an equal pair
drawn from a density on the cube. Complete identification up to reversal from pair distances and
a triple equality rate is proved here. -/
theorem three_site_gap_collision (a b c : ℝ) (pa : 0 < a) (pc : 0 < c) (sum : a + b + c = 1) :
    let U := fun x y z : ℝ => y*(x+z)
    let V := fun x z : ℝ => x*z
    let T := fun x y z : ℝ => x^3+y^3+z^3
    let S := (1-3*U a b c-T a b c)/(3*V a c)
    S=a+c ∧ ∀ x y z : ℝ,x+y+z=1 →
      ((U x y z=U a b c ∧ V x z=V a c) ↔ (x+z=a+c ∨ x+z=b) ∧ x*z=a*c) ∧
      ((U x y z=U a b c ∧ V x z=V a c ∧ T x y z=T a b c) ↔
        y=b ∧ ((x=a ∧ z=c) ∨ (x=c ∧ z=a))) := by
  intro U V T S
  have identity x y z (unit : x+y+z=1) : T x y z=1-3*U x y z-3*V x z*(x+z) := by
    dsimp only [T,U,V]; have eq : y=1-x-z := by linarith only [unit]
    rw [eq]; ring
  have s : S=a+c := by
    apply (div_eq_iff (mul_pos (by norm_num) (mul_pos pa pc)).ne').mpr
    rw [identity _ _ _ sum]; ring
  refine ⟨s,fun x y z unit => ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · rintro ⟨u,v⟩; refine ⟨?_,v⟩
    have e : (x+z-(a+c))*(x+z-b)=0 := by
      dsimp only [U] at u; linear_combination (x+z)*unit-(x+z)*sum-u
    rcases mul_eq_zero.mp e with l|r; · exact Or.inl (sub_eq_zero.mp l)
    exact Or.inr (sub_eq_zero.mp r)
  · rintro ⟨l|r,v⟩
    · have yb : y=b := by linarith only [l,sum,unit]
      exact ⟨by rw [yb]; dsimp only [U]; rw [l],v⟩
    · have yb : y=a+c := by linarith only [r,unit,sum]
      exact ⟨by dsimp only [U]; rw [yb,r,mul_comm],v⟩
  · rintro ⟨u,v,t⟩; have h := identity x y z unit; rw [t,u,v,identity a b c sum] at h
    have e : x+z=a+c := by
      apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<3) (mul_pos pa pc)).ne'
      change _-(3*(a*c))*(a+c)=_-(3*(a*c))*(x+z) at h; linarith only [h]
    have yb : y=b := by linarith only [e,unit,sum]
    have poly : (x-a)*(x-c)=0 := by change x*z=a*c at v; linear_combination x*e-v
    rcases mul_eq_zero.mp poly with h|h
    · have xa := sub_eq_zero.mp h; exact ⟨yb,Or.inl ⟨xa,by linarith only [xa,e]⟩⟩
    · have xc := sub_eq_zero.mp h; exact ⟨yb,Or.inr ⟨xc,by linarith only [xc,e]⟩⟩
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨rfl,rfl,rfl⟩
    · dsimp only [U,V,T]; exact ⟨by ring,by ring,by ring⟩

end MathlibExt.Probability
