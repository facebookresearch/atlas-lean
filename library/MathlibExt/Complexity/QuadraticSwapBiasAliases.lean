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

/-- **A quadratic bit swap has two interchangeable contrast parameters in its bias profile.**
When the first two signs are interchanged in a quadratic score on four signs, its
difference has the form
$(x_1-x_2)(b+u x_3+v x_4)$. Use independent signs of common mean $m$. Divide the mean
squared change by $2(1-m^2)$, the mean squared difference of the first two signs.
Vary the sign mean through the interior of its range. Writing $s=u+v$ and $e=u^2+v^2$,
two given realizable triples have the same profile exactly when, for the first triple
$(b,s,e)$, the second is $(b,s,e)$ or $(s,b,e+b^2-s^2)$, in either case allowing
simultaneous negation of its first two entries.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.30, p. 39, uses coordinate permutations of cube functions.
Alias classification for the squared effect of interchanging inputs to a quadratic score under a
bias sweep is proved here. -/
theorem quadratic_swap_bias_aliases (b u v c w z : ℝ) :
    let S := fun u v : ℝ => u+v; let E := fun u v : ℝ => u^2+v^2
    let A := fun b u v m : ℝ => (1+m)^2/4*(b+u+v)^2+(1-m)^2/4*(b-u-v)^2+
      (1-m^2)/4*((b+u-v)^2+(b-u+v)^2)
    let raw := fun b u v m => 2*(1-m^2)*A b u v m
    let read := fun b u v m => raw b u v m/(2*(1-m^2))
    let signs := fun a b c d : ℝ => (a=c ∧ b=d) ∨ (a= -c ∧ b= -d)
    (∀ m,|m|<1 → read b u v m=read c w z m) ↔
      (signs c (S w z) b (S u v) ∧ E w z=E u v) ∨
        (signs c (S w z) (S u v) b ∧ E w z=E u v+b^2-(S u v)^2) := by
  intro S E A raw read signs
  have form a x y m (hm : |m|<1) : read a x y m=a^2+E x y+2*a*S x y*m+
      ((S x y)^2-E x y)*m^2 := by
    obtain ⟨l,r⟩ := abs_lt.mp hm
    have pos : 0<1-m^2 := by
      nlinarith only [mul_pos (sub_pos.mpr r) (by linarith only [l] : 0<1+m)]
    dsimp only [read,raw,A,E,S]; field_simp [pos.ne']; ring
  let B := b^2+E u v-(c^2+E w z); let J := 2*b*S u v-2*c*S w z
  let K := (S u v)^2-E u v-((S w z)^2-E w z)
  let f := fun m : ℝ => B+J*m+K*m^2
  have diff m (hm : |m|<1) : read b u v m-read c w z m=f m := by
    rw [form _ _ _ _ hm,form _ _ _ _ hm]; dsimp only [f,B,J,K]; ring
  have zero : (∀ m,|m|<1 → read b u v m=read c w z m) ↔ B=0 ∧ J=0 ∧ K=0 := by
    constructor
    · intro same
      have z m (hm : |m|<1) : f m=0 := by rw [←diff m hm,same m hm,sub_self]
      have a := z 0 (by norm_num); have v := z (1/2) (by norm_num)
      have w := z (-(1/2)) (by norm_num); dsimp only [f] at a v w
      exact ⟨by linarith only [a],by linarith only [v,w],by linarith only [v,w,a]⟩
    · rintro ⟨a,d,e⟩ m hm; rw [←sub_eq_zero,diff m hm]; dsimp only [f]; rw [a,d,e]; ring
  refine zero.trans ⟨?_,?_⟩
  · rintro ⟨e,g,h⟩; dsimp only [B,J,K] at e g h
    have plus : (c+S w z)^2=(b+S u v)^2 := by linear_combination -e-h-g
    have minus : (c-S w z)^2=(b-S u v)^2 := by linear_combination -e-h+g
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp plus with a|a <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp minus with d|d
    · left; have cb : c=b := by linarith only [a,d]
      refine ⟨Or.inl ⟨cb,by linarith only [a,d]⟩,?_⟩; rw [cb] at e; linarith only [e]
    · right; have v' : c=S u v := by linarith only [a,d]
      refine ⟨Or.inl ⟨v',by linarith only [a,d]⟩,?_⟩; rw [v'] at e; linarith only [e]
    · right; have v' : c= -S u v := by linarith only [a,d]
      refine ⟨Or.inr ⟨v',by linarith only [a,d]⟩,?_⟩; rw [v'] at e; linarith only [e]
    · left; have v' : c= -b := by linarith only [a,d]
      refine ⟨Or.inr ⟨v',by linarith only [a,d]⟩,?_⟩; rw [v'] at e; nlinarith only [e]
  · rintro (⟨(⟨e,a⟩|⟨e,a⟩),g⟩|⟨(⟨e,a⟩|⟨e,a⟩),g⟩) <;>
      dsimp only [B,J,K] <;> rw [e,a,g] <;> refine ⟨?_,?_,?_⟩ <;> ring

end MathlibExt.Probability
