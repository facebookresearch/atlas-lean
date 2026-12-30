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
open Set

/-- **Four stationary phase readings identify two affine bit updates.**
Let the alternating cycle start at $u$, reach $v$ after A and return to $u$ after B,
with $u\ne v$. Two more readings come from the boundaries just after B in AAB and just
after A in BBA. Only stationary probabilities, not transition curves, are read. With
both persistence slopes strictly between zero and one, the reciprocal slope product
is the sole root of the displayed cubic on its admissible interval. Both slopes and
both intercepts then follow.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, includes bit updates by retention or fair
redraw. The inverse for two binary updates from stationary schedule readings is proved here. -/
theorem periodic_sticky_phase_inverse (a b c d u v x y : ℝ) (pa : a ∈ Ioo (0 : ℝ) 1)
    (pb : b ∈ Ioo (0 : ℝ) 1) (sep : u ≠ v) :
    let A := fun t => c+a*t; let B := fun t => d+b*t
    A u=v → B v=u → B (A (A x))=x → A (B (B y))=y →
    let U := (v-u)/(x-u); let V := (u-v)/(y-v); let z := 1/(a*b)
    (∀ r : ℝ,max U V<r → (r*(r-U)*(r-V)=1 ↔ r=z)) ∧
      max U V<z ∧ a=z-U ∧ b=z-V ∧ c=v-a*u ∧ d=u-b*v ∧
      ∀ e f g h : ℝ,e∈Ioo (0:ℝ) 1 → f∈Ioo (0:ℝ) 1 →
        let C := fun t => g+e*t; let D := fun t => h+f*t
        ((C u=v ∧ D v=u ∧ D (C (C x))=x ∧ C (D (D y))=y) ↔ (e,f,g,h)=(a,b,c,d)) := by
  intro A B au bv abx bay U V z
  have solve e f g h (pe : e∈Ioo (0:ℝ) 1) (pf : f∈Ioo (0:ℝ) 1)
      (C : g+e*u=v) (D : h+f*v=u) (X : h+f*(g+e*(g+e*x))=x)
      (Y : g+e*(h+f*(h+f*y))=y) : let r := 1/(e*f)
      e=r-U ∧ f=r-V ∧ max U V<r ∧ r*(r-U)*(r-V)=1 := by
    intro r; have prod := mul_pos pe.1 pf.1
    have gap : (v-u)≠0 := sub_ne_zero.mpr sep.symm
    have xEq : (x-u)*(1-e^2*f)=e*f*(v-u) := by linear_combination -X+f*(1+e)*C+D
    have yEq : (y-v)*(1-e*f^2)=e*f*(u-v) := by linear_combination -Y+e*(1+f)*D+C
    have xne : x-u≠0 := by
      intro w; rw [w,zero_mul] at xEq; exact (mul_ne_zero prod.ne' gap) xEq.symm
    have yne : y-v≠0 := by
      intro w; rw [w,zero_mul] at yEq; exact (mul_ne_zero prod.ne' (sub_ne_zero.mpr sep)) yEq.symm
    have e0 : e=r-U := by
      dsimp only [r,U]; field_simp [xne,pe.1.ne',pf.1.ne']; linear_combination -xEq
    have f0 : f=r-V := by
      dsimp only [r,V]; field_simp [yne,pe.1.ne',pf.1.ne']; linear_combination -yEq
    refine ⟨e0,f0,max_lt (by linarith only [e0,pe.1]) (by linarith only [f0,pf.1]),?_⟩
    rw [←e0,←f0]; dsimp only [r]; field_simp [pe.1.ne',pf.1.ne']
  obtain ⟨e0,f0,above,root⟩ := solve a b c d pa pb au bv abx bay
  have pos : 0<z := div_pos one_pos (mul_pos pa.1 pb.1)
  have Upos : 0<U := by
    have less : a*b<1 := by nlinarith only [mul_pos pa.1 (sub_pos.mpr pb.2),pa.2]
    have strict : 1<z := (one_lt_div (mul_pos pa.1 pb.1)).mpr less
    linarith only [strict,pa.2,e0]
  have unique r (pr : max U V<r) : r*(r-U)*(r-V)=1 ↔ r=z := by
    constructor
    · intro rr; have bounds := max_lt_iff.mp pr; have bounds' := max_lt_iff.mp above
      have rp : 0<r := Upos.trans bounds.1
      rcases lt_trichotomy r z with l|eq|g
      · have step := mul_lt_mul_of_pos_right l (sub_pos.mpr bounds.1)
        have step2 := mul_lt_mul_of_pos_left (sub_lt_sub_right l U) pos
        have q := mul_lt_mul_of_pos_right (step.trans step2) (sub_pos.mpr bounds.2)
        have w := mul_lt_mul_of_pos_left (sub_lt_sub_right l V)
          (mul_pos pos (sub_pos.mpr bounds'.1))
        linarith only [q,w,rr,root]
      · exact eq
      · have step := mul_lt_mul_of_pos_right g (sub_pos.mpr bounds'.1)
        have step2 := mul_lt_mul_of_pos_left (sub_lt_sub_right g U) rp
        have q := mul_lt_mul_of_pos_right (step.trans step2) (sub_pos.mpr bounds'.2)
        have w := mul_lt_mul_of_pos_left (sub_lt_sub_right g V) (mul_pos rp (sub_pos.mpr bounds.1))
        linarith only [q,w,rr,root]
    · rintro rfl; exact root
  refine ⟨unique,above,e0,f0,by dsimp only [A] at au; linarith,by dsimp only [B] at bv; linarith,?_⟩
  intro e f g h pe pf C D; constructor
  · rintro ⟨l,k,m,n⟩; obtain ⟨ea,fb,posr,eq⟩ := solve _ _ _ _ pe pf l k m n
    have same := (unique _ posr).mp eq; rw [same,←e0] at ea; rw [same,←f0] at fb; subst e; subst f
    dsimp only [C,D,A,B] at au bv l k; simp only [Prod.mk.injEq]
    exact ⟨trivial,trivial,by linarith,by linarith⟩
  · intro eq; obtain ⟨rfl,rfl,rfl,rfl⟩ := (show e=a ∧ f=b ∧ g=c ∧ h=d by simpa using eq)
    exact ⟨au,bv,abx,bay⟩

end MathlibExt.Probability
