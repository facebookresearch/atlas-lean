/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory

/-- **Even every signed duration gap misses a line of geometric mixture laws.**
Draw a latent pair from a four-cell table. Conditional on it, the two durations are
independent geometric waiting times starting at one. Their mean numbers of failures are
$a$ or $b$ on the left and $c$ or $d$ on the right, with $0<a<b$ and $0<c<d$. The two profiles
below give the masses at positive and negative displacements, each including zero. All profiles
match precisely along a checkerboard line whose four displacements are not equal in magnitude.
Every strictly positive law has another strictly positive law on this line with the same total.
Recording also the chance that the left clock stops immediately identifies the table.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175, poses an entropy extremum for geometric waiting times.
Proved here: the ambiguity of the signed gap of a latent pair and its one-sided resolution.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem signed_duration_mixture_blind_line (a b c d : ℝ) (ap : 0 < a) (ab : a < b)
    (cp : 0 < c) (cd : c < d) (p : Fin 4 → ℝ) (pos : ∀ i, 0 < p i) :
    let D := (![1+a+c,1+a+d,1+b+c,1+b+d] : Fin 4 → ℝ)
    let r := fun x : ℝ => x/(1+x)
    let profile := fun (p : Fin 4 → ℝ) (n : ℕ) => let f := fun i => p i/D i
      (r a^n*(f 0+f 1)+r b^n*(f 2+f 3),r c^n*(f 0+f 2)+r d^n*(f 1+f 3))
    let first := fun q : Fin 4 → ℝ => (q 0+q 1)/(1+a)+(q 2+q 3)/(1+b)
    let line := fun t : ℝ => (![p 0+t*D 0,p 1-t*D 1,p 2-t*D 2,p 3+t*D 3] : Fin 4 → ℝ)
    (∀ q,profile q=profile p ↔ ∃ t,q=line t) ∧
      (∃ q : Fin 4 → ℝ,(∀ i,0<q i) ∧ q 0+q 1+q 2+q 3=p 0+p 1+p 2+p 3 ∧
        q≠p ∧ profile q=profile p) ∧ ∀ q,profile q=profile p → (first q=first p ↔ q=p) := by
  intro D r profile first line; have bp := ap.trans ab; have dp := cp.trans cd
  have den (i : Fin 4) : 0<D i := by fin_cases i <;> dsimp [D] <;> positivity
  have inc (u v : ℝ) (hu : 0<u) (uv : u<v) : r u<r v := by
    have hv := hu.trans uv; apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [uv]
  have left := inc a b ap ab; have right := inc c d cp cd
  have full (q : Fin 4 → ℝ) : profile q=profile p ↔ ∃ t,q=line t := by
    constructor
    · intro eq; let e := fun i => q i/D i-p i/D i
      have x := congrFun eq 0; have y := congrFun eq 1
      dsimp only [profile] at x y; simp only [pow_zero,one_mul,pow_one,Prod.mk.injEq] at x y
      have sum : e 0+e 1+e 2+e 3=0 := by dsimp only [e]; linear_combination x.1
      have row : e 2+e 3=0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr left.ne'); rw [mul_zero]; dsimp only [e]
        linear_combination y.1-r a*x.1
      have col : e 1+e 3=0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr right.ne'); rw [mul_zero]; dsimp only [e]
        linear_combination y.2-r c*x.2
      have d1 : e 1= -e 0 := by linarith only [row,sum]
      have d2 : e 2= -e 0 := by linarith only [col,sum]
      have d3 : e 3=e 0 := by linarith only [row,d2]
      have move i : e i*D i=q i-p i := by dsimp only [e]; field_simp [(den i).ne']
      refine ⟨e 0,?_⟩; funext i; fin_cases i
      · change q 0=p 0+e 0*D 0; linarith only [move 0]
      · change q 1=p 1-e 0*D 1; have h := move 1; rw [d1] at h; linarith only [h]
      · change q 2=p 2-e 0*D 2; have h := move 2; rw [d2] at h; linarith only [h]
      · change q 3=p 3+e 0*D 3; have h := move 3; rw [d3] at h; linarith only [h]
    · rintro ⟨t,rfl⟩; funext n
      have a0 : line t 0/D 0=p 0/D 0+t := by change (_+_)/_= _; field_simp [(den 0).ne']
      have a1 : line t 1/D 1=p 1/D 1-t := by change (_-_)/_= _; field_simp [(den 1).ne']
      have a2 : line t 2/D 2=p 2/D 2-t := by change (_-_)/_= _; field_simp [(den 2).ne']
      have a3 : line t 3/D 3=p 3/D 3+t := by change (_+_)/_= _; field_simp [(den 3).ne']
      dsimp only [profile]; rw [a0,a1,a2,a3]; congr 1 <;> ring
  refine ⟨full,?_,?_⟩
  · let t := min (p 1/D 1) (p 2/D 2)/2
    have tp : 0<t := div_pos (lt_min (div_pos (pos 1) (den 1)) (div_pos (pos 2) (den 2)))
      (by norm_num)
    have tt : 2*t=min (p 1/D 1) (p 2/D 2) := by dsimp only [t]; ring
    have l : t<p 1/D 1 := by linarith only [tt,min_le_left (p 1/D 1) (p 2/D 2),tp]
    have h : t<p 2/D 2 := by linarith only [tt,min_le_right (p 1/D 1) (p 2/D 2),tp]
    refine ⟨line t,?_,?_,?_,(full _).mpr ⟨t,rfl⟩⟩
    · intro i; fin_cases i
      · exact add_pos (pos 0) (mul_pos tp (den 0))
      · exact sub_pos.mpr ((lt_div_iff₀ (den 1)).mp l)
      · exact sub_pos.mpr ((lt_div_iff₀ (den 2)).mp h)
      · exact add_pos (pos 3) (mul_pos tp (den 3))
    · dsimp [line,D]; ring
    · intro eq; have z := congrFun eq 0; change p 0+t*D 0=p 0 at z
      linarith only [z,mul_pos tp (den 0)]
  · intro q eq; obtain ⟨t,rfl⟩ := (full q).mp eq; constructor
    · intro h; dsimp [line,first,D] at h
      field_simp at h
      have zero : t*((d-c)*(b-a))=0 := by linear_combination -h
      have tt := (mul_eq_zero.mp zero).resolve_right (mul_pos (sub_pos.mpr cd) (sub_pos.mpr ab)).ne'
      subst t; funext i; fin_cases i <;> simp [line]
    · intro h; rw [h]

end InformationTheory
