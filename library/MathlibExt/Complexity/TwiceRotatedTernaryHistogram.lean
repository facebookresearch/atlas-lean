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

/-- **Two successive ternary rotation histograms recover both the source and the blur.**
Each pass adds an independent unknown shift modulo three with the same shift law.
Require the source and shift law both to have full support.
A normalized row is represented by its first two masses; the third is their remainder.
Given nonuniform first and second histograms, the two formulas below give the only
possible shift row and source row. Their strict simplex inequalities are therefore a sharp
feasibility test. A nonuniform first row can never become exactly uniform next.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.26, p. 30, identifies cube convolution with the law of an
independent sum. The inverse with an unobserved source and two successive ternary rotation
histograms is proved here. -/
theorem twice_rotated_ternary_histogram (x y : ℝ × ℝ) :
    let last := fun a : ℝ × ℝ => 1-a.1-a.2
    let blur := fun a b : ℝ × ℝ => (a.1*b.1+a.2*last b+last a*b.2,
      a.1*b.2+a.2*b.1+last a*last b)
    let ok := fun a : ℝ × ℝ => 0<a.1 ∧ 0<a.2 ∧ 0<last a
    let F := fun a : ℝ × ℝ => (a.1-last a,a.2-last a)
    let row := fun a : ℝ × ℝ => ((1+2*a.1-a.2)/3,(1-a.1+2*a.2)/3)
    let norm := fun a : ℝ × ℝ => a.1^2-a.1*a.2+a.2^2
    let quot := fun a b : ℝ × ℝ => ((a.1*(b.1-b.2)+a.2*b.2)/norm b,
      (a.2*b.1-a.1*b.2)/norm b)
    let H := row (quot (F y) (F x)); let P := row (quot (F x) (F H))
    F x≠(0,0) → ((∃ p h,ok p ∧ ok h ∧ blur p h=x ∧ blur x h=y) ↔
      F y≠(0,0) ∧ ok H ∧ ok P) ∧
      ∀ p h,ok p ∧ ok h ∧ blur p h=x ∧ blur x h=y ↔
        (p=P ∧ h=H ∧ ok H ∧ ok P ∧ F y≠(0,0)) := by
  intro last blur ok F row norm quot H P nx
  let mul := fun a b : ℝ × ℝ => (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1-a.2*b.2)
  have read a b : F (blur a b)=mul (F a) (F b) := by
    dsimp [F,blur,mul,last]; apply Prod.ext <;> dsimp <;> ring
  have right a : F (row a)=a := by dsimp [F,row,last]; apply Prod.ext <;> dsimp <;> ring
  have left a : row (F a)=a := by dsimp [F,row,last]; apply Prod.ext <;> dsimp <;> ring
  have normP a (h : a≠(0,0)) : 0<norm a := by
    dsimp only [norm]; rcases a with ⟨a,b⟩
    by_cases e : a=0
    · have ne : b≠0 := by rintro rfl; exact h (by rw [e])
      dsimp; rw [e]; nlinarith only [sq_pos_of_ne_zero ne]
    · dsimp; nlinarith only [sq_pos_of_ne_zero e,sq_nonneg b,sq_nonneg (a-b)]
  have comm a b : mul a b=mul b a := by dsimp only [mul]; apply Prod.ext <;> dsimp <;> ring
  have undo a b (hb : b≠(0,0)) : quot (mul a b) b=a := by
    have nz := (normP _ hb).ne'; dsimp only [mul,quot]; apply Prod.ext <;> dsimp <;>
      apply (div_eq_iff nz).mpr <;> dsimp only [norm] <;> ring
  have redo a b (hb : b≠(0,0)) : mul (quot a b) b=a := by
    have nz := (normP _ hb).ne'; dsimp only [mul,quot]; apply Prod.ext <;> dsimp <;>
      field_simp [nz] <;> dsimp only [norm] <;> ring
  have mul0 a : mul a (0,0)=(0,0) := by simp [mul]
  have hH : F H=quot (F y) (F x) := right _
  have nonzero (ny : F y≠(0,0)) : F H≠(0,0) := by
    intro zero; have e := redo (F y) (F x) nx; rw [←hH,zero,comm,mul0] at e; exact ny e.symm
  have solve p h (l : blur p h=x) (r : blur x h=y) : p=P ∧ h=H := by
    have hx := read p h; rw [l] at hx; have hy := read x h; rw [r,comm] at hy
    have eq : F h=F H := by rw [hH,hy,undo _ _ nx]
    have nz : F h≠(0,0) := by intro zero; rw [zero,mul0] at hx; exact nx hx
    have e : F p=F P := by change _=F (row _); rw [right,←eq,hx,undo _ _ nz]
    exact ⟨(left _).symm.trans ((congrArg row e).trans (left _)),
      (left _).symm.trans ((congrArg row eq).trans (left _))⟩
  have exists_iff : (∃ p h,ok p ∧ ok h ∧ blur p h=x ∧ blur x h=y) ↔ F y≠(0,0) ∧ ok H ∧ ok P := by
    constructor
    · rintro ⟨p,h,l,k,f,g⟩; obtain ⟨ep,eh⟩ := solve _ _ f g; rw [←ep,←eh]
      refine ⟨?_,k,l⟩; intro zero; have q := read x h; rw [g,comm] at q
      have e := undo (F h) (F x) nx; rw [←q,zero] at e
      have z : F h=(0,0) := by rw [←e]; simp [quot]
      have q := read p h; rw [f,z,mul0] at q; exact nx q
    · rintro ⟨ny,h,p⟩; refine ⟨P,H,p,h,?_,?_⟩
      · have e := read P H; change _=mul (F (row _)) _ at e; rw [right,redo _ _ (nonzero ny)] at e
        exact (left _).symm.trans ((congrArg row e).trans (left _))
      · have e := read x H; rw [hH,comm,redo _ _ nx] at e
        exact (left _).symm.trans ((congrArg row e).trans (left _))
  refine ⟨exists_iff,fun p h => ⟨?_,?_⟩⟩
  · rintro ⟨pp,hh,f,g⟩; have e := solve _ _ f g
    have z := exists_iff.mp ⟨p,h,pp,hh,f,g⟩; exact ⟨e.1,e.2,z.2.1,z.2.2,z.1⟩
  · rintro ⟨rfl,rfl,hh,pp,ny⟩; obtain ⟨a,b,_,_,f,g⟩ := exists_iff.mpr ⟨ny,hh,pp⟩
    obtain ⟨e,k⟩ := solve _ _ f g; rw [e,k] at f; rw [k] at g; exact ⟨pp,hh,f,g⟩

end MathlibExt.Probability
