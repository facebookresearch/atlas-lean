/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Three harmonic attenuations separate symmetric Poisson jumps from Gaussian blur.**
At unit exposure combine Gaussian noise of variance $v\ge0$ with a Poisson count of
rate $r>0$ of iid jumps taking values $\pm a$ with equal probability, $0<a\le\pi$.
The count, jump signs and Gaussian noise are independent. An arbitrary translation
has no effect on the Fourier magnitudes. Write $x,y,z$ for their negative logarithms at
frequencies one, two and three, and assume $4x-y>0$. Put $c=(9x-z)/[2(4x-y)]-2$.
The unique possible cosine of the jump size is $c$, the rate is $(4x-y)/[2(1-c)^2]$, and
the Gaussian variance is $2x-(4x-y)/(1-c)$. The data fit exactly when $-1\le c<1$ and
that variance is nonnegative. No sign choice or logarithmic branch of a complex reading
is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercises I.8 and I.12, pp. 176–177, use Gaussian and Poisson laws.
Proved here: the joint Gaussian-variance and fixed-jump inverse from three harmonic magnitudes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_harmonic_jump_diffusion_fit (x y z : ℝ) (pos : 0 < 4 * x - y) :
    let D := 4*x-y; let c := (9*x-z)/(2*D)-2; let R := D/(2*(1-c)^2)
    let V := 2*x-D/(1-c); let A := arccos c
    let H := fun (v r a k : ℝ) => v*k^2/2+r*(1-cos (k*a))
    let fit := fun v r a : ℝ => 0≤v ∧ 0<r ∧ a∈Ioc (0:ℝ) π ∧ H v r a 1=x ∧ H v r a 2=y ∧ H v r a 3=z
    let ok := c∈Ico (-1:ℝ) 1 ∧ 0≤V
    (∀ v r a,fit v r a ↔ ok ∧ v=V ∧ r=R ∧ a=A) ∧ ((∃ v r a,fit v r a) ↔ ok) := by
  intro D c R V A H fit ok
  have dp : 0<D := pos
  have eqc : (c+2)*(2*D)=9*x-z := by dsimp only [c]; field_simp [dp.ne']; ring
  have two v r a : 4*H v r a 1-H v r a 2=2*r*(1-cos a)^2 := by
    dsimp only [H]; rw [one_mul,cos_two_mul]; ring
  have three v r a : 9*H v r a 1-H v r a 3=4*r*(1-cos a)^2*(2+cos a) := by
    dsimp only [H]; rw [one_mul,cos_three_mul]; ring
  have back (valid : ok) : fit V R A := by
    have c1 := sub_pos.mpr valid.1.2
    have rr : 0<R := div_pos pos (mul_pos (by norm_num) (sq_pos_of_pos c1))
    have ca : cos A=c := cos_arccos valid.1.1 valid.1.2.le
    have ao : A∈Ioc (0:ℝ) π := ⟨arccos_pos.mpr valid.1.2,arccos_le_pi _⟩
    have sq : 2*R*(1-c)^2=D := by dsimp only [R]; field_simp
    have one : H V R A 1=x := by dsimp only [H]; rw [one_mul,ca]; dsimp only [V,R]; field_simp; ring
    refine ⟨valid.2,rr,ao,one,?_,?_⟩
    · have e := two V R A; rw [one,ca,sq] at e; dsimp only [D] at e; linarith only [e]
    · have e := three V R A; rw [one,ca] at e
      nlinarith only [e,eqc,congrArg (fun d : ℝ => 2*d*(2+c)) sq]
  have solve v r a : fit v r a ↔ ok ∧ v=V ∧ r=R ∧ a=A := by
    constructor
    · rintro ⟨vn,rp,ai,one,sec,th⟩
      have ca : cos a<1 := by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ai.2 ai.1
      have cc := two v r a; rw [one,sec] at cc; change D=_ at cc
      have e := three v r a; rw [one,th] at e
      have eq : c=cos a := by
        apply (mul_right_cancel₀ (by positivity : 2*D≠0))
        nlinarith only [eqc,e,congrArg (fun d : ℝ => 2*d*(2+cos a)) cc]
      have ra : r=R := by
        dsimp only [R]; rw [eq]; apply (eq_div_iff (by have h := sub_pos.mpr ca; positivity)).mpr
        linarith only [cc]
      have aa : a=A := by dsimp only [A]; rw [eq,arccos_cos ai.1.le ai.2]
      have vv : v=V := by
        dsimp only [V]; rw [eq,←one]; dsimp only [H]; rw [one_mul]
        field_simp [(sub_pos.mpr ca).ne']; nlinarith only [cc]
      exact ⟨⟨eq ▸ ⟨neg_one_le_cos _,ca⟩,vv ▸ vn⟩,vv,ra,aa⟩
    · rintro ⟨valid,rfl,rfl,rfl⟩; exact back valid
  exact ⟨solve,⟨fun ⟨v,r,a,f⟩ => ((solve _ _ _).mp f).1,fun v => ⟨V,R,A,back v⟩⟩⟩

end InformationTheory
