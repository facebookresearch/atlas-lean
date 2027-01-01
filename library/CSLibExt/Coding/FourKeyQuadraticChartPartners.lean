/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Nonlinear partners of a four-key polynomial code

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan constructs evaluation words over finite fields. These
labelled real charts and their identifiability are a separate question.
-/

@[expose] public section
namespace Cslib.CodingTheory.ReedSolomon.FourKeyQuadraticChartPartners
open Polynomial

/-- **Labelled quadratic evaluation words on a chart.**
A word assigns one symbol of a field to each of $n$ named positions. It belongs
to the Reed–Solomon code of the chart $x$ with parameter three exactly when one
polynomial $Ax^2+Bx+C$ of degree at most two produces all its symbols from the
chart values. Constants and linear words are included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan constructs words by evaluating a low-degree polynomial
over a finite field. Here the field is arbitrary, and the chart values need not differ. -/
theorem mem_code_three {F : Type*} [Field F] {n : ℕ} {x w : Fin n → F} :
    w∈code x 3 ↔ ∃ A B C : F,∀ i,w i=A*x i^2+B*x i+C := by
  rw [mem_code]; constructor
  · rintro ⟨p,deg,rfl⟩; have low : p.natDegree<3 := by
      by_cases z : p=0
      · simp [z]
      · exact (natDegree_lt_iff_degree_lt z).mpr deg
    refine ⟨p.coeff 2,p.coeff 1,p.coeff 0,fun i ↦ ?_⟩
    rw [encode,eval_eq_sum_range' low]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]; ring
  · rintro ⟨A,B,C,h⟩
    refine ⟨Polynomial.C A*X^2+Polynomial.C B*X+Polynomial.C C,?_,?_⟩
    · rw [Nat.cast_ofNat]; exact degree_quadratic_lt
    · funext i; simp [encode,h]

private theorem affine (x : Fin 4 → ℝ) (u v : ℝ) (nu : u ≠ 0) :
    code (fun i ↦ u*x i+v) 3=code x 3 := by
  ext w; rw [mem_code_three,mem_code_three]; constructor
  · rintro ⟨A,B,C,h⟩; exact ⟨A*u^2,2*A*u*v+B*u,A*v^2+B*v+C,fun i ↦ by rw [h]; ring⟩
  · rintro ⟨A,B,C,h⟩; refine ⟨A/u^2,B/u-2*A*v/u^2,C-B*v/u+A*v^2/u^2,?_⟩
    intro i; rw [h]; field_simp [nu]; ring

private theorem leading (x : Fin 4 → ℝ) (inj : Function.Injective x) (A B C D : ℝ)
    (h : ∀ i, A * x i ^ 3 + B * x i ^ 2 + C * x i + D = 0) : A = 0 := by
  let p : ℝ[X] := Polynomial.C A*X^3+Polynomial.C B*X^2+Polynomial.C C*X+Polynomial.C D
  have deg : p.natDegree≤3 := by
    dsimp only [p]; compute_degree
  have z := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj (by simpa [p] using h) (by simpa
      using (show p.natDegree<4 by omega))
  have e := congrArg (fun f : ℝ[X] ↦ f.coeff 3) z
  simpa [p,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e

/-- **Every nonlinear partner is affine in the centered square, and complementary ties forbid it.**
Four distinct real keys may be translated to have sum zero without changing
their evaluation code, the Reed–Solomon code with parameter three: its words
are the values of the polynomials of degree at most two. For this centered
chart, another injective labelled chart has exactly the same code if and only
if it is an affine change with nonzero slope either of the keys or of their
squares. The square chart is injective precisely when no two different keys
sum to zero, equivalently when no pair has the same sum as its complementary
pair. No ordering of the keys or assumption about the rival's mean is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan uses labelled polynomial evaluations. The two chart
classes and the obstruction to the second class concern four real evaluation positions. -/
theorem partners (x y : Fin 4 → ℝ) (inj : Function.Injective x) (sep : Function.Injective y)
    (center : x 0 + x 1 + x 2 + x 3 = 0) :
    let sq := fun i ↦ x i^2
    (code y 3=code x 3 ↔ (∃ u≠0,∃ v : ℝ,∀ i,y i=u*x i+v) ∨
      ∃ u≠0,∃ v : ℝ,∀ i,y i=u*sq i+v) ∧
      (Function.Injective sq ↔ ∀ i j : Fin 4,i≠j → x i+x j≠0) := by
  intro sq
  let b := x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3
  let c := -(x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 1*x 2*x 3)
  let d := x 0*x 1*x 2*x 3
  have vanish i : x i^4+b*x i^2+c*x i+d=0 := by
    have id : (x i-x 0)*(x i-x 1)*(x i-x 2)*(x i-x 3)=x i^4+b*x i^2+c*x i+d := by
      dsimp [b,c,d]; linear_combination -(x i)^3*center
    rw [←id]; have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> simp
  have distinct : Function.Injective sq ↔ ∀ i j : Fin 4,i≠j → x i+x j≠0 := by
    constructor
    · intro hs i j ne e; apply ne; apply hs; dsimp [sq]; nlinarith only [congrArg (·*(x i-x j)) e]
    · intro h i j e; by_contra ne; dsimp [sq] at e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with same|opp
      · exact ne (inj same)
      · exact h i j ne (by linarith only [opp])
  refine ⟨⟨?_,?_⟩,distinct⟩
  · intro eq; have mem : y∈code y 3 := mem_code_three.mpr ⟨0,1,0,fun _ ↦ by ring⟩
    have square : (fun i ↦ y i^2)∈code y 3 := mem_code_three.mpr ⟨1,0,0,fun _ ↦ by ring⟩
    rw [eq,mem_code_three] at mem square; obtain ⟨A,B,C,h⟩ := mem; obtain ⟨U,V,W,f⟩ := square
    have e := leading x inj (2*A*B) (B^2+2*A*C-U-A^2*b) (2*B*C-V-A^2*c) (C^2-W-A^2*d) (by
      intro i; have g := f i; change (y i)^2=_ at g; rw [h] at g; linear_combination g-A^2*vanish i)
    by_cases a0 : A=0
    · left; have b0 : B≠0 := by
        intro zz
        have eq01 : y 0=y 1 := by rw [h,h,a0,zz]; ring
        have z := sep eq01
        exact (by decide : (0:Fin 4)≠1) z
      exact ⟨B,b0,C,fun i ↦ by simpa [a0] using h i⟩
    · right; have b0 : B=0 := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) a0)
      exact ⟨A,a0,C,fun i ↦ by simpa [b0,sq] using h i⟩
  · rintro (⟨u,nu,v,h⟩|⟨u,nu,v,h⟩)
    · rw [funext h,affine _ _ _ nu]
    · have si : Function.Injective sq := by intro i j e; apply sep; rw [h,h,e]
      have no := distinct.mp si
      have cc : c=(x 0+x 1)*(x 0+x 2)*(x 1+x 2) := by
        dsimp [c]
        linear_combination -(x 0*x 1+x 0*x 2+x 1*x 2)*center
      have nz : c≠0 := cc ▸ mul_ne_zero (mul_ne_zero (no 0 1 (by decide)) (no 0 2 (by decide)))
          (no 1 2 (by decide))
      rw [funext h,affine _ _ _ nu]; ext w; rw [mem_code_three,mem_code_three]; constructor
      · rintro ⟨A,B,C,e⟩; refine ⟨B-A*b,-A*c,C-A*d,?_⟩
        intro i; rw [e]; dsimp [sq]; linear_combination A*vanish i
      · rintro ⟨A,B,C,e⟩; refine ⟨-B/c,A-B*b/c,C-B*d/c,?_⟩
        intro i; rw [e]; dsimp [sq]; field_simp [nz]; linear_combination B*vanish i

end Cslib.CodingTheory.ReedSolomon.FourKeyQuadraticChartPartners
