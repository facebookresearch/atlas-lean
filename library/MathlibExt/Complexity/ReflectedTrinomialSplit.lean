/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial

/-- **Reflecting an asymmetric three-bin summand identifies both independent grid laws.**
Observe the generating polynomial of a sum twice, reversing the three possible positions
of its second summand on the second occasion. The first summand has the same nonzero
polynomial in both experiments. Unequal masses at the outer positions of the three-bin
law suffice for complete identification. A strictly positive symmetric three-bin law,
by contrast, can exchange places with a different symmetric factor undetected.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Propositions 1.25 and 1.26, p. 30, discuss convolution on the cube. The
summand identification from forward and reflected finite-grid convolutions is proved here. -/
theorem reflected_trinomial_split (F G : ℝ[X]) (nf : F ≠ 0) (a b c A B C' : ℝ)
    (pa : 0 < a) (sum : a + b + c = 1) (tot : A + B + C' = 1) (ne : a ≠ c) :
    let P := fun a b c : ℝ => C a+C b*X+C c*X^2
    ((F*P a b c=G*P A B C' ∧ F*P c b a=G*P C' B A) ↔ F=G ∧ a=A ∧ b=B ∧ c=C') ∧
      ∃ u v : ℝ[X],u≠v ∧ u*P (1/4) (1/2) (1/4)=v*P (1/3) (1/3) (1/3) := by
  intro P
  have val a b c t : (P a b c).eval t=a+b*t+c*t^2 := by simp [P]
  constructor
  · constructor
    · rintro ⟨x,y⟩
      have cross : P a b c*P C' B A=P c b a*P A B C' := by
        apply mul_left_cancel₀ nf
        rw [←mul_assoc,x,mul_assoc,mul_comm (P A B C'),←mul_assoc,←y,mul_assoc]
      have at0 := congrArg (fun z : ℝ[X] => z.eval 0) cross
      have at2 := congrArg (fun z : ℝ[X] => z.eval 2) cross
      simp only [eval_mul,val,mul_zero,zero_pow (by decide : 2≠0),add_zero] at at0
      simp only [eval_mul,val] at at2
      let k := A/a; have ak : A=k*a := (div_mul_cancel₀ _ pa.ne').symm
      have ck : C'=k*c := by apply mul_left_cancel₀ pa.ne'; rw [ak] at at0; linear_combination at0
      rw [ak,ck] at at2 tot
      have eq : B=k*b := by apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination -at2/6
      rw [eq] at tot; have one : k=1 := by linear_combination tot-k*sum
      have endA : A=a := by rw [ak,one,one_mul]
      have endB : B=b := by rw [eq,one,one_mul]
      have endC : C'=c := by rw [ck,one,one_mul]
      rw [endA,endB,endC] at x
      have nz : P a b c≠0 := by
        intro zero; have z := congrArg (fun f : ℝ[X] => f.eval 0) zero
        exact pa.ne' (by simpa [val] using z)
      exact ⟨mul_right_cancel₀ nz x,endA.symm,endB.symm,endC.symm⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · refine ⟨P (1/3) (1/3) (1/3),P (1/4) (1/2) (1/4),?_,mul_comm _ _⟩
    intro eq; have z := congrArg (fun f : ℝ[X] => f.eval 0) eq; norm_num [val] at z

end MathlibExt.Probability
