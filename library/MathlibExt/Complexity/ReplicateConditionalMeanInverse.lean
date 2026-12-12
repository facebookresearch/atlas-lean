/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Set
open scoped BigOperators

/-- **One proxy histogram and a second proxy’s conditional means identify a hidden count.**
Add count errors $U,V$ to a common nonnegative latent count $H$, with $H,U,V$ mutually
independent, $H,U$ finitely supported and $V$ of finite mean. Write $F,G$ for the generating
polynomials of $H,U$ respectively, and $c$ for the mean of $V$. The first proxy histogram
is $FG$; its mass in each bin multiplied
by the second proxy’s conditional mean has polynomial $(XF'+cF)G$. These two tables
determine $F,G,c$ when both counts can be zero. Polynomials are normalized at one and
positive on the positive real axis, as holds for nonempty probability laws. The second
error law beyond its mean is not asserted identifiable.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
recovery of a shared hidden count from one proxy law and a conditional first moment of another
is proved here. -/
theorem replicate_conditional_mean_inverse (F G P Q : ℝ[X]) (c d : ℝ)
    (f0 : 0 < F.eval 0) (g0 : 0 < G.eval 0)
    (pp : ∀ x > 0, 0 < P.eval x) (f1 : F.eval 1 = 1) (p1 : P.eval 1 = 1) :
    let T := fun (f g : ℝ[X]) (m : ℝ) => (X*f.derivative+C m*f)*g
    (F*G=P*Q ∧ T F G c=T P Q d) ↔ F=P ∧ G=Q ∧ c=d := by
  intro T; refine ⟨fun ⟨first,second⟩ => ?_,?_⟩
  · have at0 := congrArg (Polynomial.eval 0) first
    simp only [eval_mul] at at0
    have sec0 := congrArg (Polynomial.eval 0) second
    simp only [T,eval_mul,eval_add,eval_X,zero_mul,eval_C,zero_add] at sec0
    have cd : c=d := by
      apply mul_right_cancel₀ (mul_pos f0 g0).ne'
      calc c*(F.eval 0*G.eval 0)=(c*F.eval 0)*G.eval 0 := by ring
        _=(d*P.eval 0)*Q.eval 0 := sec0
        _=d*(F.eval 0*G.eval 0) := by rw [at0]; ring
    subst d
    have nt : G≠0 := by intro e; rw [e,eval_zero] at g0; linarith
    have prod : F.derivative*G=P.derivative*Q := by
      apply mul_left_cancel₀ (X_ne_zero (R := ℝ)); dsimp only [T] at second
      linear_combination second-C c*first
    have logder : F.derivative*P=P.derivative*F := by
      apply mul_right_cancel₀ nt; linear_combination P*prod-P.derivative*first
    let R := fun x : ℝ => F.eval x/P.eval x
    have dif x (hx : 0<x) : HasDerivAt R 0 x := by
      have h := (F.hasDerivAt x).div (P.hasDerivAt x) (pp x hx).ne'
      have eq := congrArg (Polynomial.eval x) logder; simp only [eval_mul] at eq
      convert h using 1
      rw [show F.derivative.eval x*P.eval x-F.eval x*P.derivative.eval x=0 by
        linarith only [eq],zero_div]
    have eq x (hx : 0<x) : F.eval x=P.eval x := by
      have v := IsOpen.is_const_of_deriv_eq_zero (s := Ioi (0:ℝ)) isOpen_Ioi isPreconnected_Ioi
        (fun x hx => (dif x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (dif x hx).deriv) (show (1:ℝ)∈Ioi 0 from zero_lt_one) hx
      change F.eval 1/P.eval 1=F.eval x/P.eval x at v; rw [f1,p1,div_self one_ne_zero] at v
      exact (div_eq_one_iff_eq (pp _ hx).ne').mp v.symm
    have same : F=P :=
      F.eq_of_infinite_eval_eq P ((Set.Ioi_infinite (0:ℝ)).mono (fun x hx => eq x hx))
    have nf : F≠0 := by intro h; rw [h,eval_zero] at f0; linarith
    rw [←same] at first; exact ⟨same,mul_left_cancel₀ nf first,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; simp

end MathlibExt.Probability
