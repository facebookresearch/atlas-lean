/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# The cuspidal parametrization is bijective but has no polynomial inverse

## References

* A. Sutherland, *18.782 Introduction to Arithmetic Geometry*, Fall 2013, Lecture 14, Example 14.7.
-/

namespace MvPolynomial
open Polynomial

private noncomputable def cuspEquiv (K : Type*) [Field K] :
    K ≃ {P : K × K // P.2 ^ 2 = P.1 ^ 3} where
  toFun t := ⟨(t^2,t^3),by dsimp; ring⟩
  invFun P := P.val.2/P.val.1
  left_inv t := by by_cases h : t=0 <;> simp [h]; field_simp
  right_inv := by
    rintro ⟨⟨x,y⟩,h⟩; change y^2=x^3 at h
    by_cases hx : x=0
    · subst x; simp at h; subst y; simp
    · apply Subtype.ext; apply Prod.ext <;> simp <;> field_simp
      · exact h
      · linear_combination y*h

private noncomputable def substCusp (K : Type*) [Field K] : MvPolynomial (Fin 2) K →+* K[X] :=
  eval₂Hom Polynomial.C ![Polynomial.X^2, Polynomial.X^3]

private lemma coeff_linear_zero {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    ((substCusp K) f).coeff 1 = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [substCusp]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i _ =>
    rw [map_mul]; fin_cases i <;> simp [substCusp,Polynomial.coeff_mul_X_pow']

/-- **The cusp parametrization has no polynomial inverse on geometric points.**
Over an algebraically closed field $K$, the map $t\mapsto(t^2,t^3)$ is a bijection from
$K$ to the affine cusp $y^2=x^3$. Its inverse is $y/x$ away from the origin and zero at the
origin. No polynomial $f\in K[X,Y]$ satisfies $f(t^2,t^3)=t$ for every $t\in K$.

Source: A. Sutherland, [*18.782 Introduction to Arithmetic Geometry*, Lecture 14](https://math.mit.edu/classes/18.782/2013fa/LectureNotes14.pdf), Fall 2013, Example 14.7, pp. 2–3. -/
public theorem cuspidal_parametrization_no_polynomial_inverse
    (K : Type*) [Field K] [IsAlgClosed K] :
    (∃ e : K ≃ {P : K × K // P.2 ^ 2 = P.1 ^ 3},
      (∀ t, (e t).val = (t ^ 2,t ^ 3)) ∧
      ∀ P, e.symm P = P.val.2 / P.val.1) ∧
      ¬ ∃ f : MvPolynomial (Fin 2) K, ∀ t : K, eval ![t ^ 2,t ^ 3] f = t := by
  refine ⟨⟨cuspEquiv K,fun _ => rfl,fun _ => rfl⟩,?_⟩
  rintro ⟨f,hf⟩
  have h : substCusp K f = Polynomial.X := by
    apply Polynomial.funext; intro t; rw [Polynomial.eval_X]
    change Polynomial.evalRingHom t (eval₂Hom _ _ f) = _
    rw [map_eval₂Hom]; convert hf t using 2
    ext i
    · simp
    · fin_cases i <;> simp
  have hz := coeff_linear_zero f; rw [h,Polynomial.coeff_X_one] at hz; exact one_ne_zero hz

end MvPolynomial
