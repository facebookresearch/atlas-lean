/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Three real fibers of a quadratic cover of the affine line

## References

* A. Sutherland, *18.785 Number Theory I*, Fall 2025, Lecture 5, Example 5.40.
-/

namespace QuadraticAlgebra
open Polynomial
private abbrev cover := QuadraticAlgebra ℝ[X] (X^3+3*X) 0
private abbrev fib (x : ℝ) := QuadraticAlgebra ℝ (x^3+3*x) 0
private noncomputable def spec (x : ℝ) : cover →+* fib x where
  toFun z := ⟨z.re.eval x,z.im.eval x⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' a b := by ext <;> simp [re_mul,im_mul]
  map_add' a b := by ext <;> simp

private lemma ker_spec (x : ℝ) : RingHom.ker (spec x) =
    Ideal.span {(QuadraticAlgebra.C (X - C x) : cover)} := by
  ext z; rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro e
    have h₁ := congrArg re e; have h₂ := congrArg im e
    obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show z.re.IsRoot x from h₁)
    obtain ⟨v,hv⟩ := dvd_iff_isRoot.mpr (show z.im.IsRoot x from h₂)
    exact ⟨⟨u,v⟩,by ext <;> simp [re_mul,im_mul,hu,hv]⟩
  · rintro ⟨b,rfl⟩; rw [map_mul]; suffices spec x (QuadraticAlgebra.C (X - C x)) = 0 by
                        rw [this,zero_mul]
    ext <;> simp [spec]

private noncomputable def spl : fib 1 ≃ₐ[ℝ] ℝ × ℝ :=
  AlgEquiv.ofCommutes {
    toFun z := (z.re+2*z.im,z.re-2*z.im)
    invFun p := ⟨(p.1+p.2)/2,(p.1-p.2)/4⟩
    left_inv _ := by ext <;> dsimp <;> ring
    right_inv _ := by apply Prod.ext <;> dsimp <;> ring
    map_add' _ _ := by apply Prod.ext <;> dsimp <;> ring
    map_mul' _ _ := by apply Prod.ext <;> dsimp <;> ring } fun r => by
    change (r + 2 * 0, r - 2 * 0) = (r, r)
    simp

private noncomputable def inert : fib (-1) ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofCommutes {
    toFun z := ⟨z.re,2*z.im⟩
    invFun z := ⟨z.re,z.im/2⟩
    left_inv _ := by ext <;> dsimp; ring
    right_inv _ := by apply Complex.ext <;> dsimp; ring
    map_add' _ _ := by apply Complex.ext <;> dsimp; ring
    map_mul' x y := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring } fun r => by apply Complex.ext <;> simp

private noncomputable def ram : fib 0 ≃ₐ[ℝ] DualNumber ℝ :=
  AlgEquiv.ofCommutes {
    toFun z := (z.re,z.im)
    invFun z := ⟨z.fst,z.snd⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_mul' x y := by
      apply TrivSqZeroExt.ext
      · change x.re*y.re+(0^3+3*0)*x.im*y.im=x.re*y.re; ring
      · refine Eq.trans ?_ (DualNumber.snd_mul ((x.re,x.im) : DualNumber ℝ)
          ((y.re,y.im) : DualNumber ℝ)).symm
        change x.re*y.im+x.im*y.re+0*x.im*y.im=x.re*y.im+x.im*y.re; ring } fun _ => rfl

/-- **Specialization of the real cubic cover by a linear fiber ideal.**
For $B=\mathbb R[X,Y]/(Y^2-X^3-3X)$ and $t\in\mathbb R$, evaluation $X\mapsto t$ gives a
surjective real algebra map to $\mathbb R[Y]/(Y^2-t^3-3t)$ with kernel the principal ideal
$(X-t)$. In the quadratic-algebra presentation each element has coordinates $u(X)+v(X)Y$;
the map evaluates both coordinate polynomials.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 5](https://math.mit.edu/classes/18.785/2025/LectureNotes5.pdf), Fall 2025, Example 5.40, pp. 11–12. The general coefficient-evaluation presentation is derived here. -/
public theorem real_cubic_cover_specialize (t : ℝ) :
    let B := QuadraticAlgebra ℝ[X] (X ^ 3 + 3 * X) 0
    ∃ e : B →+* QuadraticAlgebra ℝ (t ^ 3 + 3 * t) 0, Function.Surjective e ∧
      RingHom.ker e = Ideal.span {QuadraticAlgebra.C (X - C t)} ∧
      ∀ u v : ℝ[X], e ⟨u, v⟩ = ⟨u.eval t, v.eval t⟩ := by
  refine ⟨spec t,?_,ker_spec t,fun _ _ => rfl⟩
  rintro ⟨u,v⟩; exact ⟨⟨C u,C v⟩,by ext <;> simp [spec]⟩

/-- **Split, inert and nonreduced real fibers of the cubic cover.**
For $Y^2=X^3+3X$, the real fiber algebras at $X=1,-1,0$ are respectively isomorphic to
$\mathbb R\times\mathbb R$, $\mathbb C$, and the dual numbers
$\mathbb R[\varepsilon]/(\varepsilon^2)$.
In order, $Y$ maps to $(2,-2)$, $2i$, and $\varepsilon$, which is nonzero and squares to zero.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 5](https://math.mit.edu/classes/18.785/2025/LectureNotes5.pdf), Fall 2025, Example 5.40, pp. 11–12. The three algebra isomorphisms make the fiber descriptions explicit. -/
public theorem real_cubic_cover_three_fibers :
    let F := fun t : ℝ => QuadraticAlgebra ℝ (t ^ 3 + 3 * t) 0
    ∃ (s : F 1 ≃ₐ[ℝ] ℝ × ℝ) (i : F (-1) ≃ₐ[ℝ] ℂ) (r : F 0 ≃ₐ[ℝ] DualNumber ℝ),
      s ⟨0,1⟩ = (2,-2) ∧ i ⟨0,1⟩ = 2 * Complex.I ∧ r ⟨0,1⟩ = DualNumber.eps ∧
        r ⟨0,1⟩ ≠ 0 ∧ r ⟨0,1⟩ ^ 2 = 0 := by
  refine ⟨spl,inert,ram,?_,?_,rfl,?_,?_⟩
  · change ((0+2*1 : ℝ),(0-2*1 : ℝ)) = _; norm_num
  · apply Complex.ext <;> simp [inert,Complex.mul_re,Complex.mul_im]
  · intro h; exact one_ne_zero (congrArg TrivSqZeroExt.snd h : (1 : ℝ) = 0)
  · exact DualNumber.eps_pow_two

end QuadraticAlgebra
