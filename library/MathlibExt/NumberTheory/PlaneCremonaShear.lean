/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# A plane Cremona transformation not induced by a projective matrix

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 3.1(c).
-/

namespace MvPolynomial
private abbrev P := MvPolynomial (Fin 2) ℂ
private noncomputable def shear (a : ℂ) : P →ₐ[ℂ] P := aeval ![X 0,X 1+C a*X 0^2]
private lemma comp_shear (a : ℂ) : (shear (-a)).comp (shear a) = AlgHom.id ℂ P := by
  ext i; fin_cases i <;> simp [shear]
private abbrev Fr := FractionRing P

/-- **A plane Cremona shear is not projective linear.**
On $\mathbb C(X,Y)$ the substitution $(X,Y)\mapsto(X,Y+X^2)$ is a field automorphism.
No projective matrix gives these two affine coordinates: indeed there are no three linear
forms with a common nonzero denominator giving the two images. The coefficients in the
linear forms below are ordered as the coefficients of $X,Y,1$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10, Example 3.1(c), p. 35, states that the projective-linear action is not surjective. The explicit shear and its verification are derived here. -/
public theorem plane_cremona_shear_not_projective_linear :
    let P := MvPolynomial (Fin 2) ℂ
    let L := FractionRing P
    let x : L := algebraMap P L (X 0); let y : L := algebraMap P L (X 1)
    let row := fun a b c : ℂ => algebraMap ℂ L a*x + algebraMap ℂ L b*y + algebraMap ℂ L c
    ∃ σ : L ≃ₐ[ℂ] L, σ x = x ∧ σ y = y+x^2 ∧
      ¬ ∃ a b c d e f g h i, row g h i ≠ 0 ∧
        σ x = row a b c / row g h i ∧ σ y = row d e f / row g h i := by
  intro _ _ x y row
  let s : P ≃ₐ[ℂ] P := AlgEquiv.ofAlgHom (shear 1) (shear (-1))
    (by simpa using comp_shear (-1)) (comp_shear 1)
  let σ : Fr ≃ₐ[ℂ] Fr := IsFractionRing.algEquivOfAlgEquiv s
  have acts (j : Fin 2) : σ (algebraMap P Fr (X j)) = algebraMap P Fr (shear 1 (X j)) :=
    IsFractionRing.algEquivOfAlgEquiv_algebraMap s _
  have hx : σ x = x := by rw [show x=algebraMap P Fr (X 0) from rfl,acts]; simp [shear]
  have hy : σ y = y+x^2 := by rw [show y=algebraMap P Fr (X 1) from rfl,acts]; simp [shear,x]; rfl
  refine ⟨σ,hx,hy,?_⟩
  rintro ⟨a,b,c,d,e,f,g,h,i,hn,h₁,h₂⟩; rw [hx] at h₁; rw [hy] at h₂
  let R (a b c : ℂ) : P := C a*X 0+C b*X 1+C c
  have im (a b c : ℂ) : algebraMap P Fr (R a b c) = row a b c := by
    have cc (a : ℂ) : algebraMap P Fr (C a) = algebraMap ℂ Fr a :=
      (IsScalarTower.algebraMap_apply ℂ P Fr a).symm
    simp [R,row,x,y,cc]; rfl
  have p₁ : (X 0 : P)*R g h i=R a b c := (IsFractionRing.injective P Fr) (by
    rw [map_mul,im,im]; exact (eq_div_iff hn).mp h₁)
  have p₂ : (X 1+X 0^2 : P)*R g h i=R d e f := (IsFractionRing.injective P Fr) (by
    rw [map_mul,map_add,map_pow,im,im]; exact (eq_div_iff hn).mp h₂)
  have eqs (u v : ℂ) : u*(g*u+h*v+i)=a*u+b*v+c ∧ (v+u^2)*(g*u+h*v+i)=d*u+e*v+f := by
    exact ⟨by simpa [R] using congrArg (eval ![u,v]) p₁,
      by simpa [R] using congrArg (eval ![u,v]) p₂⟩
  have zero := eqs 0 0; have plus := eqs 1 0; have minus := eqs (-1) 0
  have v := eqs 0 1; have both := eqs 1 1
  have G : g=0 := by linear_combination (plus.1+minus.1-2*zero.1)/2
  have H : h=0 := by linear_combination both.1-plus.1+zero.1-v.1
  have I : i=0 := by linear_combination (plus.2+minus.2-2*zero.2)/2
  apply hn; simp [row,G,H,I]

end MvPolynomial
