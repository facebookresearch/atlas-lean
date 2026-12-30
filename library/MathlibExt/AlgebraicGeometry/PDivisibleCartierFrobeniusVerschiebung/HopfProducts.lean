/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.FiniteChange
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.Coordinates
import MathlibExt.Algebra.Module.FiniteDualFrame

/-!
# Convolution products of relative Frobenius and its Cartier transpose

Let `A` be a finite projective bicommutative Hopf algebra over a commutative ring `R` of
prime characteristic `p`, and `A⁽ᵖ⁾` its scalar extension along Frobenius. For Hopf maps
`F : A⁽ᵖ⁾ → A` and `V : A → A⁽ᵖ⁾`, suppose `F(1 ⊗ a) = a ^ p` and that every extended
functional `φ` takes `V(a)` to the convolution power `φ ^ p` evaluated at `a`. Then `F ∘ V`
is the convolution `p`-th power of the identity of `A`.
-/

public noncomputable section

namespace MathlibExt.CartierFV

open CategoryTheory Opposite WithConv TensorProduct
open FiniteLocallyFreeBicommutativeHopfAlgCat
open scoped TensorProduct _root_.Coalgebra

variable {R S : Type} [CommRing R] [CommRing S]

/-- Coordinate inclusion into scalar extension along a specified ring homomorphism. -/
@[expose] def coordinateInclusion (σ : R →+* S) (A : Hopf R) :
    A →+* (@extendHopf R S _ _ σ.toAlgebra).obj A :=
  let _scalar : Algebra R S := σ.toAlgebra
  (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom

/-- The finite-dual functionals, extended to the scalar extension along `σ`. -/
@[expose] def extendFunctional (σ : R →+* S) (A : Hopf R) (φ : ConvolutionDual R A) :
    ConvolutionDual S ((@extendHopf R S _ _ σ.toAlgebra).obj A) :=
  let _scalar : Algebra R S := σ.toAlgebra
  dualBaseChange (R := R) S A ((1 : S) ⊗ₜ[R] φ)

private theorem eval_include (σ : R →+* S) (A : Hopf R) (φ : ConvolutionDual R A) (a : A) :
    (extendFunctional σ A φ).ofConv (coordinateInclusion σ A a) = σ (φ.ofConv a) := by
  let _scalar : Algebra R S := σ.toAlgebra
  change (dualBaseChange S A ((1 : S) ⊗ₜ[R] φ)).ofConv ((1 : S) ⊗ₜ[R] a) = _
  rw [dualBaseChange_tmul, one_mul, mul_one]
  rfl

/-- The original functionals, extended to the new base, separate points of the tensor product. -/
theorem extended_separate (σ : R →+* S) (A : Hopf R)
    {x y : (@extendHopf R S _ _ σ.toAlgebra).obj A}
    (h : ∀ φ : ConvolutionDual R A, (extendFunctional σ A φ).ofConv x =
      (extendFunctional σ A φ).ofConv y) : x = y := by
  let _scalar : Algebra R S := σ.toAlgebra
  let B := (extendHopf R S).obj A
  apply (ConvolutionDual.evalBialgEquiv S B).injective
  apply WithConv.ext
  ext ψ
  change (ConvolutionDual.evalBialgEquiv S B x).ofConv ψ =
    (ConvolutionDual.evalBialgEquiv S B y).ofConv ψ
  rw [ConvolutionDual.evalBialgEquiv_apply_apply, ConvolutionDual.evalBialgEquiv_apply_apply]
  obtain ⟨z, rfl⟩ := (dualBaseChange S A).surjective ψ
  change (dualBaseChange S A z).ofConv x = (dualBaseChange S A z).ofConv y
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, ofConv_add]
    exact congrArg₂ (· + ·) ha hb
  | tmul s φ =>
    rw [show s ⊗ₜ[R] φ = s • ((1 : S) ⊗ₜ[R] φ) by rw [smul_tmul', smul_eq_mul, mul_one], map_smul]
    exact congrArg (s • ·) (h φ)

variable (p : ℕ) [Fact p.Prime] [CharP R p] (A : Hopf R)

/-- The convolution power of the identity is multiplication by `p` on coordinates. -/
@[expose] def hopfPower : A ⟶ A := ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
  ((toConv (BialgHom.id R A) ^ p).ofConv))

/-- The Frobenius and the transpose of dual Frobenius compose to the convolution power
of the identity. The two hypotheses characterize the maps on pure tensors and functionals. -/
theorem hopfProduct (σ : R →+* R) (hs : ∀ r, σ r = r ^ p)
    (F : (@extendHopf R R _ _ σ.toAlgebra).obj A ⟶ A)
    (V : A ⟶ (@extendHopf R R _ _ σ.toAlgebra).obj A)
    (hF : ∀ a, toBialgHom F (coordinateInclusion σ A a) = a ^ p)
    (hV : ∀ φ a, (extendFunctional σ A φ).ofConv (toBialgHom V a) = (φ ^ p).ofConv a) :
    V ≫ F = hopfPower p A := by
  obtain ⟨k, e, ψ, h⟩ := Module.Finite.exists_dualFrame R A
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro a
  let c (i : Fin k) := (toConv (ψ i) ^ p).ofConv a
  have hv : toBialgHom V a = ∑ i, c i • coordinateInclusion σ A (e i) := by
    apply extended_separate σ A
    intro φ
    rw [hV, map_sum, convPow_frame p e ψ h φ.ofConv a]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, eval_include, hs]
  change toBialgHom F (toBialgHom V a) = (toConv (BialgHom.id R A) ^ p).ofConv a
  rw [hv, map_sum]
  have hp := BialgHom.toLinearMap_convPow (toConv (BialgHom.id R A)) p
  have heq : (toConv (BialgHom.id R A) ^ p).ofConv a =
      (toConv (LinearMap.id : A →ₗ[R] A) ^ p).ofConv a :=
    congrArg (fun q : WithConv (A →ₗ[R] A) => q.ofConv a) hp
  rw [heq, convPow_frame p e ψ h]
  exact Finset.sum_congr rfl fun i _ => (map_smul (toBialgHom F).toLinearMap _ _).trans
    (congrArg (c i • ·) (hF (e i)))

end MathlibExt.CartierFV
