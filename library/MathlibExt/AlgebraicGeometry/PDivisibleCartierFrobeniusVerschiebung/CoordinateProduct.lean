/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.CoordinateFrobenius

/-!
# The product of the two coordinate maps

Let `R` be a commutative ring of prime characteristic `p`, and take scalar extension along
its Frobenius. Suppose `F : X ⟶ X⁽ᵖ⁾` and `V : X⁽ᵖ⁾ ⟶ X` are natural in the finite locally free
commutative group scheme `X`, `F` projects to absolute Frobenius, and the Cartier dual of `V` is
`F` on the dual under base change. For a finite projective bicommutative Hopf algebra `A`,
the Verschiebung pullback `A → A⁽ᵖ⁾` followed by the Frobenius pullback
`A⁽ᵖ⁾ → A` is the convolution `p`-th power of the identity of `A`.
-/

public noncomputable section

namespace MathlibExt.CartierFV

open _root_.CategoryTheory Opposite WithConv
open FiniteLocallyFreeBicommutativeHopfAlgCat FiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The Cartier base-change comparison along the given endomorphism. -/
abbrev endDual (σ : R →+* R) := @finiteDualChange R R _ _ σ.toAlgebra
/-- The finite-dual comparison on Hopf algebras along the given endomorphism. -/
abbrev endDualHopf (σ : R →+* R) := @hopfDualChange R R _ _ σ.toAlgebra

/-- The algebraic coordinate maps of the geometric Frobenius and its normalized dual
multiply to the convolution power of the identity. -/
theorem coordinateProduct (σ : R →+* R) (hs : ∀ r, σ r = r ^ p)
    (F : 𝟭 (Groups R) ⟶ endPull σ) (V : endPull σ ⟶ 𝟭 (Groups R))
    (hF : RelativeOver p (_root_.AlgebraicGeometry.Spec.map (CommRingCat.ofHom σ)) F)
    (hV : ∀ X : Groups R, (cartierDualFunctor R).map (V.app X).op =
      F.app (cartierDual R X) ≫ (endDual σ).hom.app (op X)) (A : Hopf R) :
    coordV (geom R).functor (endExtend σ) (endPull σ) (endRealized σ) V A ≫
      coordF (geom R).functor (endExtend σ) (endPull σ) (endRealized σ) F A = hopfPower p A := by
  let E := (geom R).functor
  let t := endRealized σ
  let b := endDualHopf σ
  let v := coordV E (endExtend σ) (endPull σ) t V A
  let f := coordF E (endExtend σ) (endPull σ) t F (dual A)
  have w := coord_transpose E (endExtend σ) (endPull σ) t (cartierDualFunctor R)
    dualFunctor (dualSpec R) b F V A
    ((hV (E.obj (op A))).trans
      (congrArg (F.app _ ≫ ·) (@finiteDualChange_spec R R _ _ σ.toAlgebra A)))
  apply hopfProduct p A σ hs _ _ (coordF_power p σ F hF A)
  intro φ a
  let y := coordinateInclusion σ (dual A) φ
  have hz := congrArg (fun m : (endExtend σ).obj (dual A) ⟶ dual A =>
    (toBialgHom m y).ofConv a) w
  have heval : (extendFunctional σ A φ).ofConv (toBialgHom v a) = (toBialgHom f y).ofConv a :=
    (ConvolutionDual.map_apply_apply R (toBialgHom v) (extendFunctional σ A φ) a).symm.trans hz
  exact heval.trans (congrArg (fun q : ConvolutionDual R A => q.ofConv a)
    (coordF_power p σ F hF (dual A) φ))

end MathlibExt.CartierFV
