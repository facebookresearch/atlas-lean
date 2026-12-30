/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.RealizedChange
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.DualExtension

/-!
# Finite Cartier duality commutes with base change on affine group schemes

For a homomorphism of commutative rings `R → S`, extending scalars commutes naturally with
taking the convolution dual of a finite projective bicommutative Hopf algebra. Equivalently,
for a finite locally free commutative group scheme over `Spec R`, the pullback of its Cartier
dual to `Spec S` is canonically isomorphic to the Cartier dual of its pullback.
-/

@[expose] public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open scoped TensorProduct CategoryTheory.Obj
open FiniteLocallyFreeBicommutativeHopfAlgCat
open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable (R S : Type) [CommRing R] [CommRing S]

variable [Algebra R S]

private theorem dualNatural {H K : Hopf R} (f : H ⟶ K) (x : S ⊗[R] ConvolutionDual R K)
    (z : S ⊗[R] H) :
    (dualBaseChange S H ((Bialgebra.TensorProduct.map (BialgHom.id S S)
      (ConvolutionDual.map R (toBialgHom f))) x)).ofConv z =
    (dualBaseChange S K x).ofConv
      ((Bialgebra.TensorProduct.map (BialgHom.id S S) (toBialgHom f)) z) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, ha, hb]
  | tmul s φ =>
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul t a =>
      rw [Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.map_tmul,
        dualBaseChange_tmul, dualBaseChange_tmul, ConvolutionDual.map_apply_apply]
      rfl

/-- On finite Hopf algebras the scalar extension of a transpose is the transpose of the
scalar extension, under the canonical base-change isomorphism. -/
def hopfDualChange : dualFunctor ⋙ extendHopf R S ≅ (extendHopf R S).op ⋙ dualFunctor :=
  NatIso.ofComponents (fun X =>
    ObjectProperty.isoMk (finiteLocallyFreeBicommutativeHopfAlgProperty S)
      (_root_.CommHopfAlgCat.isoMk (dualBaseChange (R := R) S X.unop))) (by
    intro X Y g
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro x
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro z
    change _ = (ConvolutionDual.map S (toBialgHom ((extendHopf R S).map g.unop))
      (dualBaseChange (R := R) S X.unop x)).ofConv z
    exact (dualNatural R S g.unop x z).trans
      (ConvolutionDual.map_apply_apply S (toBialgHom ((extendHopf R S).map g.unop))
        (dualBaseChange (R := R) S X.unop x) z).symm)

open Functor FiniteLocallyFreeCommAffineGroupSchemeCat

/-- Realizing a dual Hopf algebra is naturally isomorphic to dualizing its realization. -/
def dualSpec (R : Type) [CommRing R] : (geom R).rightOp.functor ⋙ cartierDualFunctor R ≅
    (dualFunctor (k := R)).rightOp ⋙ (geom R).functor :=
  isoWhiskerRight (geom R).rightOp.unitIso.symm ((dualFunctor (k := R)).rightOp ⋙ (geom R).functor)

/-- The dual comparison on spectra: use the coordinate base-change isomorphism between the
pullback comparisons on the two sides. -/
def specDualSquare : (geom R).rightOp.functor ⋙ (cartierDualFunctor R ⋙
    pullGroups R S (baseSpecMap R S)) ≅ (geom R).rightOp.functor ⋙
    ((pullGroups R S (baseSpecMap R S)).op ⋙ cartierDualFunctor S) := by
  let P := pullGroups R S (baseSpecMap R S)
  let B := extendHopf R S
  let t := realizedChange R S
  let b := hopfDualChange R S
  let j : (geom R).rightOp.functor ⋙ P.op ≅ B ⋙ (geom S).rightOp.functor :=
    { hom := t.hom.rightOp, inv := t.inv.rightOp }
  let h : (dualFunctor (k := R)).rightOp ⋙ B.op ≅ B ⋙ (dualFunctor (k := S)).rightOp :=
    { hom := b.inv.rightOp, inv := b.hom.rightOp }
  exact isoWhiskerRight (dualSpec R) P ≪≫ isoWhiskerLeft (dualFunctor (k := R)).rightOp t.symm ≪≫
    isoWhiskerRight h (geom S).functor ≪≫ isoWhiskerLeft B (dualSpec S).symm ≪≫
    isoWhiskerRight j.symm (cartierDualFunctor S)

/-- On finite locally free commutative group schemes, pulling back the Cartier dual is
naturally isomorphic to taking the Cartier dual of the pullback. -/
def finiteDualChange : cartierDualFunctor R ⋙ pullGroups R S (baseSpecMap R S) ≅
    (pullGroups R S (baseSpecMap R S)).op ⋙ cartierDualFunctor S :=
  ((whiskeringLeft _ _ _).obj (geom R).rightOp.functor).preimageIso (specDualSquare R S)

/-- Evaluation of the geometric comparison on a Hopf spectrum. -/
theorem finiteDualChange_spec (A : Hopf R) :
    (finiteDualChange R S).hom.app (op ((geom R).functor.obj (op A))) =
      (specDualSquare R S).hom.app A :=
  congrArg (fun z => NatTrans.app z A)
    (((whiskeringLeft _ _ _).obj (geom R).rightOp.functor).map_preimage (specDualSquare R S).hom)

end MathlibExt.CartierFV
