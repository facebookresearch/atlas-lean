/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

/-!
# Restricting a trivial framed torsor along the diagonal algebra map

For the diagonal `𝔽_p → 𝔽_p × 𝔽_p`, the test applies the restriction functor to the trivial
framed torsor. It checks equality of the resulting integral action with the integral regular
action on the Witt disc of the product algebra.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.WittDiscTorsorModels
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.CategoryTheory.SheafTorsorGroupoids

private def primeField (p : ℕ) [Fact p.Prime] : PerfectAlgebra p (ZMod p) :=
  ⟨CommAlgCat.of (ZMod p) (ZMod p), by
    refine ⟨CharP.cast_eq_zero (ZMod p) p, ?_⟩
    change Function.Bijective (fun x : ZMod p ↦ x ^ p)
    simp only [ZMod.pow_card]
    exact Function.bijective_id⟩

private def productAlgebra (p : ℕ) [Fact p.Prime] : PerfectAlgebra p (ZMod p) :=
  ⟨CommAlgCat.of (ZMod p) (ZMod p × ZMod p), by
    refine ⟨Prod.ext (CharP.cast_eq_zero (ZMod p) p) (CharP.cast_eq_zero (ZMod p) p), ?_⟩
    change Function.Bijective (fun x : ZMod p × ZMod p ↦ x ^ p)
    simp only [Prod.pow_def, ZMod.pow_card]
    exact Function.bijective_id⟩

private def diagonal (p : ℕ) [Fact p.Prime] : primeField p ⟶ productAlgebra p :=
  ObjectProperty.homMk (CommAlgCat.ofHom ((AlgHom.id _ _).prod (AlgHom.id _ _)))

variable {B : Type} [CommRing B] (G : Over (Spec (.of B))) [GrpObj G]

private def trivialTorsor (X : Over (Spec (.of B))) : Torsors B G X := by
  let P := regularAction B G X
  refine ⟨⟨P, ?_, ?_⟩⟩
  · let s : (⊤_ _) ⟶ P.sheaf := ObjectProperty.homMk
      { app := fun T ↦ ↾fun _ ↦ (1 : (groupSheaf B G X).obj.obj T)
        naturality := by
          intro U V f
          apply ConcreteCategory.hom_ext
          intro _
          exact (map_one ((groupSheaf B G X).obj.map f).hom).symm }
    have hs : Epi (s ≫ terminal.from P.sheaf) := by
      rw [terminal.hom_ext (s ≫ terminal.from P.sheaf) (𝟙 _)]
      infer_instance
    exact epi_of_epi s _
  · have hp (T : (Over X)ᵒᵖ) : IsIso ((actionPair _ _ P).app T) := by
      apply (isIso_iff_bijective _).2
      exact (Equiv.prodShear (Equiv.refl _) (fun x : (groupSheaf B G X).obj.obj T ↦
        Equiv.mulLeft x)).bijective
    exact NatIso.isIso_of_isIso_app _

private def trivialFrame {X Y : Over (Spec (.of B))} (a : Y ⟶ X) : FramedGroupoid B G a :=
  ⟨trivialTorsor G X, ⟨PUnit.unit⟩, Iso.refl _⟩

open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open WantedExt.AlgebraicGeometry.WittDiscQuotient

-- Restricting the integral action of the explicitly framed regular torsor gives the regular
-- action on the new disc, not just an unspecified torsor isomorphic to it.
private theorem pullTrivial {X Y A E : Over (Spec (.of B))} (a : A ⟶ X) (b : E ⟶ Y)
    (i : Y ⟶ X) (t : E ⟶ A) (w : yoneda.map b ≫ yoneda.map i = yoneda.map t ≫ yoneda.map a) :
    (((MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.nativeFunctor G a b i t w).obj
      (trivialFrame G a)).fst.of.obj) = regularAction B G Y := rfl

open MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

-- Test the construction on the nonidentity diagonal Fₚ → Fₚ × Fₚ.
example (p : ℕ) [Fact p.Prime] [IsDomain B] [Algebra (WittVector p (ZMod p)) B]
    (pi : B) (C : CoefficientData p (ZMod p) B pi) [IsAffineHom G.hom]
    [LocallyOfFinitePresentation G.hom] [Smooth G.hom] [GeometricallyConnected G.hom] :
    let D := framedTorsorRestrictionData p (ZMod p) B pi C G
    let P := trivialFrame G (localization p (ZMod p) B pi (primeField p))
    ((D.map (diagonal p)).functor.obj P).fst.of.obj =
      regularAction B G (integralTest p (ZMod p) B (productAlgebra p)) := by
  change (((discFramedMap pi G (diagonal p)).functor.obj _).fst.of.obj) = _
  rw [discFramedMap_functor]
  exact pullTrivial G _ _ _ _ (discSquare pi (diagonal p))
