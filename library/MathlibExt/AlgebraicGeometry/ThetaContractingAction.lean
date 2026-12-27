/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ThetaQuotientSources

/-!
# The contracting action on the affine line

We construct the weight-one action of the multiplicative group on the affine line over a
commutative ring, with its coordinate normalization on every scheme over the base.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ThetaQuotientSources

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry.ThetaQuotientSources
open scoped TensorProduct

private lemma coordinate_specMap {A B : Type} [CommRing A] [CommRing B] {Z : Scheme}
    (f : Z ⟶ Spec (.of B)) (φ : CommRingCat.of A ⟶ CommRingCat.of B) (a : A) :
    coordinate (f ≫ Spec.map φ) a = coordinate f (φ a) := by
  simp only [coordinate, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_apply]

private lemma coordinate_tensor {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {Z : Scheme}
    (f : Z ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))) (a : A) (b : B) :
    coordinate (f ≫ (pullbackSpecIso R A B).hom) (a ⊗ₜ[R] b) =
      coordinate (f ≫ pullback.fst _ _) a * coordinate (f ≫ pullback.snd _ _) b := by
  rw [← pullbackSpecIso_hom_fst R A B, ← pullbackSpecIso_hom_snd R A B,
    ← Category.assoc, ← Category.assoc, coordinate_specMap, coordinate_specMap]
  change coordinate _ (a ⊗ₜ[R] b) = coordinate _ (a ⊗ₜ[R] 1) * coordinate _ (1 ⊗ₜ[R] b)
  simp only [coordinate, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    _root_.mul_one, _root_.one_mul]

section

variable (R : Type) [CommRing R]

private def contractingHom : multiplicativeGroup R ⊗ affineLine R ⟶ affineLine R :=
  Over.homMk (contractingMap R) (by
    rw [Over.tensorObj_hom]
    change contractingMap R ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))))
        (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)))
    unfold contractingMap
    erw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      (contractingCoaction R).comp_algebraMap, pullbackSpecIso_hom_base])

private lemma coordinate_contractingMap {Z : Scheme}
    (f : Z ⟶ (multiplicativeGroup R ⊗ affineLine R).left) :
    coordinate (f ≫ contractingMap R) Polynomial.X =
      coordinate (f ≫ (fst (multiplicativeGroup R) (affineLine R)).left) (LaurentPolynomial.T 1) *
        coordinate (f ≫ (snd (multiplicativeGroup R) (affineLine R)).left) Polynomial.X := by
  unfold contractingMap
  erw [← Category.assoc, coordinate_specMap]
  change coordinate (f ≫ (pullbackSpecIso R (LaurentPolynomial R) (Polynomial R)).hom)
    (contractingCoaction R Polynomial.X) = _
  rw [contractingCoaction, Polynomial.aeval_X]
  exact coordinate_tensor (R := R) f (LaurentPolynomial.T 1) (Polynomial.X : Polynomial R)

private lemma coordinate_contractingHom {Z : Over (Spec (.of R))}
    (f : Z ⟶ multiplicativeGroup R ⊗ affineLine R) :
    coordinate (f ≫ contractingHom R).left Polynomial.X =
      coordinate (f ≫ fst _ _).left (LaurentPolynomial.T 1) *
        coordinate (f ≫ snd _ _).left Polynomial.X :=
  coordinate_contractingMap R f.left

private lemma coordinate_groupMul {Z : Over (Spec (.of R))}
    (f : Z ⟶ multiplicativeGroup R ⊗ multiplicativeGroup R) :
    coordinate (f ≫ μ[multiplicativeGroup R]).left (LaurentPolynomial.T 1) =
      coordinate (f ≫ fst _ _).left (LaurentPolynomial.T 1) *
        coordinate (f ≫ snd _ _).left (LaurentPolynomial.T 1) := by
  rw [Over.comp_left, mul_spec_asOver_spec_left]
  erw [← Category.assoc, coordinate_specMap]
  change coordinate (f.left ≫ (pullbackSpecIso R (LaurentPolynomial R) (LaurentPolynomial R)).hom)
    (Coalgebra.comul (R := R) (LaurentPolynomial.T 1 : LaurentPolynomial R)) = _
  rw [LaurentPolynomial.comul_T]
  exact coordinate_tensor (R := R) f.left (LaurentPolynomial.T 1) (LaurentPolynomial.T 1)

private lemma coordinate_groupOne {Z : Over (Spec (.of R))}
    (f : Z ⟶ 𝟙_ (Over (Spec (.of R)))) :
    coordinate (f ≫ η[multiplicativeGroup R]).left (LaurentPolynomial.T 1) = 1 := by
  rw [Over.comp_left, one_spec_asOver_spec_left]
  erw [coordinate_specMap]
  change coordinate (B := R) f.left
    (Coalgebra.counit (R := R) (LaurentPolynomial.T 1 : LaurentPolynomial R)) = 1
  rw [LaurentPolynomial.counit_T]
  exact map_one ((Scheme.ΓSpecIso (.of R)).inv ≫ f.left.appTop).hom

private lemma affineLine_hom_ext {Z : Over (Spec (.of R))} {f g : Z ⟶ affineLine R}
    (h : coordinate f.left Polynomial.X = coordinate g.left Polynomial.X) : f = g := by
  apply Over.OverMorphism.ext
  apply @ext_of_isAffine Z.left (Spec (.of (Polynomial R))) inferInstance f.left g.left
  rw [← cancel_epi (Scheme.ΓSpecIso (.of (Polynomial R))).inv]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    let C : CommRingCat.of R ⟶ CommRingCat.of (Polynomial R) := CommRingCat.ofHom Polynomial.C
    have hw : f.left ≫ Spec.map C = g.left ≫ Spec.map C := (Over.w f).trans (Over.w g).symm
    change coordinate f.left (C r) = coordinate g.left (C r)
    calc
      _ = coordinate (f.left ≫ Spec.map C) r := (coordinate_specMap f.left C r).symm
      _ = coordinate (g.left ≫ Spec.map C) r := congrArg (fun k ↦ coordinate k r) hw
      _ = _ := coordinate_specMap g.left C r
  · exact h

end

set_option warn.classDefReducibility false in
/-- The weight-one contracting action of `𝔾ₘ` on `𝔸¹`. -/
public def contractingAction (R : Type) [CommRing R] : ContractingAction R where
  action :=
    { smul := contractingHom R
      one_smul := by
        change η[multiplicativeGroup R] ▷ affineLine R ≫ contractingHom R =
          (λ_ (affineLine R)).hom
        apply affineLine_hom_ext R
        rw [coordinate_contractingHom, whiskerRight_fst, whiskerRight_snd, coordinate_groupOne,
          _root_.one_mul, leftUnitor_hom]
      mul_smul := by
        change μ[multiplicativeGroup R] ▷ affineLine R ≫ contractingHom R =
          ((α_ (multiplicativeGroup R) (multiplicativeGroup R) (affineLine R)).hom ≫
            (multiplicativeGroup R ◁ contractingHom R)) ≫ contractingHom R
        apply affineLine_hom_ext R
        rw [coordinate_contractingHom, coordinate_contractingHom, whiskerRight_fst,
          coordinate_groupMul, whiskerRight_snd]
        simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, associator_hom_fst]
        rw [← Category.assoc _ (snd _ _) (contractingHom R), coordinate_contractingHom]
        simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd,
          _root_.mul_assoc] }
  map_normalized := rfl
  normalized := by
    intro Z g x h
    change coordinate (pullback.lift g x h ≫ contractingMap R) Polynomial.X = _
    refine (coordinate_contractingMap R (pullback.lift g x h)).trans ?_
    exact congrArg₂ (· * ·)
      (congrArg (fun k : Z ⟶ (multiplicativeGroup R).left ↦ coordinate k (LaurentPolynomial.T 1))
        (pullback.lift_fst g x h))
      (congrArg (fun k : Z ⟶ (affineLine R).left ↦ coordinate k Polynomial.X)
        (pullback.lift_snd g x h))

end WantedExt.AlgebraicGeometry.ThetaQuotientSources
