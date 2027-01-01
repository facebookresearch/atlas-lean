/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Homology.LinearHomCochainPairingHeterogeneous

/-!
# Homogeneous units for module Hom cochains

The cochain pairing is the generic linear Yoneda pairing. Its homogeneous
unit is the counit cochain, and its left and right laws specialize the
heterogeneous unit diagrams. The cycle and cohomology descent remains in
LinearHomCochainPairingHeterogeneousBasic.
-/

open CategoryTheory MonoidalCategory Opposite
noncomputable section
universe u
namespace HomologicalComplex
variable (R : Type u) [CommRing R]
variable (K : ChainComplex (ModuleCat.{u} R) ℕ) (A : ModuleCat.{u} R)
variable [ComonObj K] [MonObj A]

/-- The homogeneous unit is the existing counit cochain with the coefficient unit. -/
public noncomputable abbrev linearHomCochainOne :
    ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X 0 :=
  linearHomCochainUnitOfCounit R K (ComonObj.counit (X := K)) A (MonObj.one (X := A))

@[simp]
public lemma linearHomCochain_d_one :
    (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).d 0 1).hom
        (linearHomCochainOne R K A) = 0 :=
  linearHomCochainUnitOfCounit_d R K (ComonObj.counit (X := K)) A (MonObj.one (X := A))

public noncomputable abbrev linearHomCochainOneHom :
    𝟙_ (ModuleCat.{u} R) ⟶
      ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X 0 :=
  linearHomCochainUnitOfCounitHom R K (ComonObj.counit (X := K)) A (MonObj.one (X := A))

@[simp]
public theorem linearHomCochainOneHom_apply_one :
    (linearHomCochainOneHom R K A).hom 1 =
      ComonObj.counit (X := K).f 0 ≫
        (singleObjXSelf (ComplexShape.down ℕ) 0
          (𝟙_ (ModuleCat.{u} R))).hom ≫ MonObj.one (X := A) := by
  change (1 : R) • linearHomCochainOne R K A = _
  rw [one_smul]
  rfl

@[simp]
public lemma linearHomCochainOneHom_d :
    linearHomCochainOneHom R K A ≫
      ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).d 0 1 = 0 :=
  linearHomCochainUnitOfCounitHom_d R K (ComonObj.counit (X := K)) A (MonObj.one (X := A))

public lemma linearHomCochainOne_coefficient_naturality {B : ModuleCat.{u} R} [MonObj B]
    (f : A ⟶ B) [IsMonHom f] :
    linearHomCochainOne R K A ≫ f = linearHomCochainOne R K B := by
  change ComonObj.counit (X := K).f 0 ≫
      (singleObjXSelf (ComplexShape.down ℕ) 0
        (𝟙_ (ModuleCat.{u} R))).hom ≫ MonObj.one (X := A) ≫ f =
    ComonObj.counit (X := K).f 0 ≫
      (singleObjXSelf (ComplexShape.down ℕ) 0
        (𝟙_ (ModuleCat.{u} R))).hom ≫ MonObj.one (X := B)
  rw [IsMonHom.one_hom]


end HomologicalComplex

namespace HomologicalComplex
universe uUnit
variable (R : Type uUnit) [CommRing R]
variable (A : ModuleCat.{uUnit} R) [MonObj A]
variable (K L : ChainComplex (ModuleCat.{uUnit} R) ℕ) [ComonObj K] [ComonObj L]

public lemma linearHomCochainOne_naturality (f : K ⟶ L) [IsComonHom f] :
    f.f 0 ≫ linearHomCochainOne R L A = linearHomCochainOne R K A := by
  have hc : f.f 0 ≫ ComonObj.counit (X := L).f 0 = ComonObj.counit (X := K).f 0 :=
    HomologicalComplex.congr_hom (IsComonHom.hom_counit f) 0
  change f.f 0 ≫ (ComonObj.counit (X := L).f 0 ≫
      (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ (ModuleCat.{uUnit} R))).hom ≫
        MonObj.one (X := A)) =
    ComonObj.counit (X := K).f 0 ≫
      (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ (ModuleCat.{uUnit} R))).hom ≫
        MonObj.one (X := A)
  rw [← Category.assoc, hc]

end HomologicalComplex

namespace HomologicalComplex
variable (R : Type u) [CommRing R]
variable (K : ChainComplex (ModuleCat.{u} R) ℕ) (A : ModuleCat.{u} R)
variable [ComonObj K] [MonObj A]

private lemma homogeneousComparison_id :
    linearHomCochainComparison R (𝟙 K) (𝟙 A) = 𝟙 (linearHomCochainComplex R K A) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change (K.X n ⟶ A) at φ
  change ((linearYonedaCochainComparison R (ModuleCat.{u} R) (𝟙 K) (𝟙 A)).f n).hom φ = φ
  rw [linearYonedaCochainComparison_f_apply R (ModuleCat.{u} R) (𝟙 K) (𝟙 A) n φ,
    HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

public theorem linearHomCochainPair_one_left (q : ℕ) :
    (linearHomCochainOneHom R K A ⊗ₘ
        𝟙 (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X q)) ≫
      (linearHomCochainGradedPairing R (ComonObj.comul (X := K))
        (MonObj.mul (X := A))).pair 0 q ≫
      (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj
        (op K)).XIsoOfEq (Nat.zero_add q)).hom =
    (λ_ (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X q)).hom := by
  have hΔ : (𝟙 K) ≫ ComonObj.comul (X := K) ≫
      (ComonObj.counit (X := K) ▷ K) ≫ (λ_ K).hom = 𝟙 K := by
    rw [Category.id_comp, ← Category.assoc, ComonObj.counit_comul, Iso.inv_hom_id]
  have hμ : (MonObj.one (X := A) ▷ A) ≫ MonObj.mul (X := A) ≫ 𝟙 A = (λ_ A).hom := by
    simpa only [Category.comp_id] using MonObj.one_mul A
  have h := linearHomCochainPair_left_unit_of_diagrams R
    (ComonObj.comul (X := K)) (ComonObj.counit (X := K)) (𝟙 K)
    (MonObj.one (X := A)) (MonObj.mul (X := A)) (𝟙 A) hΔ hμ q
  rw [homogeneousComparison_id R K A, HomologicalComplex.id_f, Category.id_comp] at h
  rw [MonoidalCategory.tensorHom_id]
  exact h

public theorem linearHomCochainPair_one_right (p : ℕ) :
    (𝟙 (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X p) ⊗ₘ
        linearHomCochainOneHom R K A) ≫
      (linearHomCochainGradedPairing R (ComonObj.comul (X := K))
        (MonObj.mul (X := A))).pair p 0 ≫
      (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj
        (op K)).XIsoOfEq (Nat.add_zero p)).hom =
    (ρ_ (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X p)).hom := by
  have hΔ : (𝟙 K) ≫ ComonObj.comul (X := K) ≫
      (K ◁ ComonObj.counit (X := K)) ≫ (ρ_ K).hom = 𝟙 K := by
    rw [Category.id_comp, ← Category.assoc, ComonObj.comul_counit, Iso.inv_hom_id]
  have hμ : (A ◁ MonObj.one (X := A)) ≫ MonObj.mul (X := A) ≫ 𝟙 A = (ρ_ A).hom := by
    simpa only [Category.comp_id] using MonObj.mul_one A
  have h := linearHomCochainPair_right_unit_of_diagrams R
    (ComonObj.comul (X := K)) (ComonObj.counit (X := K)) (𝟙 K)
    (MonObj.one (X := A)) (MonObj.mul (X := A)) (𝟙 A) hΔ hμ p
  rw [homogeneousComparison_id R K A, HomologicalComplex.id_f, Category.id_comp] at h
  rw [MonoidalCategory.id_tensorHom]
  exact h

public theorem linearHomCochainPair_assoc (p q r : ℕ) :
    (((linearHomCochainGradedPairing R (ComonObj.comul (X := K))
        (MonObj.mul (X := A))).pair p q ⊗ₘ
      𝟙 (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X r)) ≫
      (linearHomCochainGradedPairing R (ComonObj.comul (X := K))
        (MonObj.mul (X := A))).pair (p + q) r ≫
      (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj
        (op K)).XIsoOfEq (Nat.add_assoc p q r)).hom) =
    (α_
      (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X p)
      (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X q)
      (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X r)).hom ≫
      (𝟙 (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) A).obj (op K)).X p) ⊗ₘ
        (linearHomCochainGradedPairing R (ComonObj.comul (X := K))
          (MonObj.mul (X := A))).pair q r) ≫
      (linearHomCochainGradedPairing R (ComonObj.comul (X := K))
        (MonObj.mul (X := A))).pair p (q + r) := by
  have hΔ : 𝟙 K ≫ ComonObj.comul (X := K) ≫
      tensorHom (ComonObj.comul (X := K)) (𝟙 K) ≫
        (HomologicalComplex.associator K K K).hom =
      ComonObj.comul (X := K) ≫
        tensorHom (𝟙 K) (ComonObj.comul (X := K)) := by
    apply Hom.ext
    funext n
    have hn := congrArg (fun f => f.f n) (ComonObj.comul_assoc K).symm
    dsimp only [HomologicalComplex.comp_f] at hn
    change ComonObj.comul (X := K).f n ≫
        (tensorHom (ComonObj.comul (X := K)) (𝟙 K)).f n ≫
          (HomologicalComplex.associator K K K).hom.f n =
      ComonObj.comul (X := K).f n ≫
        (tensorHom (𝟙 K) (ComonObj.comul (X := K))).f n at hn
    simpa only [HomologicalComplex.comp_f, id_f, Category.id_comp] using hn
  have hμ : (MonObj.mul (X := A) ▷ A) ≫ MonObj.mul (X := A) ≫ 𝟙 A =
      (α_ A A A).hom ≫ (A ◁ MonObj.mul (X := A)) ≫ MonObj.mul (X := A) := by
    simpa only [Category.comp_id] using MonObj.mul_assoc A
  have hcompare : linearYonedaCochainComparison R (ModuleCat.{u} R)
      (𝟙 K) (𝟙 A) = 𝟙 _ := by
    simp [linearYonedaCochainComparison]
    rfl
  simpa only [linearHomCochainGradedPairing, hcompare, id_f,
    Category.id_comp, Category.comp_id] using
    linearYonedaCochainPair_associativity_of_diagrams R (ModuleCat.{u} R)
      (ComonObj.comul (X := K)) (ComonObj.comul (X := K))
      (ComonObj.comul (X := K)) (ComonObj.comul (X := K)) (𝟙 K)
      (MonObj.mul (X := A)) (MonObj.mul (X := A))
      (MonObj.mul (X := A)) (MonObj.mul (X := A)) (𝟙 A) hΔ hμ p q r


end HomologicalComplex
