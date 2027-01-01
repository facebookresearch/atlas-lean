/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.LinearHomCochainPairingHeterogeneous
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Module.ZMod

/-!
# Torsion coefficients in Hom cochain units and comparison maps

The chain tensor unit over the integers has an actual degree-zero Hom cochain with
coefficient ZMod 4. The counit cochain sends n to n modulo four, so the independently
chosen sample three gives a nonzero value. The canonical lift to cycles retains that value.

Negating the chain source changes the value three to one. Doubling the coefficient changes
it to two. Applying both actual comparison maps gives two in either order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open HomologicalComplex HomologicalComplex.LinearHomCochainPairingHeterogeneous

namespace HeterogeneousHomPairingTorsion

private abbrev K : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  𝟙_ (ChainComplex (ModuleCat.{0} ℤ) ℕ)
private abbrev M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
private abbrev C : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  linearHomCochainComplex ℤ K M

private def unitTermIso : K.X 0 ≅ 𝟙_ (ModuleCat.{0} ℤ) :=
  singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ (ModuleCat.{0} ℤ))

private def sample : K.X 0 := unitTermIso.inv.hom (3 : ℤ)
private def coefficientCast : 𝟙_ (ModuleCat.{0} ℤ) ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 4) (1 : ZMod 4))
private def unitCochain : K.X 0 ⟶ M :=
  linearHomCochainUnitOfCounit ℤ K (𝟙 K) M coefficientCast

private theorem unitCochain_value : unitCochain.hom sample = (3 : ZMod 4) := by
  change coefficientCast.hom (unitTermIso.hom.hom (unitTermIso.inv.hom (3 : ℤ))) = _
  have h : unitTermIso.hom.hom (unitTermIso.inv.hom (3 : ℤ)) = (3 : ℤ) :=
    ConcreteCategory.congr_hom unitTermIso.inv_hom_id (3 : ℤ)
  rw [h]
  change (3 : ℤ) • (1 : ZMod 4) = 3
  decide

example : unitCochain.hom sample ≠ (0 : ZMod 4) := by
  rw [unitCochain_value]
  decide

example : (4 : ℤ) • (3 : ZMod 4) = 0 := by decide

private def cycleMap : 𝟙_ (ModuleCat.{0} ℤ) ⟶ C.cycles 0 :=
  linearHomCochainUnitOfCounitCycles ℤ K (𝟙 K) M coefficientCast
private def cycleValue (z : C.cycles 0) : ZMod 4 :=
  (show K.X 0 ⟶ M from (C.iCycles 0).hom z).hom sample

private theorem cycleValue_zero : cycleValue 0 = 0 := by
  simp only [cycleValue, map_zero]
  change (0 : K.X 0 ⟶ M).hom sample = 0
  rfl

private theorem cycleValue_one : cycleValue (cycleMap.hom (1 : ℤ)) = 3 := by
  have h := linearHomCochainUnitOfCounitCycles_i ℤ K (𝟙 K) M coefficientCast
  have hx := congrArg
    (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ C.X 0 => f.hom (1 : ℤ)) h
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
  change (C.iCycles 0).hom (cycleMap.hom (1 : ℤ)) = (1 : ℤ) • unitCochain at hx
  rw [one_smul] at hx
  exact (congrArg (fun φ : K.X 0 ⟶ M => φ.hom sample) hx).trans unitCochain_value

example : cycleMap.hom (1 : ℤ) ≠ 0 := by
  intro h
  have hv := cycleValue_one
  rw [h, cycleValue_zero] at hv
  exact (by decide : (0 : ZMod 4) ≠ 3) hv

private def doubleCoefficient : M ⟶ M :=
  ModuleCat.ofHom (LinearMap.lsmul ℤ (ZMod 4) (2 : ℤ))
private def sourceMap : C ⟶ C :=
  linearHomCochainComparison ℤ (-𝟙 K) (𝟙 M)
private def coefficientMap : C ⟶ C :=
  linearHomCochainComparison ℤ (𝟙 K) doubleCoefficient

private theorem sourceMap_apply (φ : K.X 0 ⟶ M) :
    (sourceMap.f 0).hom φ = -φ := by
  simpa only [HomologicalComplex.neg_f_apply, HomologicalComplex.id_f,
    Preadditive.neg_comp, Category.id_comp, Category.comp_id] using!
    (linearYonedaCochainComparison_f_apply ℤ (ModuleCat.{0} ℤ) (-𝟙 K) (𝟙 M) 0 φ)

private theorem coefficientMap_apply (φ : K.X 0 ⟶ M) :
    (coefficientMap.f 0).hom φ = φ ≫ doubleCoefficient := by
  simpa only [HomologicalComplex.id_f, Category.id_comp] using!
    (linearYonedaCochainComparison_f_apply ℤ (ModuleCat.{0} ℤ) (𝟙 K) doubleCoefficient 0 φ)

private theorem sourceMap_value :
    ((sourceMap.f 0).hom unitCochain).hom sample = (1 : ZMod 4) := by
  have h := congrArg (fun φ : K.X 0 ⟶ M => φ.hom sample)
    (sourceMap_apply unitCochain)
  calc
    _ = (-unitCochain).hom sample := h
    _ = -(3 : ZMod 4) := by
      rw [ModuleCat.hom_neg, LinearMap.neg_apply, unitCochain_value]
    _ = 1 := by decide

private theorem coefficientMap_value :
    ((coefficientMap.f 0).hom unitCochain).hom sample = (2 : ZMod 4) := by
  have h := congrArg (fun φ : K.X 0 ⟶ M => φ.hom sample)
    (coefficientMap_apply unitCochain)
  calc
    _ = (unitCochain ≫ doubleCoefficient).hom sample := h
    _ = (2 : ℤ) • unitCochain.hom sample := rfl
    _ = 2 := by rw [unitCochain_value]; decide

example : ((sourceMap.f 0).hom unitCochain).hom sample ≠
    unitCochain.hom sample := by
  rw [sourceMap_value, unitCochain_value]
  decide

example : ((coefficientMap.f 0).hom unitCochain).hom sample ≠
    unitCochain.hom sample := by
  rw [coefficientMap_value, unitCochain_value]
  decide

private theorem comparison_routes :
    sourceMap.f 0 ≫ coefficientMap.f 0 = coefficientMap.f 0 ≫ sourceMap.f 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change (K.X 0 ⟶ M) at φ
  change (coefficientMap.f 0).hom ((sourceMap.f 0).hom φ) =
    (sourceMap.f 0).hom ((coefficientMap.f 0).hom φ)
  have h₁ : @Eq (K.X 0 ⟶ M)
      ((coefficientMap.f 0).hom ((sourceMap.f 0).hom φ))
      (((sourceMap.f 0).hom φ) ≫ doubleCoefficient) := by
    simpa only using! coefficientMap_apply ((sourceMap.f 0).hom φ)
  have hs : @Eq (K.X 0 ⟶ M) ((sourceMap.f 0).hom φ) (-φ) := by
    simpa only using! sourceMap_apply φ
  have h₂ := congrArg (fun ψ : K.X 0 ⟶ M => ψ ≫ doubleCoefficient) hs
  have h₃ : @Eq (K.X 0 ⟶ M) ((-φ) ≫ doubleCoefficient)
      (-(φ ≫ doubleCoefficient)) := Preadditive.neg_comp φ doubleCoefficient
  have hs' : @Eq (K.X 0 ⟶ M)
      ((sourceMap.f 0).hom ((coefficientMap.f 0).hom φ))
      (-((coefficientMap.f 0).hom φ)) := by
    simpa only using! sourceMap_apply ((coefficientMap.f 0).hom φ)
  have hc : @Eq (K.X 0 ⟶ M) ((coefficientMap.f 0).hom φ)
      (φ ≫ doubleCoefficient) := by
    simpa only using! coefficientMap_apply φ
  exact h₁.trans (h₂.trans (h₃.trans
    (hs'.trans (congrArg (fun ψ : K.X 0 ⟶ M => -ψ) hc)).symm))

example :
    (((sourceMap.f 0 ≫ coefficientMap.f 0).hom unitCochain).hom sample) =
      (2 : ZMod 4) := by
  change ((coefficientMap.f 0).hom ((sourceMap.f 0).hom unitCochain)).hom sample = 2
  have h := congrArg (fun φ : K.X 0 ⟶ M => φ.hom sample)
    (coefficientMap_apply ((sourceMap.f 0).hom unitCochain))
  calc
    _ = (((sourceMap.f 0).hom unitCochain) ≫ doubleCoefficient).hom sample := h
    _ = (2 : ℤ) • ((sourceMap.f 0).hom unitCochain).hom sample := rfl
    _ = 2 := by rw [sourceMap_value]; decide

example :
    (((coefficientMap.f 0 ≫ sourceMap.f 0).hom unitCochain).hom sample) =
      (2 : ZMod 4) := by
  rw [← comparison_routes]
  change ((coefficientMap.f 0).hom ((sourceMap.f 0).hom unitCochain)).hom sample = 2
  have h := congrArg (fun φ : K.X 0 ⟶ M => φ.hom sample)
    (coefficientMap_apply ((sourceMap.f 0).hom unitCochain))
  calc
    _ = (((sourceMap.f 0).hom unitCochain) ≫ doubleCoefficient).hom sample := h
    _ = (2 : ℤ) • ((sourceMap.f 0).hom unitCochain).hom sample := rfl
    _ = 2 := by rw [sourceMap_value]; decide

-- A real heterogeneous pairing, with nonidentity source and coefficient comparisons.
private abbrev U := linearHomCochainComplex ℤ K (𝟙_ (ModuleCat.{0} ℤ))
private def scalarUnit : U.X 0 :=
  linearHomCochainUnitOfCounit ℤ K (𝟙 K) (𝟙_ (ModuleCat.{0} ℤ)) (𝟙 _)
private def scalarUnitCycles : 𝟙_ (ModuleCat.{0} ℤ) ⟶ U.cycles 0 :=
  linearHomCochainUnitOfCounitCycles ℤ K (𝟙 K) (𝟙_ (ModuleCat.{0} ℤ)) (𝟙 _)

private def signedDiagonal : K ⟶ K ⊗ K := -(λ_ K).inv
private def signedScalarAction : (𝟙_ (ModuleCat.{0} ℤ)) ⊗ M ⟶ M := -(λ_ M).hom
private def sourceComparison : K ⟶ K := -𝟙 K
private def coefficientComparison : M ⟶ M := -𝟙 M
private def pairing : CochainGradedPairing U C C :=
  linearHomCochainGradedPairing ℤ signedDiagonal signedScalarAction
private def comparison : C ⟶ C :=
  linearHomCochainComparison ℤ sourceComparison coefficientComparison

private theorem sourceUnitDiagram :
    sourceComparison ≫ signedDiagonal ≫ ((𝟙 K) ▷ K) ≫ (λ_ K).hom = 𝟙 K := by
  simp only [sourceComparison, signedDiagonal, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg, Category.id_comp, id_whiskerRight,
    Category.comp_id, Iso.inv_hom_id]

private theorem coefficientUnitDiagram :
    ((𝟙 (𝟙_ (ModuleCat.{0} ℤ))) ▷ M) ≫ signedScalarAction ≫
      coefficientComparison = (λ_ M).hom := by
  simp only [signedScalarAction, coefficientComparison, Preadditive.comp_neg,
    neg_neg, id_whiskerRight, Category.id_comp, Category.comp_id]

private theorem comparison_apply (n : ℕ) (φ : K.X n ⟶ M) :
    (comparison.f n).hom φ = φ := by
  have h := linearYonedaCochainComparison_f_apply ℤ (ModuleCat.{0} ℤ)
    sourceComparison coefficientComparison n φ
  simpa only [sourceComparison, coefficientComparison, HomologicalComplex.neg_f_apply,
    HomologicalComplex.id_f, Preadditive.neg_comp, Preadditive.comp_neg,
    neg_neg, Category.id_comp, Category.comp_id] using! h

private theorem comparison_identity : comparison = 𝟙 C := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change (K.X n ⟶ M) at φ
  exact comparison_apply n φ

private def comparisonTerm : C.X (0 + 0) ⟶ C.X 0 := cochainMapXOfEq ℤ comparison rfl
private def comparisonCycles : C.cycles (0 + 0) ⟶ C.cycles 0 :=
  cochainCyclesMapOfEq ℤ comparison rfl
private def comparisonHomology : C.homology (0 + 0) ⟶ C.homology 0 :=
  cochainHomologyMapOfEq ℤ comparison rfl

private theorem actualCochainUnit :
    ((scalarUnitCycles ≫ U.iCycles 0) ▷ C.X 0) ≫ pairing.pair 0 0 ≫
      comparisonTerm = (λ_ (C.X 0)).hom := by
  unfold scalarUnitCycles
  rw [linearHomCochainUnitOfCounitCycles_i]
  have h := linearHomCochainPair_left_unit_of_diagrams ℤ signedDiagonal (𝟙 K)
    sourceComparison (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) signedScalarAction coefficientComparison
    sourceUnitDiagram coefficientUnitDiagram 0
  simpa only [pairing, comparison, comparisonTerm, cochainMapXOfEq,
    XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id] using h

private theorem leftUnitOnPureTensor {X Y Z : ModuleCat.{0} ℤ}
    (unitMap : 𝟙_ (ModuleCat.{0} ℤ) ⟶ X)
    (pairingMap : X ⊗ Y ⟶ Z) (comparisonMap : Z ⟶ Y)
    (h : (unitMap ▷ Y) ≫ pairingMap ≫ comparisonMap = (λ_ Y).hom)
    (x : X) (y : Y) (hx : unitMap.hom (1 : ℤ) = x) :
    comparisonMap.hom (pairingMap.hom (x ⊗ₜ[ℤ] y)) = y := by
  have unitLaw : (λ_ Y).inv ≫ (unitMap ▷ Y) ≫ pairingMap ≫ comparisonMap = 𝟙 Y :=
    (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⊗ Y ⟶ Y => (λ_ Y).inv ≫ f) h).trans
      (λ_ Y).inv_hom_id
  have evaluation := congrArg (fun f : Y ⟶ Y => f.hom y) unitLaw
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at evaluation
  have unitorValue : (λ_ Y).inv.hom y = (1 : ℤ) ⊗ₜ[ℤ] y :=
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply y
  have whiskerValue : (unitMap ▷ Y).hom ((1 : ℤ) ⊗ₜ[ℤ] y) =
      unitMap.hom (1 : ℤ) ⊗ₜ[ℤ] y :=
    ModuleCat.MonoidalCategory.whiskerRight_apply unitMap Y (1 : ℤ) y
  rw [unitorValue, whiskerValue, hx] at evaluation
  exact evaluation

private theorem pairing_value : (pairing.pair 0 0).hom
    (scalarUnit ⊗ₜ[ℤ] unitCochain) = unitCochain := by
  have hs := ConcreteCategory.congr_hom
    (linearHomCochainUnitOfCounitCycles_i ℤ K (𝟙 K)
      (𝟙_ (ModuleCat.{0} ℤ)) (𝟙 _)) (1 : ℤ)
  change (U.iCycles 0).hom (scalarUnitCycles.hom (1 : ℤ)) = (1 : ℤ) • scalarUnit at hs
  rw [one_smul] at hs
  have h := leftUnitOnPureTensor (scalarUnitCycles ≫ U.iCycles 0)
    (pairing.pair 0 0) comparisonTerm actualCochainUnit scalarUnit unitCochain hs
  have termIdentity : comparisonTerm = 𝟙 (C.X 0) := by
    unfold comparisonTerm cochainMapXOfEq
    rw [comparison_identity, HomologicalComplex.id_f, XIsoOfEq_rfl, Iso.refl_hom,
      Category.comp_id]
  let value : C.X 0 := (pairing.pair 0 0).hom (scalarUnit ⊗ₜ[ℤ] unitCochain)
  have comparisonValue : comparisonTerm.hom value = value :=
    congrArg (fun f : C.X (0 + 0) ⟶ C.X 0 => f.hom value) termIdentity
  exact comparisonValue.symm.trans h

private theorem pairing_nonunit_value :
    ((pairing.pair 0 0).hom (((3 : ℤ) • scalarUnit) ⊗ₜ[ℤ] unitCochain)).hom sample =
      (1 : ZMod 4) := by
  let tensorAtUnit : U.X 0 →+ TensorProduct ℤ (U.X 0) (C.X 0) :=
    { toFun := fun x => x ⊗ₜ[ℤ] (unitCochain : C.X 0)
      map_zero' := TensorProduct.zero_tmul (R := ℤ) (M := ↑(U.X 0)) (unitCochain : C.X 0)
      map_add' := fun x y => TensorProduct.add_tmul (R := ℤ) x y (unitCochain : C.X 0) }
  let pairAtUnit : U.X 0 →+ (K.X 0 ⟶ M) :=
    (ModuleCat.Hom.hom (pairing.pair 0 0)).toAddMonoidHom.comp tensorAtUnit
  have pairAtUnit_apply (x : U.X 0) : pairAtUnit x =
      ModuleCat.Hom.hom (pairing.pair 0 0)
        (x ⊗ₜ[ℤ] (unitCochain : C.X 0) : TensorProduct ℤ (U.X 0) (C.X 0)) := rfl
  have scaled : pairAtUnit ((3 : ℤ) • scalarUnit) = (3 : ℤ) • pairAtUnit scalarUnit := by
    have hz := map_zsmul pairAtUnit (3 : ℤ) scalarUnit
    first
    | exact hz
    | simpa only [int_smul_eq_zsmul (U.X 0).isModule] using! hz
  have value : pairAtUnit scalarUnit = unitCochain :=
    (pairAtUnit_apply scalarUnit).trans pairing_value
  have cochainValue : pairAtUnit ((3 : ℤ) • scalarUnit) = (3 : ℤ) • unitCochain :=
    scaled.trans (congrArg (fun f : K.X 0 ⟶ M => (3 : ℤ) • f) value)
  refine (congrArg (fun f : K.X 0 ⟶ M => f.hom sample)
    ((pairAtUnit_apply ((3 : ℤ) • scalarUnit)).symm.trans cochainValue)).trans ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, unitCochain_value]
  decide

private theorem actualHomologyUnit :
    ((scalarUnitCycles ≫ U.homologyπ 0) ▷ C.homology 0) ≫
      pairing.pairHomology 0 0 ≫ comparisonHomology = (λ_ (C.homology 0)).hom := by
  exact CochainGradedPairing.pairHomology_left_unit_of_pair ℤ pairing 0 scalarUnitCycles
    comparisonTerm comparisonCycles comparisonHomology
    (cochainCyclesMapOfEq_i ℤ comparison rfl)
    (cochainHomologyπ_comp_cochainHomologyMapOfEq ℤ comparison rfl) actualCochainUnit

private def scalarClass : U.homology 0 :=
  (U.homologyπ 0).hom (scalarUnitCycles.hom (1 : ℤ))
private def torsionClass : C.homology 0 := (C.homologyπ 0).hom (cycleMap.hom (1 : ℤ))

private theorem torsionClass_nonzero : torsionClass ≠ 0 := by
  intro h
  have hc := ConcreteCategory.congr_hom C.isoHomologyπ₀.hom_inv_id (cycleMap.hom (1 : ℤ))
  change C.isoHomologyπ₀.inv.hom torsionClass = cycleMap.hom (1 : ℤ) at hc
  rw [h, C.isoHomologyπ₀.inv.hom.map_zero] at hc
  have hv := cycleValue_one
  rw [← hc, cycleValue_zero] at hv
  exact (by decide : (0 : ZMod 4) ≠ 3) hv

private theorem actualHomologyPair_value : comparisonHomology.hom
    ((pairing.pairHomology 0 0).hom (scalarClass ⊗ₜ[ℤ] torsionClass)) = torsionClass := by
  exact leftUnitOnPureTensor (scalarUnitCycles ≫ U.homologyπ 0)
    (pairing.pairHomology 0 0) comparisonHomology actualHomologyUnit scalarClass torsionClass rfl

example : ((pairing.pair 0 0).hom (scalarUnit ⊗ₜ[ℤ] unitCochain)).hom sample =
    (3 : ZMod 4) := by rw [pairing_value, unitCochain_value]

example : ((pairing.pair 0 0).hom (((3 : ℤ) • scalarUnit) ⊗ₜ[ℤ] unitCochain)).hom sample =
    (1 : ZMod 4) := pairing_nonunit_value

example : ((pairing.pair 0 0).hom (((3 : ℤ) • scalarUnit) ⊗ₜ[ℤ] unitCochain)).hom sample ≠
    (0 : ZMod 4) := by rw [pairing_nonunit_value]; decide

example : torsionClass ≠ 0 := torsionClass_nonzero

example : comparisonHomology.hom
    ((pairing.pairHomology 0 0).hom (scalarClass ⊗ₜ[ℤ] torsionClass)) = torsionClass :=
  actualHomologyPair_value

example : comparisonHomology.hom
    ((pairing.pairHomology 0 0).hom (scalarClass ⊗ₜ[ℤ] torsionClass)) ≠ 0 := by
  rw [actualHomologyPair_value]
  exact torsionClass_nonzero

end HeterogeneousHomPairingTorsion
