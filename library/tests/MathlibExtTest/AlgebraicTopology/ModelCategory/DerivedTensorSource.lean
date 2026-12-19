/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceCoherence
public import Mathlib.SetTheory.Cardinal.Defs
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Basic
public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedFunctorialReplacements
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementComparisons
import MathlibExt.CategoryTheory.Monoidal.PushoutProductInitial
import MathlibExt.AlgebraicTopology.ModelCategory.PushoutProductQuillen

/-!
# Derived tensor and replacement API examples

The monoidal examples assume a model category with a monoidal structure and `TensorCriteria C`,
and construct its monoidal homotopy category from cofibrant replacement data.
The pushout-product construction is checked in a braided closed category with a unit witness;
the closed symmetric monoidal model axioms provide a second route by typeclass inference.

Separate cofibrant and fibrant examples verify restriction of factorization functors to
initial and terminal arrows, including generation at two independently chosen cardinals.
The replacement comparison span and cospan commute with their counits and units.
Initial tensor comparisons and right-tensor adjunctions are also checked under their stated
monoidal, closed, and braided hypotheses.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v w₁ w₂

open CategoryTheory MonoidalCategory HomotopicalAlgebra
open HomotopicalAlgebra.DerivedTensorSource

section GenericCriteria

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C]

local notation "γ" => MorphismProperty.Q (weakEquivalences C)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)

example (d : CofibrantReplacementData (C := C)) : MonoidalCategory Ho :=
  MonoidalHo.monoidalCategory d

example (d : CofibrantReplacementData (C := C)) (X Y : C)
    [IsCofibrant X] [IsCofibrant Y] :
    ((tensor d).obj ((γ).obj X)).obj ((γ).obj Y) ≅ (γ).obj (X ⊗ Y) :=
  cofibrantComparison d X Y

example (d : CofibrantReplacementData (C := C))
    {X Y : C} (f : X ⟶ Y) (K : C) :
    ((tensor d).map ((γ).map f)).app ((γ).obj K) ≫ (comparison d Y K).hom =
      (comparison d X K).hom ≫ (γ).map (d.Q.map f ▷ d.Q.obj K) :=
  comparison_naturality_left d f K

end GenericCriteria

namespace SpecifiedFactoryClients

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [ModelCategory C]

section Cofibrant

variable (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))

-- The cofibrant constructor restricts only the cofibration factorization functor.
example {X Y : C} (f : X ⟶ Y) :
    (CofibrantReplacementData.ofFunctorialFactorization Fc).Q.map f =
      Fc.Z.map (Arrow.homMk (𝟙 (⊥_ C)) f
        (by simp [CofibrantReplacementData.initialMap])) := rfl

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (CofibrantReplacementData.ofFunctorialFactorization Fc).Q.map (f ≫ g) =
      Fc.Z.map (Arrow.homMk (f := Arrow.mk (initial.to X))
        (g := Arrow.mk (initial.to Y)) (𝟙 (⊥_ C)) f (by simp)) ≫
        Fc.Z.map (Arrow.homMk (f := Arrow.mk (initial.to Y))
          (g := Arrow.mk (initial.to Z)) (𝟙 (⊥_ C)) g (by simp)) := by
  rw [Functor.map_comp]
  rfl

end Cofibrant

section Fibrant

variable (Ff : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

-- The fibrant constructor restricts only the trivial-cofibration factorization functor.
example {X Y : C} (f : X ⟶ Y) :
    (FibrantReplacementData.ofFunctorialFactorization Ff).R.map f =
      Ff.Z.map (Arrow.homMk f (𝟙 (⊤_ C))
        (by simp [FibrantReplacementData.terminalMap])) := rfl

end Fibrant
end SpecifiedFactoryClients

namespace GeneratedComparisonClients

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ₁ : Cardinal.{w₁}} [Fact κ₁.IsRegular] [OrderBot κ₁.ord.ToType]
  {κ₂ : Cardinal.{w₂}} [Fact κ₂.IsRegular] [OrderBot κ₂.ord.ToType]
  (d : CofibrantGenerationData C κ₁) (e : CofibrantGenerationData C κ₂)

example {X Y : C} (f : X ⟶ Y) :
    (CofibrantReplacementData.fromGeneration (C := C) (κ := κ₁) d).Q.map f =
        (CofibrantGenerationData.cofibrantFactorizationData
          (C := C) (κ := κ₁) d).Z.map
          (Arrow.homMk (𝟙 (⊥_ C)) f
            (by simp [CofibrantReplacementData.initialMap])) ∧
      (FibrantReplacementData.fromGeneration (C := C) (κ := κ₁) d).R.map f =
        (CofibrantGenerationData.fibrantFactorizationData
          (C := C) (κ := κ₁) d).Z.map
          (Arrow.homMk f (𝟙 (⊤_ C))
            (by simp [FibrantReplacementData.terminalMap])) := by
  constructor <;> rfl

section Cofibrant

open CofibrantReplacementData

-- The comparison center and its legs use the two chosen cofibrant replacements.
example (X : C) :
    IsCofibrant
      (((fromGeneration (C := C) (κ := κ₁) d).Q ⋙
        (fromGeneration (C := C) (κ := κ₂) e).Q).obj X) :=
  Q_comparison_center_isCofibrant
    (fromGeneration (C := C) (κ := κ₁) d)
    (fromGeneration (C := C) (κ := κ₂) e) X

example (X : C) :
    (qComparisonLeft
      (fromGeneration (C := C) (κ := κ₁) d)
      (fromGeneration (C := C) (κ := κ₂) e)).app X =
        (fromGeneration (C := C) (κ := κ₂) e).q.app
          ((fromGeneration (C := C) (κ := κ₁) d).Q.obj X) ∧
      (qComparisonRight
        (fromGeneration (C := C) (κ := κ₁) d)
        (fromGeneration (C := C) (κ := κ₂) e)).app X =
        (fromGeneration (C := C) (κ := κ₂) e).Q.map
          ((fromGeneration (C := C) (κ := κ₁) d).q.app X) := by
  exact ⟨Q_comparison_left_app
    (fromGeneration (C := C) (κ := κ₁) d)
    (fromGeneration (C := C) (κ := κ₂) e) X,
    Q_comparison_right_app
      (fromGeneration (C := C) (κ := κ₁) d)
      (fromGeneration (C := C) (κ := κ₂) e) X⟩

example (X : C) :
    (qComparisonLeft
      (fromGeneration (C := C) (κ := κ₁) d)
      (fromGeneration (C := C) (κ := κ₂) e)).app X ≫
        (fromGeneration (C := C) (κ := κ₁) d).q.app X =
      (qComparisonRight
        (fromGeneration (C := C) (κ := κ₁) d)
        (fromGeneration (C := C) (κ := κ₂) e)).app X ≫
        (fromGeneration (C := C) (κ := κ₂) e).q.app X := by
  exact NatTrans.congr_app
    (Q_comparison_counits
      (fromGeneration (C := C) (κ := κ₁) d)
      (fromGeneration (C := C) (κ := κ₂) e)) X

end Cofibrant

section Fibrant

open FibrantReplacementData

-- The dual center and legs use the two chosen fibrant replacements.
example (X : C) :
    IsFibrant
      (((fromGeneration (C := C) (κ := κ₁) d).R ⋙
        (fromGeneration (C := C) (κ := κ₂) e).R).obj X) :=
  R_comparison_center_isFibrant
    (fromGeneration (C := C) (κ := κ₁) d)
    (fromGeneration (C := C) (κ := κ₂) e) X

example (X : C) :
    (rComparisonLeft
      (fromGeneration (C := C) (κ := κ₁) d)
      (fromGeneration (C := C) (κ := κ₂) e)).app X =
        (fromGeneration (C := C) (κ := κ₂) e).r.app
          ((fromGeneration (C := C) (κ := κ₁) d).R.obj X) ∧
      (rComparisonRight
        (fromGeneration (C := C) (κ := κ₁) d)
        (fromGeneration (C := C) (κ := κ₂) e)).app X =
        (fromGeneration (C := C) (κ := κ₂) e).R.map
          ((fromGeneration (C := C) (κ := κ₁) d).r.app X) := by
  exact ⟨R_comparison_left_app
    (fromGeneration (C := C) (κ := κ₁) d)
    (fromGeneration (C := C) (κ := κ₂) e) X,
    R_comparison_right_app
      (fromGeneration (C := C) (κ := κ₁) d)
      (fromGeneration (C := C) (κ := κ₂) e) X⟩

example (X : C) :
    (fromGeneration (C := C) (κ := κ₁) d).r.app X ≫
        (rComparisonLeft
          (fromGeneration (C := C) (κ := κ₁) d)
          (fromGeneration (C := C) (κ := κ₂) e)).app X =
      (fromGeneration (C := C) (κ := κ₂) e).r.app X ≫
        (rComparisonRight
          (fromGeneration (C := C) (κ := κ₁) d)
          (fromGeneration (C := C) (κ := κ₂) e)).app X := by
  exact NatTrans.congr_app
    (R_comparison_units
      (fromGeneration (C := C) (κ := κ₁) d)
      (fromGeneration (C := C) (κ := κ₂) e)) X

end Fibrant
end GeneratedComparisonClients

namespace ExplicitUnitConstructorClients

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
  (P : MonoidalPushoutProductAxiom C)

-- Transferring an established unit witness uses the specified replacement object and map.
example (w : MonoidalUnitAxiomWitness C) {U : C} (q : U ⟶ 𝟙_ C)
    (hU : IsCofibrant U) (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    (P.unitAxiomWitnessOfReplacementAndWitness w q hU hq).Q = U ∧
      (P.unitAxiomWitnessOfReplacementAndWitness w q hU hq).q = q ∧
      weakEquivalences C (q ▷ X) ∧ weakEquivalences C (X ◁ q) := by
  let v := P.unitAxiomWitnessOfReplacementAndWitness w q hU hq
  exact ⟨rfl, rfl, v.tensor_weak X inferInstance, v.tensorLeft_weak X inferInstance⟩

example (w : MonoidalUnitAxiomWitness C)
    (t : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) (X : C) [IsCofibrant X] :
    (P.unitAxiomWitnessOfUnitFactorAndWitness w t).Q = t.Z ∧
      (P.unitAxiomWitnessOfUnitFactorAndWitness w t).q = t.p ∧
      t.i ≫ (P.unitAxiomWitnessOfUnitFactorAndWitness w t).q = initial.to (𝟙_ C) ∧
      weakEquivalences C (t.p ▷ X) := by
  exact ⟨P.unitAxiomWitnessOfUnitFactorAndWitness_Q w t,
    P.unitAxiomWitnessOfUnitFactorAndWitness_q w t,
    P.unitAxiomWitnessOfUnitFactorAndWitness_fac w t,
    (P.unitAxiomWitnessOfUnitFactorAndWitness w t).tensor_weak X inferInstance⟩

-- Witness existence is used locally; the transferred witness has exactly the specified q.
example (w : MonoidalUnitAxiomWitness C) {U : C} (q : U ⟶ 𝟙_ C)
    (hU : IsCofibrant U) (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    ∃ v : WeakUnitWitness C, v.Q = U ∧ HEq v.q q ∧ weakEquivalences C (X ◁ q) := by
  let s := TensorCriteria.ofPushoutProduct P w
  obtain ⟨v⟩ := s.unitWitness
  let v' := WeakUnitWitness.withReplacement s v q hU hq
  exact ⟨v', WeakUnitWitness.withReplacement_Q s v q hU hq,
    HEq.rfl, v'.tensorLeft_weak X inferInstance⟩

-- Cofibrancy of the tensor unit provides a unit witness directly.
example [IsCofibrant (𝟙_ C)] {U : C} (q : U ⟶ 𝟙_ C)
    (hU : IsCofibrant U) (hq : trivialFibrations C q) (X : C) [IsCofibrant X] :
    (P.unitAxiomWitnessOfCofibrantUnit q hU hq).Q = U ∧
      (P.unitAxiomWitnessOfCofibrantUnit q hU hq).q = q ∧
      weakEquivalences C (q ▷ X) := by
  exact ⟨P.unitAxiomWitnessOfCofibrantUnit_Q q hU hq,
    P.unitAxiomWitnessOfCofibrantUnit_q q hU hq,
    (P.unitAxiomWitnessOfCofibrantUnit q hU hq).tensor_weak X inferInstance⟩

example [IsCofibrant (𝟙_ C)]
    (t : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (initial.to (𝟙_ C))) :
    (P.unitAxiomWitnessOfUnitFactor t).Q = t.Z ∧
      (P.unitAxiomWitnessOfUnitFactor t).q = t.p ∧
      t.i ≫ (P.unitAxiomWitnessOfUnitFactor t).q = initial.to (𝟙_ C) := by
  exact ⟨P.unitAxiomWitnessOfUnitFactor_Q t, P.unitAxiomWitnessOfUnitFactor_q t,
    P.unitAxiomWitnessOfUnitFactor_fac t⟩

example [IsCofibrant (𝟙_ C)]
    (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    (P.unitAxiomWitnessOfFunctorialFactorization Fc).Q =
        Fc.Z.obj (Arrow.mk (initial.to (𝟙_ C))) ∧
      (P.unitAxiomWitnessOfFunctorialFactorization Fc).q =
        Fc.p.app (Arrow.mk (initial.to (𝟙_ C))) ∧
      Fc.i.app (Arrow.mk (initial.to (𝟙_ C))) ≫
          (P.unitAxiomWitnessOfFunctorialFactorization Fc).q = initial.to (𝟙_ C) := by
  refine ⟨P.unitAxiomWitnessOfFunctorialFactorization_Q Fc,
    P.unitAxiomWitnessOfFunctorialFactorization_q Fc, ?_⟩
  rw [P.unitAxiomWitnessOfFunctorialFactorization_q]
  exact Fc.fac_app

-- Braided pushout-product laws and an established unit witness construct the criteria.
example (w : MonoidalUnitAxiomWitness C)
    (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    MonoidalCategory (MorphismProperty.Localization (weakEquivalences C)) := by
  letI := TensorCriteria.ofPushoutProduct P w
  exact MonoidalHo.monoidalCategory (CofibrantReplacementData.ofFunctorialFactorization Fc)

example [IsCofibrant (𝟙_ C)]
    (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    MonoidalCategory (MorphismProperty.Localization (weakEquivalences C)) := by
  letI := TensorCriteria.ofPushoutProduct P (P.unitAxiomWitnessOfFunctorialFactorization Fc)
  exact MonoidalHo.monoidalCategory (CofibrantReplacementData.ofFunctorialFactorization Fc)

end ExplicitUnitConstructorClients

namespace ClosedSymmetricModelClients

open MorphismProperty

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [IsClosedSymmetricMonoidalModelCategory C]

-- The model axioms infer tensor criteria, and the construction needs only the Q factory.
example (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    MonoidalCategory (MorphismProperty.Localization (weakEquivalences C)) :=
  MonoidalHo.monoidalCategory (CofibrantReplacementData.ofFunctorialFactorization Fc)

end ClosedSymmetricModelClients

namespace InitialTensorComparisonClients

open Limits
open CategoryTheory.MonoidalCategory.Arrow.PushoutProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]

-- The left comparison uses the specified initial tensor objects.
example (X : Arrow C) {I : C} (hI : IsInitial I) (K : C)
    (hA : IsInitial (I ⊗ X.left)) (hB : IsInitial (I ⊗ X.right))
    {Z : C} (f : K ⊗ X.right ⟶ Z) :
    (isInitialIsoOfTensor X hI (K := K) hA hB).hom.right ≫ f = f := by
  exact (congrArg (fun u : K ⊗ X.right ⟶ K ⊗ X.right => u ≫ f)
    (isInitialIsoOfTensor_hom_right X hI (K := K) hA hB)).trans (Category.id_comp f)

example (X : Arrow C) {I : C} (hI : IsInitial I) (K : C)
    (hA : IsInitial (I ⊗ X.left)) (hB : IsInitial (I ⊗ X.right)) :
    (isInitialIsoOfTensor X hI (K := K) hA hB).hom.left ≫ K ◁ X.hom =
      (Arrow.mk (hI.to K) □ X).hom := by
  exact (Arrow.w_mk_right (isInitialIsoOfTensor X hI (K := K) hA hB).hom).trans
    ((congrArg (fun u : K ⊗ X.right ⟶ K ⊗ X.right =>
        (Arrow.mk (hI.to K) □ X).hom ≫ u)
      (isInitialIsoOfTensor_hom_right X hI (K := K) hA hB)).trans (Category.comp_id _))

-- Closedness makes each left-tensor functor preserve the initial object.
example [MonoidalClosed C] (X : Arrow C) {I : C} (hI : IsInitial I) (K : C)
    {Z : C} (f : X.right ⊗ K ⟶ Z) :
    (isInitialRightIsoOfPreservesInitial X hI (K := K)).hom.right ≫ f = f := by
  exact (congrArg (fun u : X.right ⊗ K ⟶ X.right ⊗ K => u ≫ f)
    (isInitialRightIsoOfTensor_hom_right X hI (K := K)
      (IsInitial.isInitialObj (tensorLeft X.left) I hI)
      (IsInitial.isInitialObj (tensorLeft X.right) I hI))).trans (Category.id_comp f)

end InitialTensorComparisonClients

namespace RightTensorAdjunctionClients

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalClosed C]

-- The right-tensor adjunction uses the braiding and is natural in the target map.
example (K : C) {X Y Z : C} (f : X ⊗ K ⟶ Y) (g : Y ⟶ Z) :
    (tensorRightIhomAdjunction K).homEquiv X Z (f ≫ g) =
      MonoidalClosed.curry ((β_ K X).hom ≫ f) ≫ (ihom K).map g := by
  rw [(tensorRightIhomAdjunction K).homEquiv_naturality_right,
    tensorRightIhomAdjunction_homEquiv_apply]

example (K : C) {X Y Z : C} (f : X ⟶ (ihom K).obj Y) (g : Y ⟶ Z) :
    ((tensorRightIhomAdjunction K).homEquiv X Z).symm (f ≫ (ihom K).map g) =
      (β_ K X).inv ≫ MonoidalClosed.uncurry f ≫ g := by
  rw [(tensorRightIhomAdjunction K).homEquiv_naturality_right_symm,
    tensorRightIhomAdjunction_homEquiv_symm_apply]
  exact Category.assoc _ _ _

example (K : C) {Y Z : C} (f : Y ⟶ Z) :
    (tensorRightIhomAdjunction K).counit.app Y ≫ f =
      ((β_ K ((ihom K).obj Y)).inv ≫ (ihom.ev K).app Y) ≫ f := by
  rw [tensorRightIhomAdjunction_counit_app]

end RightTensorAdjunctionClients
