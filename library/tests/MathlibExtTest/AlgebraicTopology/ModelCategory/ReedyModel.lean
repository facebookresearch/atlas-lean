/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.Reedy.SimplexCategory
public import MathlibExt.AlgebraicTopology.ModelCategory.Reedy
public import MathlibExt.AlgebraicTopology.SimplexCategory.Reedy

/-!
# Clients of the general Reedy model and its chosen factorizations

The cosimplicial case obtains boundary (co)limits from finite (co)limits in the coefficient
category. The model dictionary and its classes do not require a choice of factorizations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial

namespace ReedyModelTest

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

local notation "Δ₀" => SimplexCategory.reedy
local notation "Δ₁" => SimplicialObject.reedyStructure
local notation "nativeΔop" => SimplexCategory.reedyStructure.op

/-- Relative latching and matching corners and the components determine the Reedy classes. -/
theorem cosimplicialSourceClasses {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    letI := ReedyModel.modelCategory (C := C) Δ₀
    (Cofibration f ↔ ∀ j, Cofibration ((Δ₀).latchingCorner f j)) ∧
    (Fibration f ↔ ∀ j, Fibration ((Δ₀).matchingCorner f j)) ∧
    (WeakEquivalence f ↔ ∀ j, WeakEquivalence (f.app j)) :=
  ⟨ReedyModel.cofibration_iff_source Δ₀ f, ReedyModel.fibration_iff_source Δ₀ f,
    ReedyModel.weakEquivalence_iff_source Δ₀ f⟩

example {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    letI := ReedyModel.modelCategory (C := C) Δ₀
    cofibrations (CosimplicialObject C) f ↔ ∀ j, cofibrations C
      ((Δ₀).latchingCornerWith f j (colimit.cocone _) (colimit.isColimit _)
        (colimit.cocone _) (colimit.isColimit _) (colimit.cocone _) (colimit.isColimit _)) :=
  ReedyModel.cofibration_iff_chosen Δ₀ f (fun _ => colimit.cocone _) (fun _ => colimit.isColimit _)
    (fun _ => colimit.cocone _) (fun _ => colimit.isColimit _)
    (fun _ => colimit.cocone _) (fun _ => colimit.isColimit _)

example {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    letI := ReedyModel.modelCategory (C := C) Δ₀
    fibrations (CosimplicialObject C) f ↔ ∀ j, fibrations C
      ((Δ₀).matchingCornerWith f j (limit.cone _) (limit.isLimit _)
        (limit.cone _) (limit.isLimit _) (limit.cone _) (limit.isLimit _)) :=
  ReedyModel.fibration_iff_chosen Δ₀ f (fun _ => limit.cone _) (fun _ => limit.isLimit _)
    (fun _ => limit.cone _) (fun _ => limit.isLimit _)
    (fun _ => limit.cone _) (fun _ => limit.isLimit _)

example (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))
    {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    let F := ReedyModel.cofibrantFactorizationData Δ₀ Fc
    let fac := F.factorizationData f
    (∀ j, Cofibration ((Δ₀).latchingCorner fac.i j)) ∧
      (∀ j, trivialFibrations C ((Δ₀).matchingCorner fac.p j)) ∧ fac.i ≫ fac.p = f := by
  dsimp only
  let _ := ReedyModel.modelCategory (C := C) Δ₀
  let F := ReedyModel.cofibrantFactorizationData Δ₀ Fc
  let fac := F.factorizationData f
  exact ⟨(ReedyModel.cofibration_iff_source Δ₀ fac.i).mp ((cofibration_iff fac.i).mpr fac.hi),
    (ReedyModel.trivialFibration_iff_source Δ₀ fac.p).mp fac.hp, fac.fac⟩

example {X Y : SimplicialObject C} (f : X ⟶ Y) :
    letI := (nativeΔop).modelCategory (C := C)
    (Cofibration f ↔ ∀ j, Cofibration ((Δ₁).latchingCorner f j)) ∧
    (Fibration f ↔ ∀ j, Fibration ((Δ₁).matchingCorner f j)) :=
  ⟨ReedyModel.cofibration_iff_source Δ₁ f, ReedyModel.fibration_iff_source Δ₁ f⟩

example (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))
    (Ff : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))
    {X Y : SimplicialObject C} (f : X ⟶ Y) :
    let left := ((nativeΔop).cofibrantFactorizationData Fc).factorizationData f
    let right := ((nativeΔop).fibrantFactorizationData Ff).factorizationData f
    (∀ j, Cofibration ((Δ₁).latchingCorner left.i j)) ∧
    (∀ j, trivialFibrations C ((Δ₁).matchingCorner left.p j)) ∧
    (∀ j, trivialCofibrations C ((Δ₁).latchingCorner right.i j)) ∧
    (∀ j, Fibration ((Δ₁).matchingCorner right.p j)) ∧
    left.i ≫ left.p = f ∧ right.i ≫ right.p = f := by
  dsimp only
  let _ := (nativeΔop).modelCategory (C := C)
  let left := ((nativeΔop).cofibrantFactorizationData Fc).factorizationData f
  let right := ((nativeΔop).fibrantFactorizationData Ff).factorizationData f
  exact ⟨(ReedyModel.cofibration_iff_source Δ₁ left.i).mp ((cofibration_iff left.i).mpr left.hi),
    (ReedyModel.trivialFibration_iff_source Δ₁ left.p).mp left.hp,
    (ReedyModel.trivialCofibration_iff_source Δ₁ right.i).mp right.hi,
    (ReedyModel.fibration_iff_source Δ₁ right.p).mp ((fibration_iff right.p).mpr right.hp),
    left.fac, right.fac⟩

example : (Δ₀).degree ⦋1⦌ = 1 := SimplexCategory.reedy_degree _

example : ((Δ₀).factor (SimplexCategory.δ (n := 0) 0)).middle =
    image (SimplexCategory.δ (n := 0) 0) := SimplexCategory.reedy_factor_middle _

example {i j : SimplexCategory} (f : i ⟶ j) :
    (Δ₀).factor f = SimplexCategory.reedyStructure.mapFactorizationData f :=
  (Δ₀).factor_unique f _ _

-- The old opposite of the explicit image choice agrees with the stock simplicial structure.
example : (Δ₀).op = SimplicialObject.reedyStructure :=
  CategoryTheory.ReedyStructure.ext _ _ rfl rfl rfl

example : IsEmpty (SimplicialObject.reedyStructure.Matching (Opposite.op ⦋0⦌)) :=
  inferInstance

-- The native lift exposes both equations directly on `CommSq.LiftStruct`.
example {A B X Y : CosimplicialObject C} {t : A ⟶ X} {b : B ⟶ Y}
    (i : A ⟶ B) (p : X ⟶ Y) (sq : CommSq t i p b)
    (hi : ∀ j, cofibrations C ((Δ₀).latchingCorner i j))
    (hp : ∀ j, trivialFibrations C ((Δ₀).matchingCorner p j)) :
    let lift := ReedyLifting.liftStruct Δ₀ i p sq hi hp
    i ≫ lift.l = t ∧ lift.l ≫ p = b := by
  let lift := ReedyLifting.liftStruct Δ₀ i p sq hi hp
  exact ⟨lift.fac_left, lift.fac_right⟩

end ReedyModelTest
