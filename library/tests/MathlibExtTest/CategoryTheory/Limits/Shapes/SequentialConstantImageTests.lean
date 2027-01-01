/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialConstantImage
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Data.ZMod.Basic

/-!
# A common-image tower with non-epic bonding maps

Each stage is `ZMod 2 × ZMod 3`. The bonding maps preserve the first coordinate and
kill the second. The common-image cone retains a nonzero first-coordinate class.
The constructed section of the Roos difference also recovers a product row in
the discarded second coordinate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace SequentialConstantImageTests

abbrev C := AddCommGrpCat.{0}
abbrev Image : C := AddCommGrpCat.of (ZMod 2)
abbrev Fiber : C := AddCommGrpCat.of (ZMod 2 × ZMod 3)

def imageι : Image ⟶ Fiber :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ (x, 0)
      map_zero' := rfl
      map_add' := by
        intro x y
        change (x + y, (0 : ZMod 3)) = (x + y, (0 : ZMod 3) + 0)
        rw [zero_add] }

def firstProjection : Fiber ⟶ Image :=
  AddCommGrpCat.ofHom
    { toFun := Prod.fst
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

def bonding : Fiber ⟶ Fiber := firstProjection ≫ imageι

abbrev tower : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ ↦ Fiber) (fun _ ↦ bonding)

theorem tower_step (n : ℕ) :
    tower.map (homOfLE (Nat.le_succ n)).op = bonding :=
  Functor.ofOpSequence_map_homOfLE_succ (X := fun _ ↦ Fiber) (fun _ ↦ bonding) n

theorem imageι_comp_firstProjection : imageι ≫ firstProjection = 𝟙 Image := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

def coaugmentation : (Functor.const ℕᵒᵖ).obj Image ⟶ tower :=
  NatTrans.ofOpSequence (fun _ ↦ imageι) (fun n ↦ by
    let step : Fiber ⟶ Fiber := tower.map (homOfLE (Nat.le_succ n)).op
    change (𝟙 Image) ≫ imageι = imageι ≫ step
    have hStep : step = bonding := tower_step n
    have hBonding : imageι ≫ bonding = imageι :=
      (Category.assoc imageι firstProjection imageι).symm.trans
        ((congrArg (fun f : Image ⟶ Image ↦ f ≫ imageι) imageι_comp_firstProjection).trans
          (Category.id_comp imageι))
    have hComp : imageι ≫ step = imageι ≫ bonding :=
      congrArg (fun f : Fiber ⟶ Fiber ↦ imageι ≫ f) hStep
    exact (Category.id_comp imageι).trans (hComp.trans hBonding).symm)

theorem imageι_mono : Mono imageι := by
  apply (AddCommGrpCat.mono_iff_injective imageι).2
  intro x y h
  exact congrArg (fun z : ZMod 2 × ZMod 3 ↦ z.1) h

theorem coaugmentation_mono (n : ℕ) : Mono (coaugmentation.app (op n)) := by
  let a : Image ⟶ Fiber := coaugmentation.app (op n)
  change Mono a
  have ha : a = imageι := rfl
  exact (congrArg (fun f : Image ⟶ Fiber ↦ Mono f) ha).mpr imageι_mono

theorem bonding_quotient_zero (n : ℕ) :
    tower.map (homOfLE (Nat.le_succ n)).op ≫ cokernel.π (coaugmentation.app (op n)) = 0 := by
  let step : Fiber ⟶ Fiber := tower.map (homOfLE (Nat.le_succ n)).op
  let π : Fiber ⟶ cokernel imageι := cokernel.π imageι
  change step ≫ π = 0
  have hStep : step = bonding := tower_step n
  have hπ : imageι ≫ π = 0 := cokernel.condition imageι
  have hZero : firstProjection ≫ (0 : Image ⟶ cokernel imageι) = 0 := comp_zero
  exact (congrArg (fun f : Fiber ⟶ Fiber ↦ f ≫ π) hStep).trans
    ((Category.assoc firstProjection imageι π).trans
      ((congrArg (fun f : Image ⟶ cokernel imageι ↦ firstProjection ≫ f) hπ).trans hZero))

theorem bonding_not_epi (n : ℕ) : ¬ Epi (tower.map (homOfLE (Nat.le_succ n)).op) := by
  rw [tower_step]
  intro h
  obtain ⟨x, hx⟩ :=
    (AddCommGrpCat.epi_iff_surjective bonding).1 h ((0, 1) : ZMod 2 × ZMod 3)
  exact zero_ne_one (show (0 : ZMod 3) = 1 from
    congrArg (fun z : ZMod 2 × ZMod 3 ↦ z.2) hx)

theorem bonding_retains_first_coordinate :
    bonding ((1, 1) : ZMod 2 × ZMod 3) = ((1, 0) : ZMod 2 × ZMod 3) := rfl

theorem commonImageFactor_eq_firstProjection (n : ℕ) :
    constantImageFactor coaugmentation coaugmentation_mono bonding_quotient_zero n =
      firstProjection := by
  have : Mono imageι := imageι_mono
  let f : Fiber ⟶ Image :=
    constantImageFactor coaugmentation coaugmentation_mono bonding_quotient_zero n
  let step : Fiber ⟶ Fiber := tower.map (homOfLE (Nat.le_succ n)).op
  have hFactor : f ≫ imageι = step :=
    constantImageFactor_comp coaugmentation coaugmentation_mono bonding_quotient_zero n
  have hStep : step = firstProjection ≫ imageι := tower_step n
  exact (cancel_mono imageι).1 (hFactor.trans hStep)

def imageLimit : IsLimit (Cone.mk Image coaugmentation) :=
  isLimit_of_constantImage coaugmentation coaugmentation_mono bonding_quotient_zero

def comparisonCone : Cone tower :=
  Cone.mk Fiber ((Functor.const ℕᵒᵖ).map firstProjection ≫ coaugmentation)

theorem imageLimit_lift_eq_firstProjection : imageLimit.lift comparisonCone = firstProjection :=
  (imageLimit.uniq comparisonCone firstProjection (fun _ ↦ rfl)).symm

theorem imageLimit_lift_keeps_one :
    (imageLimit.lift comparisonCone) ((1, 1) : ZMod 2 × ZMod 3) = (1 : ZMod 2) := by
  exact (ConcreteCategory.congr_hom imageLimit_lift_eq_firstProjection
    ((1, 1) : ZMod 2 × ZMod 3)).trans rfl

theorem limOne_isZero : IsZero (sequentialLimOne tower) :=
  isZero_sequentialLimOne_of_constantImage coaugmentation coaugmentation_mono bonding_quotient_zero

def diagonalVector : Fiber ⟶ sequentialProduct tower :=
  Pi.lift (fun _ ↦ 𝟙 Fiber)

def firstProductLeg : sequentialProduct tower ⟶ Fiber :=
  Pi.π (fun n : ℕ ↦ tower.obj (op n)) 0

theorem roosSection_recovers_discarded_coordinate :
    (diagonalVector ≫
        (constantImageDifferenceSection coaugmentation coaugmentation_mono bonding_quotient_zero ≫
          sequentialDifference tower) ≫ firstProductLeg)
      ((0, 1) : ZMod 2 × ZMod 3) = ((0, 1) : ZMod 2 × ZMod 3) := by
  have hLeg : diagonalVector ≫ firstProductLeg = 𝟙 Fiber := Pi.lift_comp_π _ 0
  have hMorphism :
      diagonalVector ≫
          (constantImageDifferenceSection coaugmentation coaugmentation_mono bonding_quotient_zero ≫
            sequentialDifference tower) ≫ firstProductLeg = 𝟙 Fiber := by
    simpa only [constantImageDifferenceSection_comp_difference, Category.id_comp] using hLeg
  exact (ConcreteCategory.congr_hom hMorphism ((0, 1) : ZMod 2 × ZMod 3)).trans rfl

end SequentialConstantImageTests
