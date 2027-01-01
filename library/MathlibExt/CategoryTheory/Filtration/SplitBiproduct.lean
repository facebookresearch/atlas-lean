/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import MathlibExt.CategoryTheory.Filtration.FiniteComparison
meta import Mathlib.Tactic.FinCases

/-!
# The two original grades of a split biproduct filtration

The native filtration is the actual chain `0 ⟶ X ⟶ X ⊞ Y`, with structure
maps zero, the first biproduct inclusion and the identity. The two graded
objects are identified with `X` and `Y` by native cokernel isomorphisms.
Their original quotient projections characterize the identifications.

For arbitrary maps on the two summands, the original biproduct map is a
filtered coefficient. Its two graded maps are naturally identified with
the given summand maps. This earns the finite graded comparison hypotheses
from the actual summands, without assuming the underlying map is an Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace CategoryTheory.FilteredObject.SplitBiproduct

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The first original arrow of the three-level filtration. -/
abbrev lowerArrow : (0 : Fin 3) ⟶ (1 : Fin 3) := homOfLE (by decide)

/-- The second original arrow of the three-level filtration. -/
abbrev upperArrow : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)

/-- Native composable arrows give the actual zero, first-summand and full levels. -/
def filteredObject (X Y : C) : FilteredObject C (Fin 3) where
  X := X ⊞ Y
  filtration.toMonoOver := ComposableArrows.mk₂
    (show MonoOver.mk (0 : (0 : C) ⟶ X ⊞ Y) ⟶
        MonoOver.mk (biprod.inl : X ⟶ X ⊞ Y) from
      MonoOver.homMk (0 : (0 : C) ⟶ X) (by simp))
    (show MonoOver.mk (biprod.inl : X ⟶ X ⊞ Y) ⟶
        MonoOver.mk (𝟙 (X ⊞ Y)) from
      MonoOver.homMk (biprod.inl : X ⟶ X ⊞ Y) (by simp))

/-- The actual first level is the native zero object. -/
theorem bottom_isZero (X Y : C) : IsZero ((filteredObject X Y).filtration.obj 0) := by
  change IsZero (0 : C)
  exact isZero_zero C

/-- The actual full-level inclusion is the identity. -/
instance top_isIso (X Y : C) : IsIso ((filteredObject X Y).filtration.ι.app 2) := by
  change IsIso (𝟙 (X ⊞ Y))
  infer_instance

/-- The first original transition is zero because its source is zero. -/
theorem lowerStep_eq_zero (X Y : C) :
    (filteredObject X Y).filtration.diagram.map lowerArrow = (0 : (0 : C) ⟶ X) :=
  (bottom_isZero X Y).eq_of_src _ _

/-- The second original transition is the actual first-summand inclusion. -/
theorem upperStep_eq_inl (X Y : C) :
    (filteredObject X Y).filtration.diagram.map upperArrow =
      (biprod.inl : X ⟶ X ⊞ Y) := by
  have h := (filteredObject X Y).filtration.ι.naturality upperArrow
  change (filteredObject X Y).filtration.diagram.map upperArrow ≫ 𝟙 (X ⊞ Y) =
    biprod.inl ≫ 𝟙 (X ⊞ Y) at h
  exact Eq.trans (Category.comp_id ((filteredObject X Y).filtration.diagram.map upperArrow)).symm
    (Eq.trans h (Category.comp_id (biprod.inl : X ⟶ X ⊞ Y)))

/-- The first grade is the native cokernel of the original zero transition. -/
def lowerGradeIso (X Y : C) : gradedPiece lowerArrow (filteredObject X Y) ≅ X :=
  cokernelIsoOfEq (lowerStep_eq_zero X Y) ≪≫ cokernelZeroIsoTarget

/-- The second grade is the native cokernel of the original biproduct inclusion. -/
def upperGradeIso (X Y : C) : gradedPiece upperArrow (filteredObject X Y) ≅ Y :=
  cokernelIsoOfEq (upperStep_eq_inl X Y) ≪≫ cokernelBiprodInlIso

/-- The first native grade chart retains the actual original quotient projection. -/
@[reassoc]
theorem lowerGradeIso_π (X Y : C) :
    cokernel.π ((filteredObject X Y).filtration.diagram.map lowerArrow) ≫
        (lowerGradeIso X Y).hom = 𝟙 X := by
  let f : (0 : C) ⟶ X := (filteredObject X Y).filtration.diagram.map lowerArrow
  let z : (0 : C) ⟶ X := 0
  let r : cokernel f ≅ cokernel z := cokernelIsoOfEq (lowerStep_eq_zero X Y)
  let e : cokernel z ≅ X := cokernelZeroIsoTarget
  have hπ : cokernel.π f ≫ r.hom = cokernel.π z :=
    π_comp_cokernelIsoOfEq_hom (lowerStep_eq_zero X Y)
  have hzero : cokernel.π z ≫ e.hom = 𝟙 X := e.inv_hom_id
  change cokernel.π f ≫ (r.hom ≫ e.hom) = 𝟙 X
  exact Eq.trans (Category.assoc (cokernel.π f) r.hom e.hom).symm
    (Eq.trans (congrArg (fun g => g ≫ e.hom) hπ) hzero)

/-- The second native grade chart retains the actual original quotient projection. -/
@[reassoc]
theorem upperGradeIso_π (X Y : C) :
    cokernel.π ((filteredObject X Y).filtration.diagram.map upperArrow) ≫
        (upperGradeIso X Y).hom = (biprod.snd : X ⊞ Y ⟶ Y) := by
  let f : X ⟶ X ⊞ Y := (filteredObject X Y).filtration.diagram.map upperArrow
  let ι : X ⟶ X ⊞ Y := biprod.inl
  let r : cokernel f ≅ cokernel ι := cokernelIsoOfEq (upperStep_eq_inl X Y)
  let e : cokernel ι ≅ Y := cokernelBiprodInlIso
  have hπ : cokernel.π f ≫ r.hom = cokernel.π ι :=
    π_comp_cokernelIsoOfEq_hom (upperStep_eq_inl X Y)
  have hproj : cokernel.π ι ≫ e.hom = (biprod.snd : X ⊞ Y ⟶ Y) := by
    let s : ColimitCocone (parallelPair ι (0 : X ⟶ X ⊞ Y)) :=
      ⟨biprod.inlCokernelCofork X Y, biprod.isCokernelInlCokernelFork X Y⟩
    have hleg := colimit.isoColimitCocone_ι_hom s WalkingParallelPair.one
    change cokernel.π ι ≫ e.hom = (biprod.inlCokernelCofork X Y).π at hleg
    exact hleg.trans (biprod.inlCokernelCofork_π X Y)
  change cokernel.π f ≫ (r.hom ≫ e.hom) = (biprod.snd : X ⊞ Y ⟶ Y)
  exact Eq.trans (Category.assoc (cokernel.π f) r.hom e.hom).symm
    (Eq.trans (congrArg (fun g => g ≫ e.hom) hπ) hproj)

/-- The two given summand maps define the original filtered biproduct coefficient. -/
def map {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    filteredObject X Y ⟶ filteredObject X' Y' := by
  let Component (i : Fin 3) :=
    (filteredObject X Y).filtration.obj i ⟶ (filteredObject X' Y').filtration.obj i
  let app : ∀ i : Fin 3, Component i :=
    Fin.cases (motive := Component) (0 : (0 : C) ⟶ (0 : C))
      (Fin.cases (motive := fun i : Fin 2 => Component i.succ) a
        (Fin.cases (motive := fun i : Fin 1 => Component i.succ.succ)
          (biprod.map a b) (fun i : Fin 0 => Fin.elim0 i)))
  refine FilteredObject.homMk (biprod.map a b) app ?_
  intro i
  fin_cases i
  · change (0 : (0 : C) ⟶ (0 : C)) ≫ 0 = 0 ≫ biprod.map a b
    simp
  · change a ≫ (biprod.inl : X' ⟶ X' ⊞ Y') =
      (biprod.inl : X ⟶ X ⊞ Y) ≫ biprod.map a b
    exact (biprod.inl_map a b).symm
  · change biprod.map a b ≫ 𝟙 (X' ⊞ Y') = 𝟙 (X ⊞ Y) ≫ biprod.map a b
    exact Eq.trans (Category.comp_id (biprod.map a b)) (Category.id_comp (biprod.map a b)).symm

/-- The underlying coefficient is the actual original biproduct map. -/
@[simp]
theorem map_hom {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (map a b).hom = biprod.map a b := rfl

/-- The first original level coefficient is the given first summand map. -/
@[simp]
theorem map_app_one {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (map a b).natTrans.app 1 = a := rfl

/-- The full-level coefficient is the original biproduct map. -/
@[simp]
theorem map_app_two {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (map a b).natTrans.app 2 = biprod.map a b := rfl

/-- The first graded coefficient is naturally the original first summand map. -/
@[reassoc]
theorem lowerGradeIso_naturality {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    gradedPieceMap lowerArrow (map a b) ≫ (lowerGradeIso X' Y').hom =
      (lowerGradeIso X Y).hom ≫ a := by
  let π : X ⟶ gradedPiece lowerArrow (filteredObject X Y) :=
    cokernel.π ((filteredObject X Y).filtration.diagram.map lowerArrow)
  let π' : X' ⟶ gradedPiece lowerArrow (filteredObject X' Y') :=
    cokernel.π ((filteredObject X' Y').filtration.diagram.map lowerArrow)
  let e := (lowerGradeIso X' Y').hom
  have hleft : π ≫ gradedPieceMap lowerArrow (map a b) ≫ e = a :=
    Eq.trans (gradedPieceMap_π_assoc lowerArrow (map a b) e)
      (Eq.trans (congrArg (fun f : X ⟶ X' => f ≫ π' ≫ e) (map_app_one a b))
        (Eq.trans (congrArg (fun f => a ≫ f) (lowerGradeIso_π X' Y')) (Category.comp_id a)))
  have hright : π ≫ (lowerGradeIso X Y).hom ≫ a = a :=
    Eq.trans (lowerGradeIso_π_assoc X Y a) (Category.id_comp a)
  apply (cancel_epi (cokernel.π ((filteredObject X Y).filtration.diagram.map lowerArrow))).1
  exact Eq.trans hleft hright.symm

/-- The second graded coefficient is naturally the original second summand map. -/
@[reassoc]
theorem upperGradeIso_naturality {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    gradedPieceMap upperArrow (map a b) ≫ (upperGradeIso X' Y').hom =
      (upperGradeIso X Y).hom ≫ b := by
  let π : X ⊞ Y ⟶ gradedPiece upperArrow (filteredObject X Y) :=
    cokernel.π ((filteredObject X Y).filtration.diagram.map upperArrow)
  let π' : X' ⊞ Y' ⟶ gradedPiece upperArrow (filteredObject X' Y') :=
    cokernel.π ((filteredObject X' Y').filtration.diagram.map upperArrow)
  let e := (upperGradeIso X' Y').hom
  have hleft : π ≫ gradedPieceMap upperArrow (map a b) ≫ e = (biprod.snd : X ⊞ Y ⟶ Y) ≫ b :=
    Eq.trans (gradedPieceMap_π_assoc upperArrow (map a b) e)
      (Eq.trans (congrArg (fun f : X ⊞ Y ⟶ X' ⊞ Y' => f ≫ π' ≫ e) (map_app_two a b))
        (Eq.trans (congrArg (fun f => biprod.map a b ≫ f) (upperGradeIso_π X' Y'))
          (biprod.map_snd a b)))
  apply (cancel_epi (cokernel.π ((filteredObject X Y).filtration.diagram.map upperArrow))).1
  exact Eq.trans hleft (upperGradeIso_π_assoc X Y b).symm

/-- An actual first-summand Iso earns the first graded Iso through the native charts. -/
theorem lowerMap_isIso {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') [IsIso a] :
    IsIso ((gradedPieceFunctor lowerArrow).map (map a b)) := by
  have h : gradedPieceMap lowerArrow (map a b) =
      (lowerGradeIso X Y).hom ≫ a ≫ (lowerGradeIso X' Y').inv := by
    apply (cancel_mono (lowerGradeIso X' Y').hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, lowerGradeIso_naturality]
  change IsIso (gradedPieceMap lowerArrow (map a b))
  rw [h]
  infer_instance

/-- An actual second-summand Iso earns the second graded Iso through the native charts. -/
theorem upperMap_isIso {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') [IsIso b] :
    IsIso ((gradedPieceFunctor upperArrow).map (map a b)) := by
  have h : gradedPieceMap upperArrow (map a b) =
      (upperGradeIso X Y).hom ≫ b ≫ (upperGradeIso X' Y').inv := by
    apply (cancel_mono (upperGradeIso X' Y').hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, upperGradeIso_naturality]
  change IsIso (gradedPieceMap upperArrow (map a b))
  rw [h]
  infer_instance

end CategoryTheory.FilteredObject.SplitBiproduct
