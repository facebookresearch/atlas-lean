/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.FiniteCellCofibrancy
public import MathlibExt.CategoryTheory.DGPerfectExtension.CofibrantAction

/-!
# Scalar extension of empty cells and shifted generators

A closed homogeneous comparison transports the normalized extension of a representable
to its shift. An object with zero identity remains such after applying an enriched functor.
-/

public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
namespace MathlibExt.DGPerfectExtension
universe u
variable {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f}

/-- The right module of a twisted cell, without a one-sidedness condition. -/
abbrev realized {C : DGCat k} (T : TwistedCells C) := (rawCell C).obj T
/-- Bundle the realized module as a cofibrant object using its lifting property. -/
abbrev bundleCell {C : DGCat k} (T : TwistedCells C) (h : Liftable (realized T)) :
    DGDerivedModules k C :=
  ⟨realized T, cof_of_liftable h⟩

/-- The realized module is liftable and its extension is isomorphic to a one-sided cell. -/
@[expose] def CellImage (L : ExtensionModel f R) (T : TwistedCells C) : Prop :=
  ∃ (h : Liftable (realized T)) (P : FiniteCellDG D),
    Nonempty (GrIso (k := k) (L.functor.obj (bundleCell T h)).obj (realized P.obj) 0 0)

private theorem realized_id_zero {C : DGCat k} (U : TwistedCells C) [IsEmpty U.obj.ι] : dgId k
    (realized U) = 0 :=
  ((rawCell C).dgMap_dgId U).symm.trans ((congrArg _ (emptyId U)).trans (map_zero _))

/-- An empty twisted cell `U` satisfies `CellImage L U`: its realized module is liftable, and its
extension is isomorphic to the module of some finite cell. -/
theorem emptyImage (L : ExtensionModel f R) (U : TwistedCells C) [IsEmpty U.obj.ι] :
    CellImage L U := by
  let Q : DGAdditiveClosure (DGShiftClosure D) := ⟨PEmpty, PEmpty.elim⟩
  let T := DGTwistedObject.ofObj k Q
  have hU := realized_id_zero U
  have hT : dgId k (realized T) = 0 := realized_id_zero T
  have h : Liftable (realized U) := fun _ _ => zeroLifts hU
  let X := bundleCell U h
  have hX : dgId k X = 0 := (DGFullSubcategory.dgId_eq k X).trans hU
  have hY : dgId k (L.functor.obj X).obj = 0 := (DGFullSubcategory.dgId_eq k
      (L.functor.obj X)).symm.trans
    ((L.functor.dgMap_dgId X).symm.trans ((congrArg _ hX).trans (map_zero _)))
  exact ⟨h, ⟨T, DGTwistedObject.isOneSided_ofObj Q⟩, ⟨⟨rfl, 0, 0, map_zero _, map_zero _,
      (zero_dgComp ..).trans hY.symm, (zero_dgComp ..).trans hT.symm⟩⟩⟩

/-- For a zero-twist sum of at most one shifted generator, including the empty sum, the realized
module is liftable and its extension is isomorphic to the module of some finite cell. -/
theorem singleImage (L : ExtensionModel f R) (U : DGAdditiveClosure (DGShiftClosure C))
    [Subsingleton U.ι] :
    CellImage L (DGTwistedObject.ofObj k U) := by
  rcases isEmpty_or_nonempty U.ι with h | h
  · exact emptyImage L _
  obtain ⟨i⟩ := h
  let x := (U.X i).obj
  let n := (U.X i).shift
  let T := DGTwistedObject.ofObj k U
  let e : GrIso (k := k) (generator x).obj (realized T) (-n) n :=
    (grOfIso (generatorIso x)).trans ((singleFrame U i).map (rawCell C)) _ _ (zero_add _)
        (add_zero _)
  have hT : Liftable (realized T) := fun p hp => LiftsAt.ofGrIso e (lifts_generator x p hp)
  let d := f.obj x
  let V : DGAdditiveClosure (DGShiftClosure D) := ⟨PUnit, fun _ => ⟨d, n⟩⟩
  let P : FiniteCellDG D := ⟨DGTwistedObject.ofObj k V, DGTwistedObject.isOneSided_ofObj V⟩
  let t : GrIso (k := k) (generator d).obj (realized P.obj) (-n) n :=
    (grOfIso (generatorIso d)).trans ((singleFrame V PUnit.unit).map (rawCell D)) _ _ (zero_add _)
        (add_zero _)
  let v := GrIso.extend L (X := generator x) (Y := bundleCell T hT) e
  let a := grOfIso (extensionRepresentable L x)
  refine ⟨hT, P, ⟨?_⟩⟩
  exact (v.symm.trans a n (-n) (add_zero _) (zero_add _)).trans t 0 0 (add_neg_cancel _)
      (add_neg_cancel _)

/-- Strict closed isomorphisms preserve the finite-cell image property. -/
theorem transportImage (L : ExtensionModel f R) {U V : TwistedCells C} (e : GrIso (k := k) U V 0 0)
    (hV : CellImage L V) : CellImage L U := by
  obtain ⟨h, P, ⟨a⟩⟩ := hV
  let t := e.map (rawCell C)
  have hu : Liftable (realized U) := fun p hp => LiftsAt.ofGrIso t.symm (h p hp)
  refine ⟨hu, P, ⟨?_⟩⟩
  exact (GrIso.extend L (X := bundleCell U hu) (Y := bundleCell V h) t).trans a 0 0 rfl rfl

end MathlibExt.DGPerfectExtension
