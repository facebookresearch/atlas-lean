/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.GeneratorIsomorphisms
public import MathlibExt.CategoryTheory.DGPerfectExtension.GeneratorLifts

/-!
# Cofibrancy of native finite cells

A one-term shifted cell is homogeneously isomorphic to a representable. Induction by
triangular extensions lifts graded maps with acyclic kernel, hence lifts closed maps.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
namespace MathlibExt.DGPerfectExtension
universe u
variable {k : Type u} [CommRing k] {C : DGCat k}

private def elementaryShift (X : DGShiftClosure C) :
    GrIso (k := k) ((DGShiftClosure.ι k).obj X.obj) X (-X.shift) X.shift := by
  obtain ⟨c, n⟩ := X
  let O := (DGShiftClosure.ι k).obj c
  let Y := (DGShiftClosure.shiftFunctor k n).obj O
  have e : Y = (⟨c, n⟩ : DGShiftClosure C) := by
    change (⟨c, 0 + n⟩ : DGShiftClosure C) = _
    rw [zero_add]
  change GrIso (k := k) O (⟨c, n⟩ : DGShiftClosure C) (-n) n
  rw [← e]
  exact ⟨neg_add_cancel n, DGShiftClosure.toShift k O n, DGShiftClosure.fromShift k O n,
    DGShiftClosure.dgDifferential_toShift k O n, DGShiftClosure.dgDifferential_fromShift k O n,
    DGShiftClosure.dgComp_toShift_fromShift k O n, DGShiftClosure.dgComp_fromShift_toShift k O n⟩

/-- The homogeneous, closed comparison of a shifted one-term cell with its generator. -/
@[no_expose] def singleFrame (U : DGAdditiveClosure (DGShiftClosure C)) [Subsingleton U.ι]
    (i : U.ι) :
    GrIso (k := k) ((rawCellEmbedding C).obj (U.X i).obj) (DGTwistedObject.ofObj k U)
      (-(U.X i).shift) (U.X i).shift := by
  let e : GrIso (k := k) ((DGAdditiveClosure.embedding k).obj (U.X i)) U 0 0 :=
    ⟨rfl, DGAdditiveClosure.single k U i, DGAdditiveClosure.proj k U i,
      DGAdditiveClosure.dgDifferential_single k U i, DGAdditiveClosure.dgDifferential_proj k U i,
      DGAdditiveClosure.dgComp_single_proj_self k U i,
        DGAdditiveClosure.dgComp_proj_single_of_subsingleton k U i⟩
  exact (((elementaryShift (U.X i)).map (DGAdditiveClosure.embedding k)).trans e _ _ (add_zero _)
      (zero_add _)).map
    (DGTwistedObject.embedding k)

/-- An object with zero identity satisfies the lifting criterion: every map out of it vanishes. -/
theorem zeroLifts {A B X : RightModule k C} {p : DGHom k 0 A B} (hid : dgId k X = 0) :
    LiftsAt X p := by
  have allzero {Z : RightModule k C} {n : ℤ} (z : DGHom k n X Z) : z = 0 := by
    calc z = pre (dgId k X) z := (dgId_dgComp k _).symm
         _ = 0 := (congrArg (pre · z) hid).trans (zero_dgComp k ..)
  exact ⟨fun _ b => ⟨0, (zero_dgComp k ..).trans (allzero b).symm⟩,
    fun i j _ b _ _ => ⟨0, zero_dgComp k .., (map_zero ((dgHomComplex k X A).d i j).hom).trans
        (allzero b).symm⟩⟩

/-- The identity matrix of a cell with no summands vanishes. -/
theorem emptyId (P : TwistedCells C) [IsEmpty P.obj.ι] : dgId k P = 0 :=
  (DGTwistedObject.dgHomEquiv k P P 0).injective (DGAdditiveClosure.dgHom_ext k fun i =>
      isEmptyElim i)

/-- Maps out of a native finite cell lift degreewise with acyclic kernel against trivial
fibrations. -/
theorem cell_lifts (P : FiniteCellDG C) {A B : RightModule k C} (p : A ⟶ B) (hp :
    IsModuleTrivialFibration p) :
    LiftsAt (cellModule P) (asCycle p).val := by
  rw [cellModule_realization]
  let F := rawCell C
  apply finiteCellInduction (fun T => LiftsAt (F.obj T) (asCycle p).val) _ _ _ _ P
  · intro T h
    exact zeroLifts ((F.dgMap_dgId T).symm.trans ((congrArg _ (emptyId T)).trans (map_zero _)))
  · intro U hU
    rcases isEmpty_or_nonempty U.ι with he | hne
    · exact zeroLifts ((F.dgMap_dgId _).symm.trans ((congrArg _ (emptyId
          (DGTwistedObject.ofObj k U))).trans (map_zero _)))
    · obtain ⟨i⟩ := hne
      let e := (singleFrame U i).map F
      apply LiftsAt.ofGrIso e
      exact LiftsAt.ofGrIso (grOfIso (generatorIso (U.X i).obj)) (lifts_generator _ p hp)
  · intro U V g hg hu hv
    exact ((Attachment.native g hg).map F).lifts ((mem_dgCycles k).mp (asCycle p).property) hu hv
  · intro U V a b da db ab ba hV
    let e : GrIso (k := k) U V 0 0 := ⟨rfl, a, b, da, db, ab, ba⟩
    exact hV.ofGrIso (e.symm.map F)

/-- All objectwise trivial fibrations induce surjections on graded maps with acyclic kernel. -/
abbrev Liftable (M : RightModule k C) : Prop := ∀ {A B : RightModule k C} (p : A ⟶ B),
    IsModuleTrivialFibration p → LiftsAt M (asCycle p).val

/-- A graded lift of a closed map becomes closed after subtracting a primitive in the kernel. -/
theorem cof_of_liftable {M : RightModule k C} (h : Liftable M) : IsCofibrantModule M := by
  intro A B p hp b
  obtain ⟨a, ha⟩ := (h p hp).onto 0 (asCycle b).val
  have db := (mem_dgCycles k).mp (asCycle b).property
  have dp := (mem_dgCycles k).mp (asCycle p).property
  have hd : post (dgDifferential k 0 a) (asCycle p).val = 0 := (d_post a _ dp).symm.trans
      ((congrArg (dgDifferential k 0) ha).trans db)
  obtain ⟨c, hc, dc⟩ := (h p hp).primitive 0 1 rfl _ hd (dgDifferential_dgDifferential k a)
  have d : dgDifferential k 0 (a - c) = 0 := by rw [map_sub, show dgDifferential k 0 c = _ from dc,
      sub_self]
  refine ⟨mapOfClosed d, (DGFunctor.homEquivDGCycles k _ _).injective (Subtype.ext ?_)⟩
  rw [DGFunctor.homEquivDGCycles_comp, dgCompZero_def, cycle_mapOfClosed]
  exact (sub_post a c _).trans (by rw [ha, hc, sub_zero])

/-- A finite one-sided cell module is projectively cofibrant. -/
theorem cell_cofibrant (P : FiniteCellDG C) : IsCofibrantModule (cellModule P) :=
  cof_of_liftable (fun p hp => cell_lifts P p hp)

end MathlibExt.DGPerfectExtension
