/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CellLifting
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.FiberColimits
public import Mathlib.CategoryTheory.SmallObject.Construction
public import Mathlib.CategoryTheory.LiftingProperties.Limits

/-! # One stage attaching all free disks required by an augmentation -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k}

/-- The small family of boundary inclusions, indexed by object and degree. -/
abbrev cells (i : C × ℤ) := boundary i.1 i.2

variable {P M : RightModule k C} (ε : P ⟶ M)

/-- Attach a disk for every square from a sphere boundary to the current augmentation. -/
abbrev successor := SmallObject.functorObj (cells (C := C)) ε

/-- The transition from the old stage to the enlarged one. -/
abbrev inclusion : P ⟶ successor ε := SmallObject.ιFunctorObj cells ε

/-- The new augmentation extends the old one by the prescribed disk maps. -/
abbrev nextAugmentation : successor ε ⟶ M := SmallObject.πFunctorObj cells ε

/-- The inclusion is a relative projective cell map. -/
theorem inclusion_lifts {A B : RightModule k C} (q : A ⟶ B) (hq : IsModuleTrivialFibration q) :
    HasLiftingProperty (inclusion ε) q := by
  let I := MorphismProperty.ofHoms (cells (C := C))
  have hI : I.rlp q := by
    intro X Y f hf
    cases hf with
    | mk i => exact boundary_lifts i.1 i.2 q hq
  have hcop : (MorphismProperty.coproducts.{u} I).rlp q := by
    rwa [MorphismProperty.rlp_coproducts]
  have hp : (MorphismProperty.coproducts.{u} I).pushouts.rlp q := by
    rwa [MorphismProperty.rlp_pushouts]
  exact hp _ (SmallObject.attachCellsιFunctorObj cells ε).pushouts_coproducts

private theorem fill_from_disk {P' : RightModule k C} (inc : P ⟶ P') (aug : P' ⟶ M)
    (x : Cᵒᵖ) (n : ℤ) (z : (P.toEnrichedFunctor.obj x).X (n + 1))
    (hz : (P.toEnrichedFunctor.obj x).d (n + 1) (n + 1 + 1) z = 0)
    (b : (M.toEnrichedFunctor.obj x).X n) (l : disk x.unop n ⟶ P')
    (hl : boundary x.unop n ≫ l = sphereMap x.unop (n + 1) P z hz ≫ inc)
    (he : l ≫ aug = diskMap x.unop n M b) :
    ∃ a : (P'.toEnrichedFunctor.obj x).X n, (P'.toEnrichedFunctor.obj x).d n (n + 1) a =
      (moduleComponent inc x).f (n + 1) z ∧ (moduleComponent aug x).f n a = b := by
  let X := x.unop
  let top := sphereMap X (n + 1) P z hz
  refine ⟨(moduleComponent l x).f n (diskGenerator X n), ?_, ?_⟩
  · have h := congrArg (fun f ↦ (moduleComponent f x).f (n + 1) (generator X (n + 1))) hl
    exact (diskMap_boundary l).symm.trans (h.trans ((comp_eval top inc x _ _).trans
      (congrArg ((moduleComponent inc x).f (n + 1)) (sphereMap_generator X _ P z hz))))
  · exact (comp_eval l aug x _ _).symm.trans
      ((congrArg (fun f ↦ (moduleComponent f x).f n (diskGenerator X n)) he).trans
        (diskMap_generator X n M b))

private theorem free_square (x : Cᵒᵖ) (n : ℤ) (z : (P.toEnrichedFunctor.obj x).X (n + 1))
    (hz : (P.toEnrichedFunctor.obj x).d (n + 1) (n + 1 + 1) z = 0)
    (b : (M.toEnrichedFunctor.obj x).X n)
    (hb : (moduleComponent ε x).f (n + 1) z = (M.toEnrichedFunctor.obj x).d n (n + 1) b) :
    CommSq (sphereMap x.unop (n + 1) P z hz) (boundary x.unop n) ε (diskMap x.unop n M b) := by
  constructor
  apply sphereMap_ext
  rw [comp_eval, sphereMap_generator, diskMap_boundary, diskMap_generator]
  exact hb

/-- The next stage supplies a primitive in the required fiber and degree over each specified
primitive of the augmented cycle. -/
theorem successor_fills (x : Cᵒᵖ) (n : ℤ) (z : (P.toEnrichedFunctor.obj x).X (n + 1))
    (hz : (P.toEnrichedFunctor.obj x).d (n + 1) (n + 1 + 1) z = 0)
    (b : (M.toEnrichedFunctor.obj x).X n)
    (hb : (moduleComponent ε x).f (n + 1) z = (M.toEnrichedFunctor.obj x).d n (n + 1) b) :
    ∃ a : ((successor ε).toEnrichedFunctor.obj x).X n,
      ((successor ε).toEnrichedFunctor.obj x).d n (n + 1) a = (moduleComponent (inclusion ε) x).f
        (n + 1) z ∧ (moduleComponent (nextAugmentation ε) x).f n a = b := by
  obtain ⟨l, hl, he⟩ := SmallObject.ιFunctorObj_extension (cells (C := C)) (πX := ε)
    (i := (x.unop, n)) (sphereMap x.unop _ P z hz) (diskMap x.unop n M b)
    (free_square ε x n z hz b hb)
  exact fill_from_disk (inclusion ε) (nextAugmentation ε) x n z hz b l hl he

end MathlibExt.CategoryTheory.DGModuleCells
