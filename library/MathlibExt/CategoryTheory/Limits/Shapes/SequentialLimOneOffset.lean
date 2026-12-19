/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneSuccessor
public import Mathlib.CategoryTheory.Whiskering
meta import Lean.Elab.Tactic.Omega

/-!
# Finite offsets of the original sequential Roos cokernel

The index functor sends m to N+m and uses the original tower maps. Arithmetic
index comparisons relate offset zero to the original tower and offset N+1 to
the successor of offset N. The existing successor cokernel Iso therefore
gives a natural Iso for every finite offset, with no split-transition premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

/-- The actual offset indices, with their original order morphisms. -/
def sequentialOffsetIndex (N : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj m := op (N + m.unop)
  map {m k} f := (homOfLE (Nat.add_le_add_left (leOfHom f.unop) N)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

variable {C : Type u} [Category.{v} C]

/-- The offset diagram keeps exactly the original objects A(N+m). -/
abbrev sequentialOffsetTower (A : ℕᵒᵖ ⥤ C) (N : ℕ) : ℕᵒᵖ ⥤ C :=
  sequentialOffsetIndex N ⋙ A

/-- Coefficient maps of offset towers use the same original components. -/
abbrev sequentialOffsetMap {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) (N : ℕ) :
    sequentialOffsetTower A N ⟶ sequentialOffsetTower B N :=
  Functor.whiskerLeft (sequentialOffsetIndex N) α

@[simp]
theorem sequentialOffsetTower_obj (A : ℕᵒᵖ ⥤ C) (N m : ℕ) :
    (sequentialOffsetTower A N).obj (op m) = A.obj (op (N + m)) := rfl

@[simp]
theorem sequentialOffsetMap_app {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) (N m : ℕ) :
    (sequentialOffsetMap α N).app (op m) = α.app (op (N + m)) := rfl

/-- Offset towers form the native precomposition functor. -/
abbrev sequentialOffsetFunctor (N : ℕ) : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C).obj (sequentialOffsetIndex N)

/-- The zero-offset index comparison is the actual arithmetic equality 0+m=m. -/
def sequentialOffsetZeroIndexComponent (m : ℕᵒᵖ) : op (0 + m.unop) ≅ m :=
  eqToIso (congrArg op (Nat.zero_add m.unop))

/-- The successor comparison is the actual equality (N+1)+m=N+(m+1). -/
def sequentialOffsetSuccIndexComponent (N : ℕ) (m : ℕᵒᵖ) :
    op ((N + 1) + m.unop) ≅ op (N + (m.unop + 1)) :=
  eqToIso (congrArg op (by omega))

/-- The original zero-offset tower is canonically the same tower. -/
def sequentialOffsetZeroTowerIso (A : ℕᵒᵖ ⥤ C) : sequentialOffsetTower A 0 ≅ A :=
  NatIso.ofComponents (fun m => A.mapIso
    (show (sequentialOffsetIndex 0).obj m ≅ m from sequentialOffsetZeroIndexComponent m)) (by
    intro m k f
    change A.map ((sequentialOffsetIndex 0).map f) ≫
        A.map (sequentialOffsetZeroIndexComponent k).hom =
      A.map (sequentialOffsetZeroIndexComponent m).hom ≫ A.map f
    have h : (sequentialOffsetIndex 0).map f ≫
        (sequentialOffsetZeroIndexComponent k).hom =
      (sequentialOffsetZeroIndexComponent m).hom ≫ f := Subsingleton.elim _ _
    exact (A.map_comp ((sequentialOffsetIndex 0).map f)
      (sequentialOffsetZeroIndexComponent k).hom).symm.trans
      ((congrArg (fun g : op (0 + m.unop) ⟶ k => A.map g) h).trans
        (A.map_comp (sequentialOffsetZeroIndexComponent m).hom f)))

/-- Offset N+1 is the actual successor of the offset-N tower. -/
def sequentialOffsetSuccTowerIso (A : ℕᵒᵖ ⥤ C) (N : ℕ) :
    sequentialOffsetTower A (N + 1) ≅ sequentialSuccessorTower (sequentialOffsetTower A N) :=
  NatIso.ofComponents (fun m => A.mapIso
    (show (sequentialOffsetIndex (N + 1)).obj m ≅
        (sequentialOffsetIndex N).obj (sequentialSuccessorIndex.obj m) from
      sequentialOffsetSuccIndexComponent N m)) (by
    intro m k f
    change A.map ((sequentialOffsetIndex (N + 1)).map f) ≫
        A.map (sequentialOffsetSuccIndexComponent N k).hom =
      A.map (sequentialOffsetSuccIndexComponent N m).hom ≫
        A.map ((sequentialOffsetIndex N).map (sequentialSuccessorIndex.map f))
    have h : (sequentialOffsetIndex (N + 1)).map f ≫
        (sequentialOffsetSuccIndexComponent N k).hom =
      (sequentialOffsetSuccIndexComponent N m).hom ≫
        (sequentialOffsetIndex N).map (sequentialSuccessorIndex.map f) := Subsingleton.elim _ _
    exact (A.map_comp ((sequentialOffsetIndex (N + 1)).map f)
      (sequentialOffsetSuccIndexComponent N k).hom).symm.trans
      ((congrArg (fun g : op ((N + 1) + m.unop) ⟶ op (N + (k.unop + 1)) => A.map g) h).trans
        (A.map_comp (sequentialOffsetSuccIndexComponent N m).hom
          ((sequentialOffsetIndex N).map (sequentialSuccessorIndex.map f)))))

/-- Arbitrary coefficient maps preserve the actual zero-offset comparison. -/
theorem sequentialOffsetZeroTowerIso_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialOffsetMap α 0 ≫ (sequentialOffsetZeroTowerIso B).hom =
      (sequentialOffsetZeroTowerIso A).hom ≫ α := by
  apply NatTrans.ext
  funext m
  change α.app (op (0 + m.unop)) ≫ B.map (sequentialOffsetZeroIndexComponent m).hom =
    A.map (sequentialOffsetZeroIndexComponent m).hom ≫ α.app m
  exact (α.naturality (sequentialOffsetZeroIndexComponent m).hom).symm

/-- Arbitrary coefficient maps preserve the actual successor-offset comparison. -/
theorem sequentialOffsetSuccTowerIso_naturality {A B : ℕᵒᵖ ⥤ C}
    (α : A ⟶ B) (N : ℕ) :
    sequentialOffsetMap α (N + 1) ≫ (sequentialOffsetSuccTowerIso B N).hom =
      (sequentialOffsetSuccTowerIso A N).hom ≫
        sequentialSuccessorMap (sequentialOffsetMap α N) := by
  apply NatTrans.ext
  funext m
  change α.app (op ((N + 1) + m.unop)) ≫
      B.map (sequentialOffsetSuccIndexComponent N m).hom =
    A.map (sequentialOffsetSuccIndexComponent N m).hom ≫ α.app (op (N + (m.unop + 1)))
  exact (α.naturality (sequentialOffsetSuccIndexComponent N m).hom).symm

/-- The zero-offset comparison is natural over the category of all towers. -/
def sequentialOffsetZeroNatIso : sequentialOffsetFunctor (C := C) 0 ≅ 𝟭 (ℕᵒᵖ ⥤ C) :=
  NatIso.ofComponents sequentialOffsetZeroTowerIso
    (fun α => sequentialOffsetZeroTowerIso_naturality α)

/-- The successor-offset comparison is natural over the category of all towers. -/
def sequentialOffsetSuccNatIso (N : ℕ) : sequentialOffsetFunctor (C := C) (N + 1) ≅
    sequentialOffsetFunctor N ⋙ sequentialSuccessorFunctor :=
  NatIso.ofComponents (fun A => sequentialOffsetSuccTowerIso A N)
    (fun α => sequentialOffsetSuccTowerIso_naturality α N)

section Cokernels

variable [Preadditive C] [HasCountableProducts C] [HasCokernels C]

/-- Every finite offset preserves the same original Roos cokernel functor. -/
def sequentialLimOneOffsetNatIso : ∀ N : ℕ,
    sequentialLimOneFunctor (C := C) ≅ sequentialOffsetFunctor N ⋙ sequentialLimOneFunctor
  | 0 => (Functor.isoWhiskerRight sequentialOffsetZeroNatIso sequentialLimOneFunctor ≪≫
      Functor.leftUnitor sequentialLimOneFunctor).symm
  | N + 1 => sequentialLimOneOffsetNatIso N ≪≫
      Functor.isoWhiskerLeft (sequentialOffsetFunctor N) sequentialLimOneSuccessorNatIso ≪≫
      (Functor.associator (sequentialOffsetFunctor N) sequentialSuccessorFunctor
        sequentialLimOneFunctor).symm ≪≫
      Functor.isoWhiskerRight (sequentialOffsetSuccNatIso N).symm sequentialLimOneFunctor

/-- The component Iso compares the original cokernel with that of A(N+m). -/
abbrev sequentialLimOneOffsetIso (A : ℕᵒᵖ ⥤ C) (N : ℕ) :
    sequentialLimOne A ≅ sequentialLimOne (sequentialOffsetTower A N) :=
  (sequentialLimOneOffsetNatIso N).app A

/-- All offset cokernel Isos preserve arbitrary original tower maps. -/
@[reassoc]
theorem sequentialLimOneOffsetIso_naturality {A B : ℕᵒᵖ ⥤ C}
    (α : A ⟶ B) (N : ℕ) :
    sequentialLimOneMap α ≫ (sequentialLimOneOffsetIso B N).hom =
      (sequentialLimOneOffsetIso A N).hom ≫ sequentialLimOneMap (sequentialOffsetMap α N) :=
  (sequentialLimOneOffsetNatIso N).hom.naturality α

end Cokernels

end CategoryTheory.Limits
