/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.Attachment

/-!
# Applying an enriched functor on cofibrant modules

The full DG subcategory retains all homogeneous maps. Thus scalar extension carries
shift comparisons and the block identities for a cofibrant attachment to the target.
-/

public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
namespace MathlibExt.DGPerfectExtension
universe u v
variable {k : Type u} [CommRing k] {E : Type v} [DGCategory k E] {P : E → Prop}

private def GrIso.full {X Y : DGFullSubcategory P} {p q : ℤ} (e : GrIso (k := k) X.obj Y.obj p q) :
    GrIso (k := k) X Y p q where
  degree := e.degree
  hom := e.hom
  inv := e.inv
  closed_hom := e.closed_hom
  closed_inv := e.closed_inv
  hi := by rw [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact e.hi
  ih := by rw [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact e.ih

private def Attachment.full {X Y Z : DGFullSubcategory P}
    (s : Attachment (k := k) X.obj Y.obj Z.obj) :
    Attachment (k := k) X Y Z where
  twist := s.twist
  i := s.i
  j := s.j
  p := s.p
  q := s.q
  dt := s.dt
  di := s.di
  dq := s.dq
  dj := by rw [post, DGFullSubcategory.dgComp_eq]; exact s.dj
  dp := by rw [pre, DGFullSubcategory.dgComp_eq]; exact s.dp
  ip := by rw [pre, DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact s.ip
  iq := by rw [pre, DGFullSubcategory.dgComp_eq]; exact s.iq
  jp := by rw [pre, DGFullSubcategory.dgComp_eq]; exact s.jp
  jq := by rw [pre, DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact s.jq
  total := by simp only [pre, DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact s.total

variable {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f} (L : ExtensionModel f R)

/-- The homogeneous isomorphism between the scalar extensions of two cofibrant modules. -/
def GrIso.extend {X Y : DGDerivedModules k C} {p q : ℤ} (e : GrIso (k := k) X.obj Y.obj p q) :
    GrIso (k := k) (L.functor.obj X).obj (L.functor.obj Y).obj p q := by
  simpa only [DGFullSubcategory.inclusion_obj] using
    ((GrIso.full (X := X) (Y := Y) e).map L.functor).map (DGFullSubcategory.inclusion k)

/-- The block maps after applying scalar extension to cofibrant modules. -/
def Attachment.extend {X Y Z : DGDerivedModules k C}
    (s : Attachment (k := k) X.obj Y.obj Z.obj) :
    Attachment (k := k) (L.functor.obj X).obj (L.functor.obj Y).obj (L.functor.obj Z).obj := by
  simpa only [DGFullSubcategory.inclusion_obj] using
    ((Attachment.full (X := X) (Y := Y) (Z := Z) s).map L.functor).map
      (DGFullSubcategory.inclusion k)

end MathlibExt.DGPerfectExtension
