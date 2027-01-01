/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGScalarExtensionModels

/-!
# Invertible closed homogeneous maps

Closed maps of opposite degrees with inverse composites encode both shifts and ordinary
isomorphisms. They are preserved by enriched functors.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
namespace MathlibExt.DGPerfectExtension
universe u v w
variable {k : Type u} [CommRing k] {E : Type v} [DGCategory k E] {E' : Type w} [DGCategory k E']

/-- Mutually inverse closed homogeneous maps in complementary degrees. -/
structure GrIso (X Y : E) (p q : ℤ) where
  /-- The two degrees add to zero. -/
  degree : p + q = 0
  /-- The forward homogeneous comparison. -/
  hom : DGHom k p X Y
  /-- The inverse homogeneous comparison. -/
  inv : DGHom k q Y X
  /-- The forward comparison is closed. -/
  closed_hom : dgDifferential k p hom = 0
  /-- The inverse comparison is closed. -/
  closed_inv : dgDifferential k q inv = 0
  /-- The forward comparison followed by the reverse is the identity. -/
  hi : dgComp k hom inv degree = dgId k X
  /-- The reverse comparison followed by the forward is the identity. -/
  ih : dgComp k inv hom ((add_comm ..).trans degree) = dgId k Y

namespace GrIso
variable {X Y Z : E} {p q m n : ℤ} (e : GrIso (k := k) X Y p q)

/-- Reverse the two homogeneous comparison maps. -/
def symm : GrIso (k := k) Y X q p :=
  ⟨(add_comm ..).trans e.degree, e.inv, e.hom, e.closed_inv, e.closed_hom, e.ih, e.hi⟩

/-- The image of a homogeneous isomorphism under a DG functor. -/
def map (F : EnrichedFunctor (Cochains k) E E') : GrIso (k := k) (F.obj X) (F.obj Y) p q where
  degree := e.degree
  hom := F.dgMap p e.hom
  inv := F.dgMap q e.inv
  closed_hom := F.dgDifferential_dgMap_eq_zero e.closed_hom
  closed_inv := F.dgDifferential_dgMap_eq_zero e.closed_inv
  hi := ((F.dgMap_dgComp e.hom e.inv e.degree).symm.trans (congrArg _ e.hi)).trans (F.dgMap_dgId X)
  ih := ((F.dgMap_dgComp e.inv e.hom ((add_comm ..).trans e.degree)).symm.trans
    (congrArg _ e.ih)).trans (F.dgMap_dgId Y)

/-- Precomposing successively with inverse homogeneous comparisons recovers the original map. -/
theorem cancel {A : E} {s t : ℤ} (a : DGHom k s X A) (ht : q + s = t) :
    dgComp k e.hom (dgComp k e.inv a ht) (show p + t = s by have h := e.degree; omega) = a := by
  rw [← dgComp_assoc k e.hom e.inv a e.degree ht (show p + q + s = s by rw [e.degree, zero_add]),
    e.hi, dgId_dgComp]

/-- Postcomposing successively with inverse homogeneous comparisons recovers the original map. -/
theorem cancelRight {A : E} {s t : ℤ} (a : DGHom k s A X) (ht : s + p = t) :
    dgComp k (dgComp k a e.hom ht) e.inv (show t + q = s by have h := e.degree; omega) = a := by
  rw [dgComp_assoc k a e.hom e.inv ht e.degree (show s + p + q = s by rw [add_assoc, e.degree,
      add_zero]),
    e.hi, dgComp_dgId]

/-- Compose homogeneous isomorphisms, specifying the two resulting degrees. -/
def trans (d : GrIso (k := k) Y Z m n) (i j : ℤ) (hi : p + m = i) (hj : n + q = j) :
    GrIso (k := k) X Z i j := by
  have ep := e.degree
  have dp := d.degree
  refine ⟨by omega, dgComp k e.hom d.hom hi, dgComp k d.inv e.inv hj, ?_, ?_, ?_, ?_⟩
  · rw [dgDifferential_dgComp, e.closed_hom, d.closed_hom, zero_dgComp, dgComp_zero, smul_zero,
        add_zero]
  · rw [dgDifferential_dgComp, e.closed_inv, d.closed_inv, zero_dgComp, dgComp_zero, smul_zero,
        add_zero]
  · rw [dgComp_assoc k e.hom d.hom _ hi (show m + j = q by omega) (by omega), d.cancel e.inv hj]
    exact e.hi
  · rw [dgComp_assoc k d.inv e.inv _ hj (show q + i = m by omega) (by omega)]
    exact (congrArg (fun a : DGHom k m Y Z => dgComp k d.inv a (by omega))
        (e.symm.cancel d.hom hi)).trans d.ih

end GrIso

end MathlibExt.DGPerfectExtension
