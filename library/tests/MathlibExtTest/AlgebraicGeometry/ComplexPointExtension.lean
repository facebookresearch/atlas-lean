/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ComplexPointExtension

/-!
# Normalizations at the valued point of the base change of `Spec ℂ`

Given a standard archimedean place `N` at `v`, conjugating `N.embedding` changes the extension's
value on `i` at the same valued point.
The extension preserves distances between arbitrary elements of the completed residue field.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry PlacewiseMetrizedLineModels HermitianModelRestrictions
open WantedExt.AlgebraicGeometry.HermitianModels

namespace MathlibExtTest.ComplexPointExtension

private abbrev base := Over.mk (𝟙 (Spec (.of ℂ)))

variable {A : AdelicField ℂ} (v : A.places)

private def specPoint : ValuedLineFibres.Point (A.completion v) (placeScheme A base v) := by
  let Y := placeScheme A base v
  let isoY : IsIso Y.hom := by
    change IsIso (pullback.snd (𝟙 _) _)
    infer_instance
  let x := inv Y.hom (IsLocalRing.closedPoint (A.completion v))
  let e := (Scheme.Spec.residueFieldIsoOfField (Y.hom x)).symm ≪≫ asIso (Y.hom.residueFieldMap x)
  let t := e.commRingCatIsoToRingEquiv
  refine ⟨x, (NormedField.toAbsoluteValue _).comp (f := t.symm.toRingHom) t.symm.injective, ?_⟩
  intro a
  change ‖t.symm (BerkovichAnalytification.scalarMap _ Y x a)‖ = ‖a‖
  have h : t a = BerkovichAnalytification.scalarMap _ Y x a :=
    congrArg (fun g : CommRingCat.of (A.completion v) ⟶ Y.left.residueField x ↦ g a)
      (Y.hom.residueFieldIsoOfField_inv_residueFieldMap x)
  rw [← h, t.symm_apply_apply]

private def conjugatePlace (N : StandardArchimedeanPlace (A := A) v) :
    StandardArchimedeanPlace (A := A) v where
  embedding := (starRingEnd ℂ).comp N.embedding
  isometry a := (Complex.norm_conj _).trans (N.isometry a)

-- At the same valued point, conjugating the chosen ground embedding changes the value of i.
example (N : StandardArchimedeanPlace (A := A) v) :
    let p := specPoint (A := A) v
    let y := ValuedLineFibres.completionUnit _ _ p
      (BerkovichAnalytification.scalarMap _ _ p.schemePoint (A.embedding v Complex.I))
    (complexPointExtension v N p).1.embedding y ≠
      (complexPointExtension v (conjugatePlace v N) p).1.embedding y := by
  dsimp only
  rw [(complexPointExtension v N _).property,
    (complexPointExtension v (conjugatePlace v N) _).property]
  let f := N.embedding.comp (A.embedding v)
  change f Complex.I ≠ (starRingEnd ℂ) (f Complex.I)
  have hs : f Complex.I ^ 2 = Complex.I ^ 2 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h <;> rw [h] <;> intro he <;>
    have him := congrArg Complex.im he <;> norm_num at him

-- Distances are preserved on the whole completion, not just on images of base scalars.
example (N : StandardArchimedeanPlace (A := A) v)
    (x y : ValuedLineFibres.CompletedResidue _ _ (specPoint (A := A) v)) :
    let E := (complexPointExtension v N (specPoint v)).1
    dist (E.embedding x) (E.embedding y) = dist x y := by
  dsimp only
  rw [dist_eq_norm, ← map_sub, (complexPointExtension v N (specPoint v)).1.isometry, dist_eq_norm]

end MathlibExtTest.ComplexPointExtension
