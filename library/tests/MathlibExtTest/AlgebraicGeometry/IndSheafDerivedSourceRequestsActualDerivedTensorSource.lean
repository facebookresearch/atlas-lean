/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedTensorSource

/-!
For a field `k` and a locally compact Hausdorff space `X` with compact-sheaf and sheafification
data, compact and Ind tensor sources, cochain tensor data, and bounded cohomology and tensor
sources, the bounded tensor takes two quasi-isomorphisms to a quasi-isomorphism before localization
and, with the left bounded complex fixed, inverts right quasi-isomorphisms after localization.
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

attribute [local instance] tensorAbelianPreadditive HasDerivedCategory.standard

variable (k : Type) [Field k] (X : TopCat.{0}) [LocallyCompactSpace X] [T2Space X]
  [CompactSheafSource k X] [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
  (S : CompactTensorSource k X) (D : IndTensorSource k X S) [TensorCochainSource k X S D]
  (R : BoundedCohomologySource k X) (T : BoundedTensorSource k X S D)

include R in
example {A B : BoundedIndComplex k X × BoundedIndComplex k X} (f : A ⟶ B)
    (h₁ : QuasiIso f.1.hom) (h₂ : QuasiIso f.2.hom) :
    QuasiIso (((boundedCochainTensor k X S D T).map f).hom) := by
  let W := (boundedQuasiIso k X).prod (boundedQuasiIso k X)
  let F := boundedCochainTensor k X S D T ⋙ boundedQ k X R
  have h := (actual_derived_tensor_source k X S D R T).inverts
  have hF := (MorphismProperty.IsInvertedBy.iff_of_iso W (Functor.currying.counitIso.app F)).mp h
  have hi : IsIso (F.map f) := hF f ⟨h₁, h₂⟩
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (IndSheaf k X) _).mp
    ((IsBounded k X).ι.map_isIso (F.map f))

example (K : BoundedIndComplex k X) {L L' : BoundedIndComplex k X} (g : L ⟶ L')
    (hg : QuasiIso g.hom) : IsIso (((tensorBeforeDeriving k X S D R T).obj K).map g) := by
  let F := tensorBeforeDeriving k X S D R T
  have h := (actual_derived_tensor_source k X S D R T).inverts
  have hi := h (X := (K, L)) (Y := (K, L')) (𝟙 K, g) ⟨(boundedQuasiIso k X).id_mem K, hg⟩
  change IsIso ((F.map (𝟙 K)).app L ≫ (F.obj K).map g) at hi
  rwa [F.map_id, NatTrans.id_app, Category.id_comp] at hi
