/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Skyscraper
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource

/-! # Compact tensor support on the two-point indiscrete space -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace ZeroObject
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource

open scoped TensorProduct

local instance : TopologicalSpace Bool := ⊤

-- Independently, every subset of this two-point space is compact.
example (F G : TopCat.Sheaf (ModuleCat ℚ) (TopCat.of Bool)) :
    IsCompactSupported ℚ (TopCat.of Bool)
      ((ordinaryTensor ℚ (TopCat.of Bool)).obj (F, G)) :=
  (isCompactSupported_iff ℚ (TopCat.of Bool) _).2 (Set.toFinite _).isCompact

open scoped Classical in
private noncomputable def zeroSkyscraper : TopCat.Sheaf (ModuleCat ℚ) (TopCat.of Bool) :=
  skyscraperSheaf (false : TopCat.of Bool) (0 : ModuleCat ℚ)

-- Independently of the compactness theorem, tensoring with the zero skyscraper gives
-- zero stalks: each section module of the pointwise tensor is subsingleton.
open scoped Classical in
private theorem zero_tensor_stalk (G : TopCat.Sheaf (ModuleCat ℚ) (TopCat.of Bool))
    (x : TopCat.of Bool) :
    IsZero (((ordinaryTensor ℚ (TopCat.of Bool)).obj (zeroSkyscraper, G)).presheaf.stalk x) := by
  let H := skyscraperPresheafFunctor (C := ModuleCat ℚ) (X := TopCat.of Bool) false
  let _ : H.IsRightAdjoint :=
    (skyscraperPresheafStalkAdjunction (C := ModuleCat ℚ) (X := TopCat.of Bool) false).isRightAdjoint
  let _ : H.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isRightAdjoint H
  have hLeft : IsZero (H.obj (0 : ModuleCat ℚ)) := H.map_isZero (isZero_zero _)
  apply (ordinaryTensor_stalk_isZero_iff ℚ (TopCat.of Bool) zeroSkyscraper G x).2
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  let _ : F.IsLeftAdjoint :=
    (skyscraperPresheafStalkAdjunction (C := ModuleCat ℚ) x).isLeftAdjoint
  let _ : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint F
  apply F.map_isZero
  apply Functor.isZero
  intro U
  change IsZero ((H.obj (0 : ModuleCat ℚ)).obj U ⊗ G.presheaf.obj U)
  rw [ModuleCat.isZero_of_iff_subsingleton]
  have hU : IsZero ((H.obj (0 : ModuleCat ℚ)).obj U) :=
    ((CategoryTheory.evaluation _ _).obj U).map_isZero hLeft
  let _ := ModuleCat.subsingleton_of_isZero hU
  change Subsingleton ((H.obj (0 : ModuleCat ℚ)).obj U ⊗[ℚ] G.presheaf.obj U)
  infer_instance

example (G : TopCat.Sheaf (ModuleCat ℚ) (TopCat.of Bool)) :
    ordinarySupport ℚ (TopCat.of Bool)
      ((ordinaryTensor ℚ (TopCat.of Bool)).obj (zeroSkyscraper, G)) = ∅ := by
  apply Set.subset_empty_iff.mp
  exact (ordinarySupport_subset_iff ℚ (TopCat.of Bool) _ isClosed_empty).2
    (fun x _ ↦ zero_tensor_stalk G x)

-- The public source applies to compact generators without a Hausdorff assumption.
example (F G : (IsCompactSupported ℚ (TopCat.of Bool)).FullSubcategory) :
    IsCompactSupported ℚ (TopCat.of Bool)
      ((ordinaryTensor ℚ (TopCat.of Bool)).obj (F.obj, G.obj)) :=
  (actual_compact_tensor_source ℚ (TopCat.of Bool)).compact F G
