/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PointwiseShortComplexHomologyDetection
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Algebra.Homology.Functor

/-!
# Actual native evaluation detects homology monomorphisms and epimorphisms

Native local homology comparisons express the original homology-map
component and evaluated homology map through the same actual maps.
The existing componentwise mono and epi criteria for natural
transformations then give the homology criteria. All comparison maps
are native; no desired component isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S T : ShortComplex (J ⥤ D)}

/-- Each original homology-map component is retained by the native evaluated homology maps. -/
theorem homologyMap_app_eq_evaluation_chart (a : S ⟶ T) (j : J) :
    (homologyMap a).app j =
      (S.mapHomologyIso ((evaluation J D).obj j)).inv ≫
        homologyMap (((evaluation J D).obj j).mapShortComplex.map a) ≫
          (T.mapHomologyIso ((evaluation J D).obj j)).hom := by
  let E := (evaluation J D).obj j
  have h := mapHomologyIso_hom_naturality a E
  apply (cancel_epi (S.mapHomologyIso E).hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h.symm

/-- The actual evaluated homology map is retained in the original native component charts. -/
theorem homologyMap_evaluation_eq_chart (a : S ⟶ T) (j : J) :
    homologyMap (((evaluation J D).obj j).mapShortComplex.map a) =
      (S.mapHomologyIso ((evaluation J D).obj j)).hom ≫
        (homologyMap a).app j ≫ (T.mapHomologyIso ((evaluation J D).obj j)).inv := by
  let E := (evaluation J D).obj j
  have h := mapHomologyIso_hom_naturality a E
  apply (cancel_mono (T.mapHomologyIso E).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- Native exact evaluation detects monicity of the actual original homology morphism. -/
theorem mono_homologyMap_iff_evaluations (a : S ⟶ T) :
    Mono (homologyMap a) ↔
      ∀ j : J, Mono (homologyMap (((evaluation J D).obj j).mapShortComplex.map a)) := by
  constructor
  · intro h j
    letI := h
    have hj : Mono ((homologyMap a).app j) := inferInstance
    letI := hj
    rw [homologyMap_evaluation_eq_chart]
    infer_instance
  · intro h
    apply (NatTrans.mono_iff_mono_app (homologyMap a)).mpr
    intro j
    letI := h j
    rw [homologyMap_app_eq_evaluation_chart]
    infer_instance

/-- Native exact evaluation detects epicity of the actual original homology morphism. -/
theorem epi_homologyMap_iff_evaluations (a : S ⟶ T) :
    Epi (homologyMap a) ↔
      ∀ j : J, Epi (homologyMap (((evaluation J D).obj j).mapShortComplex.map a)) := by
  constructor
  · intro h j
    letI := h
    have hj : Epi ((homologyMap a).app j) := inferInstance
    letI := hj
    rw [homologyMap_evaluation_eq_chart]
    infer_instance
  · intro h
    apply (NatTrans.epi_iff_epi_app (homologyMap a)).mpr
    intro j
    letI := h j
    rw [homologyMap_app_eq_evaluation_chart]
    infer_instance

end CategoryTheory.ShortComplex
