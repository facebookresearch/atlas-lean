/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.SingleLiftHomologyNormalization
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation

/-!
# Homology normalization of the actual derived single-to-truncation map

The existing singleton comparison is normalized through the native single
homology isomorphism. Its defining lift recovers the truncation homology
comparison, and the truncation-unit naturality gives the original projection.
These characteristics determine the degree-n map of homologyToTruncGE.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace DerivedCategory.Plus

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The existing normalized singleton lift recovers the original truncated homology comparison. -/
lemma truncGELTIsoSingle_homology_characteristic (n : ℤ) (K : Plus C) :
    (homologyFunctor C n).map
        (truncGELTIsoHomologyFunctorCompSingleFunctor (C := C) n).hom.app K ≫
      (singleFunctorCompHomologyFunctorIso (C := C) n).hom.app
        ((homologyFunctor C n).obj K) =
      (truncGELTCompHomologyFunctorIso (C := C) n).hom.app K := by
  dsimp only [truncGELTIsoHomologyFunctorCompSingleFunctor]
  exact Functor.singleLiftHomologyNormalization
    (singleFunctor C n) (homologyFunctor C n) (singleFunctorCompHomologyFunctorIso n)
    _ (homologyFunctor C n) ((TStructure.t (C := C)).truncGELT n (n + 1))
    _ (truncGELTCompHomologyFunctorIso n) K

/-- The one-step homology comparison retains the original lower-truncation projection. -/
lemma truncGELTCompHomologyFunctorIso_projection (n : ℤ) (K : Plus C) :
    (truncGELTCompHomologyFunctorIso (C := C) n).hom.app K ≫
        (homologyFunctor C n).map ((TStructure.t.truncGEπ n).app K) =
      (homologyFunctor C n).map
        ((TStructure.t.truncGE n).map ((TStructure.t.truncLTι (n + 1)).app K)) := by
  let H := homologyFunctor C n
  let L := ((TStructure.t (C := C)).truncLT (n + 1)).obj K
  let u := ((TStructure.t (C := C)).truncLTι (n + 1)).app K
  let e := (truncGECompHomologyFunctorIso (C := C) n n le_rfl).app L
  have he : e.hom = H.map (((TStructure.t (C := C)).truncGEπ n).app L) := by
    simp [e, truncGECompHomologyFunctorIso]
  have hL : (truncLTCompHomologyFunctorIso (C := C) (n + 1) n (by omega)).hom.app K =
      H.map u := by simp [u, truncLTCompHomologyFunctorIso]
  have hg : (truncGELTCompHomologyFunctorIso (C := C) n).hom.app K =
      e.inv ≫ H.map u := by
    simp only [truncGELTCompHomologyFunctorIso, Iso.trans_hom, NatTrans.comp_app,
      isoWhiskerLeft_hom, whiskerLeft_app, Iso.symm_hom,
      Functor.associator_hom_app, Category.id_comp, hL]
  have hn : H.map u ≫ H.map (((TStructure.t (C := C)).truncGEπ n).app K) =
      e.hom ≫ H.map ((TStructure.t.truncGE n).map u) := by
    rw [he, ← H.map_comp, ← H.map_comp]
    exact congrArg (fun f => H.map f)
      (((TStructure.t (C := C)).truncGEπ n).naturality u)
  rw [hg]
  apply (cancel_epi e.hom).1
  simp only [Category.assoc, e.hom_inv_id_assoc]
  exact hn

/-- The actual derived single map has the native single chart followed by the original projection. -/
lemma homologyToTruncGE_homology_characteristic (n : ℤ) (K : Plus C) :
    (homologyFunctor C n).map ((homologyToTruncGE (C := C) n).app K) =
      (singleFunctorCompHomologyFunctorIso (C := C) n).hom.app
          ((homologyFunctor C n).obj K) ≫
        (homologyFunctor C n).map ((TStructure.t.truncGEπ n).app K) := by
  let H := homologyFunctor C n
  let E := (truncGELTIsoHomologyFunctorCompSingleFunctor (C := C) n).app K
  let e := H.mapIso E
  let γ := (truncGELTCompHomologyFunctorIso (C := C) n).hom.app K
  let η := (singleFunctorCompHomologyFunctorIso (C := C) n).hom.app (H.obj K)
  let u := ((TStructure.t (C := C)).truncLTι (n + 1)).app K
  have h₁ : e.hom ≫ η = γ := truncGELTIsoSingle_homology_characteristic n K
  have h₂ : γ ≫ H.map ((TStructure.t.truncGEπ n).app K) =
      H.map ((TStructure.t.truncGE n).map u) :=
    truncGELTCompHomologyFunctorIso_projection n K
  rw [homologyToTruncGE_app, H.map_comp]
  apply (cancel_epi e.hom).1
  change e.hom ≫ (e.inv ≫ H.map ((TStructure.t.truncGE n).map u)) =
    e.hom ≫ (η ≫ H.map ((TStructure.t.truncGEπ n).app K))
  calc
    _ = H.map ((TStructure.t.truncGE n).map u) := by rw [e.hom_inv_id_assoc]
    _ = γ ≫ H.map ((TStructure.t.truncGEπ n).app K) := h₂.symm
    _ = (e.hom ≫ η) ≫ H.map ((TStructure.t.truncGEπ n).app K) := by rw [h₁]
    _ = _ := Category.assoc _ _ _

end DerivedCategory.Plus
