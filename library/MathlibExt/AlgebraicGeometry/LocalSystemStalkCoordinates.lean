/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Stalk coordinates of a local coefficient frame
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels

variable {M : Type} [TopologicalSpace M]

/-- Local coefficient-frame sections give the actual normalized stalk coordinates. -/
def native_local_system_stalk_coordinates (G : CoefficientSheaf (M := M))
    (U : Opens M) (r : ℕ) (F : LocalCoefficientFrame G U r) (x : M) (hx : x ∈ U) :
    LocalStalkCoordinates F x hx := by
  let sectionOf : FiberCoordinates r →ₗ[ℂ] G.obj.obj (op U) :=
    (F.coordinates U le_rfl).symm.toLinearMap.comp (LocallyConstant.constₗ ℂ)
  let toStalk : FiberCoordinates r →ₗ[ℂ] coefficientStalk G x :=
    (TopCat.Presheaf.germ (X := TopCat.of M) G.obj U x hx).hom.comp sectionOf
  have coord (W : Opens M) (i : W ⟶ U) (v : FiberCoordinates r) (y : W) :
      F.coordinates W i.le ((G.obj.map i.op).hom (sectionOf v)) y = v := by
    refine (F.restriction U W le_rfl i.le i.le (sectionOf v) y).trans ?_
    simp only [sectionOf, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  have inj : Function.Injective toStalk := by
    intro v w h
    obtain ⟨W, hxW, i, j, he⟩ := TopCat.Presheaf.germ_eq (X := TopCat.of M) G.obj x hx hx
      (sectionOf v) (sectionOf w) h
    exact (coord W i v ⟨x, hxW⟩).symm.trans
      ((congrArg (fun s => F.coordinates W i.le s ⟨x, hxW⟩) he).trans (coord W j w ⟨x, hxW⟩))
  have germ (V : Opens M) (a : V ≤ U) (hV : x ∈ V) (s : G.obj.obj (op V)) :
      (TopCat.Presheaf.germ (X := TopCat.of M) G.obj V x hV).hom s =
        toStalk (F.coordinates V a s ⟨x, hV⟩) := by
    obtain ⟨T, hT, hxT, hconst⟩ := (F.coordinates V a s).isLocallyConstant.exists_open ⟨x, hV⟩
    let W : Opens M := ⟨Subtype.val '' T, V.isOpen.isOpenMap_subtype_val T hT⟩
    have hxW : x ∈ W := ⟨⟨x, hV⟩, hxT, rfl⟩
    have b : W ≤ V := Set.image_subset_range _ _ |>.trans (by simp)
    refine TopCat.Presheaf.germ_ext (X := TopCat.of M) G.obj W hxW (homOfLE b)
      (homOfLE (b.trans a)) ?_
    apply (F.coordinates W (b.trans a)).injective
    apply LocallyConstant.ext
    rintro ⟨_, y, hy, rfl⟩
    exact (F.restriction V W a (b.trans a) b s _).trans
      ((hconst y hy).trans (coord W (homOfLE (b.trans a)) _ _).symm)
  have surj : Function.Surjective toStalk := by
    intro t
    obtain ⟨V, a, hV, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq (X := TopCat.of M) G.obj t hx
    exact ⟨_, (germ V a hV s).symm⟩
  let e := LinearEquiv.ofBijective toStalk ⟨inj, surj⟩
  exact ⟨e.symm, fun V a hV s => e.symm_apply_eq.mpr (germ V a hV s)⟩
