/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.LinearAlgebra.TensorProduct.Pi
public import MathlibExt.AlgebraicGeometry.HiggsSmoothScalarCoordinates

/-!
# Coordinates for the sheafified tensor

Before sheafification, a finite frame on the first factor identifies the tensor on each
subopen with a tuple of sections of the second factor. Local bijectivity of the
sheafification unit and gluing each component prove that these are still the coordinates
after sheafification.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.HiggsPresentationFrames

open CategoryTheory TopologicalSpace Opposite
open KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicReconstructionInterfaces HarmonicHolomorphicModuleModels
open HarmonicHolomorphicFrameModels HolomorphicCotangentModuleModels HolomorphicSheafHiggsModels
open HiggsSmoothRealizationModels HolomorphicSmoothScalarModels
open HarmonicHolomorphicSectionKernels HolomorphicCoefficientSheaves ManifoldDifferentialForms
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]

open scoped TensorProduct

variable [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)} (F : Frames E r)
  (G : HolomorphicModules (n := n) (M := M)) (i : Fin F.count) {U V : Opens M}

/-- Given sheafification with locally bijective units, map the presheaf tensor of the
holomorphic modules `E` and `G` to the underlying presheaf of their sheaf tensor by the unit. -/
def unitTensor (E : HolomorphicModules (n := n) (M := M)) :
    holomorphicPresheafTensor E G ⟶ (holomorphicTensor E G).val :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 (holomorphicStructureRing (n := n) (M := M)).obj)).unit.app (holomorphicPresheafTensor E G)

lemma local_tensor (E : HolomorphicModules (n := n) (M := M)) :
    (Opens.grothendieckTopology M).W ((PresheafOfModules.toPresheaf _).map (unitTensor G E)) := by
  unfold unitTensor
  erw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
  exact GrothendieckTopology.W_toSheafify _ _

/-- On an open `U` in a rank-`r` frame `i` of `E`, identify the presheaf tensor of `E` and
`G` over `U` with `r` sections of `G` over `U`, linearly over the holomorphic scalars on `U`. -/
def rawCoords (a : U ≤ F.domain i) :
    (holomorphicPresheafTensor E G).obj (op U) ≃ₗ[HolomorphicScalars (n := n) U]
      (Fin r → G.val.obj (op U)) :=
  let R := HolomorphicScalars (n := n) U
  TensorProduct.congr ((F.frame i).coordinates U a) (LinearEquiv.refl R (G.val.obj (op U)))
    ≪≫ₗ TensorProduct.comm R _ _ ≪≫ₗ TensorProduct.piScalarRight R R _ _

omit [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
    [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}] in
lemma raw_pure (a : U ≤ F.domain i) (s : E.val.obj (op U)) (t : G.val.obj (op U))
    (k : Fin r) :
    F.rawCoords G i a (s ⊗ₜ[HolomorphicScalars (n := n) U] t) k =
      (F.frame i).coordinates U a s k • t := by
  rfl

omit [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
    [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}] in
lemma raw_restrict (a : U ≤ F.domain i) (h : V ≤ U)
    (z : (holomorphicPresheafTensor E G).obj (op U)) (k : Fin r) :
    F.rawCoords G i (h.trans a)
      (((holomorphicPresheafTensor E G).map (homOfLE h).op).hom z) k =
      res G h (F.rawCoords G i a z k) := by
  change E.val.obj (op U) ⊗[HolomorphicScalars (n := n) U] G.val.obj (op U) at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    unfold res at *
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hx, hy]
  | tmul s t =>
    have e : ((holomorphicPresheafTensor E G).map (homOfLE h).op).hom
        (s ⊗ₜ[HolomorphicScalars (n := n) U] t) =
      res E h s ⊗ₜ[HolomorphicScalars (n := n) V] res G h t := rfl
    rw [e, raw_pure, raw_pure]
    unfold res
    rw [LocalFreePresentation.restriction _ U V a]
    exact (G.val.map_smul (homOfLE h).op _ _).symm

lemma inj_unit (a : U ≤ F.domain i) :
    Function.Injective ((unitTensor G E).app (op U)).hom := by
  let f := (PresheafOfModules.toPresheaf _).map (unitTensor G E)
  have hi : Presheaf.IsLocallyInjective (Opens.grothendieckTopology M) f :=
    (((Opens.grothendieckTopology M).W_iff_isLocallyBijective f).mp (local_tensor G E)).1
  intro s t eq
  apply (F.rawCoords G i a).injective
  funext k
  apply cover_ext
  intro x
  have hx := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology M) f s t eq
  obtain ⟨V, g, hg, hy⟩ := hx x.val x.property
  refine ⟨V, g.le, hy, ?_⟩
  rw [← F.raw_restrict G i a, ← F.raw_restrict G i a]
  exact congrArg (fun z ↦ F.rawCoords G i (g.le.trans a) z k) hg

lemma surj_unit (a : U ≤ F.domain i) :
    Function.Surjective ((unitTensor G E).app (op U)).hom := by
  let f := (PresheafOfModules.toPresheaf _).map (unitTensor G E)
  let P := holomorphicPresheafTensor E G
  let Q := holomorphicTensor E G
  have hs : Presheaf.IsLocallySurjective (Opens.grothendieckTopology M) f :=
    (((Opens.grothendieckTopology M).W_iff_isLocallyBijective f).mp (local_tensor G E)).2
  intro z
  have hl (x : U) : ∃ V : Opens M, ∃ h : V ≤ U, x.val ∈ V ∧
      ∃ s : P.obj (op V), ((unitTensor G E).app (op V)).hom s = res Q h z := by
    have hz := Presheaf.imageSieve_mem (Opens.grothendieckTopology M) f z
    obtain ⟨V, g, ⟨s, he⟩, hv⟩ := hz x.val x.property
    exact ⟨V, g.le, hv, s, he⟩
  choose W b hx t ht using hl
  have hc : U ≤ iSup W := fun x h ↦ Opens.mem_iSup.mpr ⟨⟨x, h⟩, hx _⟩
  have hr (x : U) (Y : Opens M) (g : Y ≤ W x) :
      ((unitTensor G E).app (op Y)).hom ((P.map (homOfLE g).op).hom (t x)) =
        res Q (g.trans (b x)) z := by
    refine (PresheafOfModules.naturality_apply (unitTensor G E) (homOfLE g).op (t x)).trans ?_
    exact (congrArg (res Q g) (ht x)).trans (res_res Q (b x) g z)
  have gl (k : Fin r) : ∃ s : G.val.obj (op U), ∀ x, res G (b x) s =
      F.rawCoords G i ((b x).trans a) (t x) k := by
    apply glue_cover G W b hc
    intro x y
    rw [← F.raw_restrict, ← F.raw_restrict]
    let g : W x ⊓ W y ≤ W x := inf_le_left
    let h : W x ⊓ W y ≤ W y := inf_le_right
    have eq := F.inj_unit G i (g.trans ((b x).trans a))
      ((hr x _ g).trans (hr y _ h).symm)
    exact congrArg (fun z ↦ F.rawCoords G i (g.trans ((b x).trans a)) z k) eq
  choose s h using gl
  refine ⟨(F.rawCoords G i a).symm s, ?_⟩
  apply cover_ext Q
  intro x
  refine ⟨W x, b x, hx x, ?_⟩
  have he : (P.map (homOfLE (b x)).op).hom ((F.rawCoords G i a).symm s) = t x := by
    apply (F.rawCoords G i ((b x).trans a)).injective
    funext k
    rw [F.raw_restrict G i a, LinearEquiv.apply_symm_apply]
    exact h k x
  refine (PresheafOfModules.naturality_apply (unitTensor G E) (homOfLE (b x)).op _).symm.trans ?_
  exact (congrArg ((unitTensor G E).app (op (W x))).hom he).trans (ht x)

/-- On any subopen of frame `i` of `E`, identify the sections of the sheafified tensor of `E`
and any holomorphic module `G` with tuples of sections of `G`, using
`TensorProduct.piScalarRight` before sheafification. -/
public def tensorCoords (a : U ≤ F.domain i) :
    (holomorphicTensor E G).val.obj (op U) ≃ₗ[HolomorphicScalars (n := n) U]
      (Fin r → G.val.obj (op U)) :=
  (LinearEquiv.ofBijective ((unitTensor G E).app (op U)).hom
    ⟨F.inj_unit G i a, F.surj_unit G i a⟩).symm ≪≫ₗ F.rawCoords G i a

lemma tensor_unit (a : U ≤ F.domain i) (s : (holomorphicPresheafTensor E G).obj (op U)) :
    F.tensorCoords G i a (((unitTensor G E).app (op U)).hom s) = F.rawCoords G i a s := by
  unfold tensorCoords
  rw [LinearEquiv.trans_apply]
  exact congrArg (F.rawCoords G i a) (LinearEquiv.symm_apply_apply _ s)

/-- For a pure section over any open inside frame `i`, each tensor coordinate is the
corresponding coefficient of the first section times the second section. -/
public theorem tensor_pure (a : U ≤ F.domain i) (s : E.val.obj (op U)) (t : G.val.obj (op U))
    (k : Fin r) :
    F.tensorCoords G i a (holomorphicTensorSection E G U s t) k =
      (F.frame i).coordinates U a s k • t := by
  exact congrFun (F.tensor_unit G i a (s ⊗ₜ[HolomorphicScalars (n := n) U] t)) k

/-- On nested opens inside frame `i`, the coordinates of a section of the sheafified tensor with
`G` restrict component by component. -/
public theorem tensor_res (a : U ≤ F.domain i) (h : V ≤ U)
    (z : (holomorphicTensor E G).val.obj (op U)) (k : Fin r) :
    F.tensorCoords G i (h.trans a) (res (holomorphicTensor E G) h z) k =
      res G h (F.tensorCoords G i a z k) := by
  obtain ⟨z, rfl⟩ := F.surj_unit G i a z
  have e : res (holomorphicTensor E G) h (((unitTensor G E).app (op U)).hom z) =
      ((unitTensor G E).app (op V)).hom
        (((holomorphicPresheafTensor E G).map (homOfLE h).op).hom z) :=
    (PresheafOfModules.naturality_apply (unitTensor G E) (homOfLE h).op z).symm
  rw [e, tensor_unit, tensor_unit, raw_restrict]

/-- On a subopen of frame `i`, every sheafified tensor section with second factor `G` expands in
the frame columns tensored with its coordinate sections. -/
public theorem tensor_expansion (a : U ≤ F.domain i) (z : (holomorphicTensor E G).val.obj (op U)) :
    ∑ k, holomorphicTensorSection E G U (F.col i a k) (F.tensorCoords G i a z k) = z := by
  apply (F.tensorCoords G i a).injective
  rw [map_sum]
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · rw [tensor_pure, coords_col, Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [tensor_pure, coords_col, Pi.single_eq_of_ne (Ne.symm hj), zero_smul]
  · simp

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
