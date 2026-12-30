/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsPresentationFrames

/-!
# From holomorphic sections to smooth sections

The coordinates in the frame chosen at a point give a section of the smooth bundle.
Coordinate changes identify it in every other frame. Its transpose under scalar extension is
the forward comparison.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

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

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)} (F : Frames E r)
  {U V : Opens M} (i : Fin F.count)

/-- Evaluate a section over `U` in frame `i` at a point of their overlap, using restriction to
the intersection. -/
def value (s : E.val.obj (op U)) (x : U) (hi : x.val ∈ F.domain i) : FiberCoordinates r :=
  F.vec i (U := U ⊓ F.domain i) inf_le_right
    ((E.val.map (homOfLE inf_le_left).op).hom s) ⟨x.val, x.property, hi⟩

/-- On any smaller open contained in `U` and frame `i`, pointwise evaluation equals the
coordinates of the restricted section. -/
lemma value_eq (a : V ≤ F.domain i) (h : V ≤ U) (s : E.val.obj (op U))
    (x : V) :
    F.value i s ⟨x.val, h x.property⟩ (a x.property) =
      F.vec i a ((E.val.map (homOfLE h).op).hom s) x := by
  let q : V ≤ U ⊓ F.domain i := le_inf h a
  have e : (E.val.map (homOfLE h).op).hom s =
      (E.val.map (homOfLE q).op).hom
        ((E.val.map (homOfLE (inf_le_left : U ⊓ F.domain i ≤ U)).op).hom s) :=
    E.val.map_comp_apply _ _ s
  rw [e, F.vec_res i inf_le_right q]
  rfl

/-- Assign to each section over `U` the bundle section in the frames chosen pointwise by `F`. -/
def raw (U : Opens M) (s : E.val.obj (op U)) : RoughSection F.bundle U :=
  fun x ↦ F.value (F.index x.val) s x (F.mem x.val)

/-- At a point of `U` in frame `i`, the bundle section of an original section has its evaluated
`i` coordinates. -/
lemma coordinate_raw (s : E.val.obj (op U)) (x : U) (hi : x.val ∈ F.domain i) :
    coordinateSection F.bundle i U (F.raw U s) x.val = F.value i s x hi := by
  let j := F.index x.val
  let V := U ⊓ F.domain j ⊓ F.domain i
  have a : V ≤ F.domain j := inf_le_left.trans inf_le_right
  have b : V ≤ F.domain i := inf_le_right
  have h : V ≤ U := inf_le_left.trans inf_le_left
  let y : V := ⟨x.val, ⟨x.property, F.mem x.val⟩, hi⟩
  rw [coordinateSection, dite_eq_left x.property]
  change F.change j i x.val (F.value j s x (F.mem x.val)) = _
  rw [change_apply]
  exact (congrArg (F.changeMatrix j i x.val *ᵥ ·) (F.value_eq j a h s y)).trans
    ((F.transfer j i a b _ y).trans (F.value_eq i b h s y).symm)

/-- The bundle section of any original section over any open is smooth in every frame. -/
lemma raw_smooth (U : Opens M) (s : E.val.obj (op U)) :
    IsSmoothSection F.bundle U (F.raw U s) := by
  intro i
  let V := U ⊓ F.domain i
  apply contMDiffOn_pi_module_iff.mpr
  intro k
  refine (holomorphic_on (U := V) (fun x ↦ coordinateSection F.bundle i U (F.raw U s) x k) ?_).2
  have eq : (fun x : V ↦ coordinateSection F.bundle i U (F.raw U s) x.val k) =
      ((F.frame i).coordinates V inf_le_right
        ((E.val.map (homOfLE inf_le_left).op).hom s) k).val :=
    funext fun x ↦ congrFun (F.coordinate_raw i s ⟨x.val, x.property.1⟩ x.property.2) k
  rw [eq]
  exact Subtype.property _

/-- Passing to the bundle section commutes with restriction along every inclusion of opens. -/
lemma raw_res (h : V ≤ U) (s : E.val.obj (op U)) :
    F.raw V ((E.val.map (homOfLE h).op).hom s) = restrictSection F.bundle h (F.raw U s) := by
  funext x
  let j := F.index x.val
  let Y := V ⊓ F.domain j
  let y : Y := ⟨x.val, x.property, F.mem x.val⟩
  have g : Y ≤ V := inf_le_left
  have e := F.value_eq j inf_le_right (g.trans h) s y
  exact ((congrArg (fun t ↦ F.vec j (U := Y) inf_le_right t y)
    (E.val.map_comp_apply (homOfLE h).op (homOfLE g).op s)).symm.trans e.symm)

/-- The bundle section of a sum over `U` is the sum of the two bundle sections. -/
lemma raw_add (s t : E.val.obj (op U)) :
    F.raw U (s + t) = F.raw U s + F.raw U t := by
  funext x
  change F.value (F.index x.val) _ x _ =
    F.value (F.index x.val) _ x _ + F.value (F.index x.val) _ x _
  unfold value vec
  rw [map_add, map_add]
  rfl

variable (S : HolomorphicSmoothInclusionSource (n := n) (M := M))

/-- For the given inclusion `S`, scaling a section over `U` by a holomorphic function scales its
bundle section by the corresponding smooth function. -/
lemma raw_smul (f : HolomorphicScalars (n := n) U) (s : E.val.obj (op U)) :
    F.raw U (f • s) = (S.map.hom.app (op U)) f • F.raw U s := by
  funext x
  let j := F.index x.val
  let V := U ⊓ F.domain j
  let h : V ≤ U := inf_le_left
  have e : (E.val.map (homOfLE h).op).hom (f • s) =
      restriction (Coordinates n) M h f •
        (show E.val.obj (op V) from (E.val.map (homOfLE h).op).hom s) :=
    E.val.map_smul _ _ _
  change F.value j (f • s) x _ =
    ((show SmoothScalars (n := n) U →+* (U → ℂ) from ContMDiffMap.coeFnRingHom)
      ((S.map.hom.app (op U)) f)) x • F.value j s x _
  rw [S.normalized]
  unfold value vec
  erw [e, map_smul]
  rfl

variable [SectionCalculus F.bundle 0] [SmoothSectionMultiplication F.bundle]
  [SmoothBundleSheafCondition F.bundle]

/-- Given smooth section calculus, multiplication and gluing for the bundle, send original
sections to smooth sections with scalars restricted along `S`. -/
def sectionMap : E.val ⟶ (PresheafOfModules.pushforward (scalarPresheafMap S)).obj
    (smoothBundleModule F.bundle).val where
  app U := ModuleCat.ofHom
    (Y := ((PresheafOfModules.pushforward (scalarPresheafMap S)).obj
      (smoothBundleModule F.bundle).val).obj U) {
    toFun := fun s ↦ ⟨F.raw U.unop s, F.raw_smooth U.unop s⟩
    map_add' := fun s t ↦ Subtype.ext (F.raw_add s t)
    map_smul' := fun f s ↦ Subtype.ext (F.raw_smul S f s) }
  naturality {U V} a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact Subtype.ext (F.raw_res a.unop.le s)

variable [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- The morphism from smooth scalar extension to the bundle module adjoint to the section map
for `F` and `S`, with the given smooth calculus, multiplication and gluing. -/
def forward : (smoothScalarExtension S).obj E ⟶ smoothBundleModule F.bundle :=
  (extensionEquiv S E _).symm (F.sectionMap S)

/-- The forward comparison for `F` and `S` sends the extension unit of each section on any open
to its chosen bundle section, by `extensionEquiv_apply`. -/
lemma forward_unit (U : Opens M) (s : E.val.obj (op U)) :
    ((F.forward S).val.app (op U)).hom (smoothExtensionSection S E U s) =
      (⟨F.raw U s, F.raw_smooth U s⟩ : smoothSectionModule F.bundle U) := by
  rw [← extensionEquiv_apply, forward, Equiv.apply_symm_apply]
  rfl

/-- On each subopen of frame `i`, the smooth image under the comparison for `F` and `S` of every
original section on the scalar unit has its prescribed coordinates at every point. -/
lemma coordinate_unit (a : U ≤ F.domain i) (s : E.val.obj (op U)) (x : U) :
    coordinateSection F.bundle i U
      (((F.forward S).val.app (op U)).hom (smoothExtensionSection S E U s)).val x.val =
        F.vec i a s x := by
  rw [forward_unit, coordinate_raw F i s x (a x.property)]
  have e := F.value_eq i a le_rfl s x
  have hid : (E.val.map (homOfLE (le_refl U)).op).hom s = s := by
    exact ConcreteCategory.congr_hom (E.val.presheaf.map_id (op U)) s
  rw [hid] at e
  exact e

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
