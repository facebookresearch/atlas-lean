/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import MathlibExt.AlgebraicGeometry.HiggsSmoothSectionMap

/-!
# The smooth scalar-extension isomorphism

On a frame, send a smooth section to the sum of its coordinates times the scalar-extension
units of the frame columns. These local inverses agree on overlaps and glue. It suffices to
check the composite on scalar extension on the original sections by adjunction.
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

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)} (F : Frames E r)
  {U V : Opens M} (i : Fin F.count)

variable [SectionCalculus F.bundle 0] [SmoothSectionMultiplication F.bundle]

/-- Assume section calculus for the zero matrix-valued coefficient and smooth multiplication
on the bundle associated to the rank-`r` frames `F`. On an open `U` in the domain of frame `i`,
take the `k`th coordinate of smooth sections, linearly over the smooth scalars on `U`. -/
def coeff (a : U ≤ F.domain i) (k : Fin r) :
    smoothSectionModule F.bundle U →ₗ[SmoothScalars (n := n) U] SmoothScalars (n := n) U where
  toFun s := (show C^∞⟮𝓘(ℝ, Coordinates n), U; 𝓘(ℝ, ℂ), ℂ⟯ from
    ⟨fun x ↦ coordinateSection F.bundle i U s.val x.val k, by
      have hd := contMDiffOn_pi_module_iff.mp (s.property i) k
      intro x
      apply (contMDiffAt_subtype_iff (x := x)
        (f := fun z ↦ coordinateSection F.bundle i U s.val z k)).mpr
      exact hd.contMDiffAt
        ((U.isOpen.inter (F.domain i).isOpen).mem_nhds ⟨x.property, a x.property⟩)⟩)
  map_add' s t := by
    apply ContMDiffMap.ext
    intro x
    change coordinateSection F.bundle i U (s.val + t.val) x.val k =
      coordinateSection F.bundle i U s.val x.val k + coordinateSection F.bundle i U t.val x.val k
    simp only [coordinateSection, dite_eq_left x.property, VectorBundleCore.localTriv_apply]
    exact congrFun (map_add (F.change (F.index x.val) i x.val) (s.val x) (t.val x)) k
  map_smul' f s := by
    apply ContMDiffMap.ext
    intro x
    let g : C^∞⟮𝓘(ℝ, Coordinates n), U; 𝓘(ℝ, ℂ), ℂ⟯ := f
    change coordinateSection F.bundle i U (f • s.val) x.val k =
      g x * coordinateSection F.bundle i U s.val x.val k
    simp only [coordinateSection, dite_eq_left x.property, VectorBundleCore.localTriv_apply]
    exact congrFun (map_smul (F.change (F.index x.val) i x.val) (g x) (s.val x)) k

lemma coeff_ext (a : U ≤ F.domain i) (s t : smoothSectionModule F.bundle U)
    (h : ∀ k, F.coeff i a k s = F.coeff i a k t) : s = t := by
  apply Subtype.ext
  funext x
  have he : coordinateSection F.bundle i U s.val x.val =
      coordinateSection F.bundle i U t.val x.val := by
    funext k
    exact congrArg (fun g : C^∞⟮𝓘(ℝ, Coordinates n), U; 𝓘(ℝ, ℂ), ℂ⟯ ↦ g x) (h k)
  simp only [coordinateSection, dite_eq_left x.property, VectorBundleCore.localTriv_apply] at he
  exact Matrix.mulVec_injective_of_isUnit (F.unit_matrix (F.index x.val) i x.val
    (F.mem x.val) (a x.property)) he

lemma coeff_res (a : U ≤ F.domain i) (h : V ≤ U) (s : smoothSectionModule F.bundle U)
    (k : Fin r) :
    F.coeff i (h.trans a) k
      ((smoothSectionPresheaf F.bundle).map (homOfLE h).op s) =
      (smoothStructureRing (n := n) (M := M)).obj.map (homOfLE h).op (F.coeff i a k s) := by
  apply ContMDiffMap.ext
  intro x
  change coordinateSection F.bundle i V (restrictSection F.bundle h s.val) x.val k =
    coordinateSection F.bundle i U s.val x.val k
  simp only [coordinateSection, dite_eq_left x.property, dite_eq_left (h x.property)]
  rfl

variable [SmoothBundleSheafCondition F.bundle]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (S : HolomorphicSmoothInclusionSource (n := n) (M := M))

lemma coeff_unit (a : U ≤ F.domain i) (s : E.val.obj (op U)) (k : Fin r) :
    F.coeff i a k (((F.forward S).val.app (op U)).hom (smoothExtensionSection S E U s)) =
      S.map.hom.app (op U) ((F.frame i).coordinates U a s k) := by
  apply ContMDiffMap.ext
  intro x
  exact (congrFun (F.coordinate_unit i S a s x) k).trans
    (S.normalized U ((F.frame i).coordinates U a s k) x).symm

/-- Given the inclusion `S` of holomorphic into smooth scalars and sheafification with locally
bijective units, use the smooth section calculus and multiplication to send a smooth section on
an open `U` in frame `i` to the sum of its coordinates times the images of the frame columns in
the scalar extension of `E`. -/
def rebuild (a : U ≤ F.domain i) :
    smoothSectionModule F.bundle U →ₗ[SmoothScalars (n := n) U]
      ((smoothScalarExtension S).obj E).val.obj (op U) where
  toFun t := ∑ k, F.coeff i a k t • smoothExtensionSection S E U (F.col i a k)
  map_add' s t := by simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' f t := by simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma rebuild_forward (a : U ≤ F.domain i) (s : E.val.obj (op U)) :
    F.rebuild i S a (((F.forward S).val.app (op U)).hom (smoothExtensionSection S E U s)) =
      smoothExtensionSection S E U s := by
  let u := extensionEquiv S E _ (𝟙 ((smoothScalarExtension S).obj E))
  have he := congrArg (u.app (op U)).hom (F.expansion i a s)
  rw [map_sum] at he
  simp only [rebuild, LinearMap.coe_mk, AddHom.coe_mk, coeff_unit]
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  rfl

lemma forward_rebuild (a : U ≤ F.domain i) (t : smoothSectionModule F.bundle U) :
    ((F.forward S).val.app (op U)).hom (F.rebuild i S a t) = t := by
  apply F.coeff_ext i a
  intro j
  change F.coeff i a j (((F.forward S).val.app (op U)).hom
    (∑ k, F.coeff i a k t • smoothExtensionSection S E U (F.col i a k))) = _
  rw [map_sum, map_sum, Finset.sum_eq_single j]
  · rw [map_smul, map_smul, coeff_unit, F.coords_col, Pi.single_eq_same]
    rw [map_one, smul_eq_mul, mul_one]
  · intro k _ hkj
    rw [map_smul, map_smul, coeff_unit, F.coords_col, Pi.single_eq_of_ne (Ne.symm hkj)]
    rw [map_zero, smul_zero]
  · simp

lemma rebuild_agree (j : Fin F.count) (a : U ≤ F.domain i) (b : U ≤ F.domain j)
    (t : smoothSectionModule F.bundle U) : F.rebuild i S a t = F.rebuild j S b t := by
  conv_rhs => rw [← F.forward_rebuild i S a t]
  change _ = F.rebuild j S b (((F.forward S).val.app (op U)).hom
    (∑ k, F.coeff i a k t • smoothExtensionSection S E U (F.col i a k)))
  rw [map_sum, map_sum]
  change (∑ k, F.coeff i a k t • smoothExtensionSection S E U (F.col i a k)) = _
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, map_smul, F.rebuild_forward j S b]

omit [SmoothBundleSheafCondition F.bundle] in
lemma rebuild_res (a : U ≤ F.domain i) (h : V ≤ U) (t : smoothSectionModule F.bundle U) :
    (((smoothScalarExtension S).obj E).val.map (homOfLE h).op).hom (F.rebuild i S a t) =
      F.rebuild i S (h.trans a) ((smoothSectionPresheaf F.bundle).map (homOfLE h).op t) := by
  let X := (smoothScalarExtension S).obj E
  let u := extensionEquiv S E _ (𝟙 X)
  have hu (s : E.val.obj (op U)) :
      (X.val.map (homOfLE h).op).hom (smoothExtensionSection S E U s) =
      smoothExtensionSection S E V ((E.val.map (homOfLE h).op).hom s) :=
    (PresheafOfModules.naturality_apply u (homOfLE h).op s).symm
  change (X.val.map (homOfLE h).op).hom
    (∑ k, F.coeff i a k t • smoothExtensionSection S E U (F.col i a k)) =
    ∑ k, F.coeff i (h.trans a) k ((smoothSectionPresheaf F.bundle).map (homOfLE h).op t) •
      smoothExtensionSection S E V (F.col i (h.trans a) k)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [F.coeff_res i a h, ← F.col_res i a h, ← hu]
  exact X.val.map_smul (homOfLE h).op _ _

end Frames

section

variable {X : Type} [TopologicalSpace X] {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
  (N : SheafOfModules.{0} R) {U V Y : Opens X}

/-- Restrict a section of the sheaf of modules `N` over the inclusion `V ≤ U`. -/
@[expose] public def res (h : V ≤ U) (s : N.val.obj (op U)) : N.val.obj (op V) :=
  (N.val.map (homOfLE h).op).hom s

/-- Restriction of sections along nested opens composes by `PresheafOfModules.map_comp_apply`.
-/
public theorem res_res (h : V ≤ U) (g : Y ≤ V) (s : N.val.obj (op U)) :
    res N g (res N h s) = res N (g.trans h) s :=
  (N.val.map_comp_apply (homOfLE h).op (homOfLE g).op s).symm

/-- Two sections of a sheaf of modules over `U` coincide if they agree on a subopen around each
point, by `TopCat.Sheaf.eq_of_locally_eq'`. -/
public theorem cover_ext (s t : N.val.obj (op U))
    (h : ∀ x : U, ∃ V : Opens X, ∃ a : V ≤ U, x.val ∈ V ∧ res N a s = res N a t) :
    s = t := by
  let G : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X) := ⟨N.val.presheaf, N.isSheaf⟩
  choose W a hx he using h
  have hc : U ≤ iSup W := fun x h ↦ Opens.mem_iSup.mpr ⟨⟨x, h⟩, hx _⟩
  exact G.eq_of_locally_eq' W U (fun i ↦ homOfLE (a i)) hc s t he

/-- A family of sections of a sheaf of modules on an open cover of `U` agreeing on pairwise
intersections glues to a section on `U`, by `TopCat.Sheaf.existsUnique_gluing'`. -/
public theorem glue_cover {ι : Type} (W : ι → Opens X) (a : ∀ i, W i ≤ U)
    (hc : U ≤ iSup W) (s : ∀ i, N.val.obj (op (W i)))
    (h : ∀ i j, res N (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      res N inf_le_right (s j)) :
    ∃ t : N.val.obj (op U), ∀ i, res N (a i) t = s i := by
  let G : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X) := ⟨N.val.presheaf, N.isSheaf⟩
  exact (G.existsUnique_gluing' W U (fun i ↦ homOfLE (a i)) hc
    (fun i ↦ s i) (fun i j ↦ h i j)).exists

end

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)} (F : Frames E r)
  {U V : Opens M} [SectionCalculus F.bundle 0] [SmoothSectionMultiplication F.bundle]
  [SmoothBundleSheafCondition F.bundle]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (S : HolomorphicSmoothInclusionSource (n := n) (M := M))

lemma glue_inverse (U : Opens M) (t : (smoothBundleModule F.bundle).val.obj (op U)) :
    ∃ s : ((smoothScalarExtension S).obj E).val.obj (op U),
      ∀ (i : Fin F.count) (V : Opens M) (a : V ≤ F.domain i) (h : V ≤ U),
        res ((smoothScalarExtension S).obj E) h s =
          F.rebuild i S a (res (smoothBundleModule F.bundle) h t) := by
  let W := fun i ↦ U ⊓ F.domain i
  let N := (smoothScalarExtension S).obj E
  let G := smoothBundleModule F.bundle
  let h : ∀ i, W i ≤ U := fun _ ↦ inf_le_left
  let a : ∀ i, W i ≤ F.domain i := fun _ ↦ inf_le_right
  have cover : U ≤ iSup W := fun x hx ↦ Opens.mem_iSup.mpr ⟨F.index x, hx, F.mem x⟩
  let s := fun i ↦ F.rebuild i S (a i) (res G (h i) t)
  have hs (i) (Y : Opens M) (g : Y ≤ W i) :
      res N g (s i) = F.rebuild i S (g.trans (a i)) (res G (g.trans (h i)) t) := by
    rw [← res_res G (h i) g]
    exact F.rebuild_res i S (a i) g _
  have he (i j) : res N (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      res N inf_le_right (s j) := by
    rw [hs, hs]
    exact F.rebuild_agree i S j _ _ _
  obtain ⟨z, hz⟩ := glue_cover N W h cover s he
  refine ⟨z, ?_⟩
  intro i V b c
  let g : V ≤ W i := le_inf c b
  exact (res_res N (h i) g z).symm.trans
    ((congrArg (res N g) (hz i)).trans (hs i V g))

/-- Given finite frames, smooth section calculus, multiplication and gluing, and
sheafification with locally bijective units, choose a section of the scalar extension along
`S` over `U` whose restriction to each subopen in a frame is `rebuild` of the restriction of
the smooth section `t`. -/
def inverseSection (U : Opens M) (t : (smoothBundleModule F.bundle).val.obj (op U)) :
    ((smoothScalarExtension S).obj E).val.obj (op U) :=
  (F.glue_inverse S U t).choose

lemma res_inverse (i : Fin F.count) (a : V ≤ F.domain i) (h : V ≤ U)
    (t : (smoothBundleModule F.bundle).val.obj (op U)) :
    res ((smoothScalarExtension S).obj E) h (F.inverseSection S U t) =
      F.rebuild i S a (res (smoothBundleModule F.bundle) h t) :=
  (F.glue_inverse S U t).choose_spec i V a h

omit [SectionCalculus F.bundle 0] [SmoothSectionMultiplication F.bundle]
    [SmoothBundleSheafCondition F.bundle]
    [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
    [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}] in
lemma frame_ext (N : SheafOfModules.{0} (smoothStructureRing (n := n) (M := M)))
    (s t : N.val.obj (op U)) (he : ∀ (i : Fin F.count) (V : Opens M),
      V ≤ F.domain i → ∀ h : V ≤ U, res N h s = res N h t) : s = t := by
  apply cover_ext
  intro x
  exact ⟨U ⊓ F.domain (F.index x.val), inf_le_left, ⟨x.property, F.mem x.val⟩,
    he _ _ inf_le_right inf_le_left⟩

/-- For finite frames with smooth section calculus, multiplication and gluing, and
sheafification with locally bijective units, glue the local coordinate sums to map the sheaf
of smooth bundle sections to the scalar extension of `E` along `S`. -/
def inverse : smoothBundleModule F.bundle ⟶ (smoothScalarExtension S).obj E := by
  let N := (smoothScalarExtension S).obj E
  let G := smoothBundleModule F.bundle
  refine ⟨{ app := fun U ↦ ModuleCat.ofHom (X := G.val.obj U) (Y := N.val.obj U) {
              toFun := F.inverseSection S U.unop
              map_add' := ?_
              map_smul' := ?_ }
            naturality := ?_ }⟩
  · intro s t
    apply F.frame_ext N
    intro i V a h
    rw [F.res_inverse S i a]
    have add (X : SheafOfModules.{0} (smoothStructureRing (n := n) (M := M)))
        (x y : X.val.obj U) : res X h (x + y) = res X h x + res X h y :=
      map_add (X.val.map (homOfLE h).op).hom x y
    rw [add, add, map_add, F.res_inverse S i a, F.res_inverse S i a]
  · intro f t
    apply F.frame_ext N
    intro i V a h
    have smul (X : SheafOfModules.{0} (smoothStructureRing (n := n) (M := M)))
        (x : X.val.obj U) : res X h (f • x) =
          (smoothStructureRing (n := n) (M := M)).obj.map (homOfLE h).op f • res X h x :=
      X.val.map_smul _ _ _
    change res N h (F.inverseSection S U.unop (f • t)) =
      res N h (f • F.inverseSection S U.unop t)
    rw [F.res_inverse S i a, smul, smul, map_smul, F.res_inverse S i a]
  · intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    let h := f.unop.le
    change F.inverseSection S V.unop (res G h s) = res N h (F.inverseSection S U.unop s)
    apply F.frame_ext N
    intro i Y a g
    rw [F.res_inverse S i a, res_res, res_res, F.res_inverse S i a]

/-- Given frames `F` on a holomorphic module `E` and smooth section calculus, multiplication and
gluing on the bundle, the forward map for `S` identifies the native smooth scalar extension of
`E` with the sheaf of smooth bundle sections. -/
public def comparison : (smoothScalarExtension S).obj E ≅ smoothBundleModule F.bundle where
  hom := F.forward S
  inv := F.inverse S
  hom_inv_id := by
    let N := (smoothScalarExtension S).obj E
    let G := smoothBundleModule F.bundle
    apply (extensionEquiv S E N).injective
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    let U := W.unop
    let u := extensionEquiv S E N (𝟙 N)
    change F.inverseSection S U (((F.forward S).val.app (op U)).hom
      (smoothExtensionSection S E U s)) = smoothExtensionSection S E U s
    apply F.frame_ext N
    intro i V a h
    rw [F.res_inverse S i a]
    let t := (E.val.map (homOfLE h).op).hom s
    have e : res N h (smoothExtensionSection S E U s) = smoothExtensionSection S E V t :=
      (PresheafOfModules.naturality_apply u (homOfLE h).op s).symm
    have q : res G h (((F.forward S).val.app (op U)).hom (smoothExtensionSection S E U s)) =
        ((F.forward S).val.app (op V)).hom (res N h (smoothExtensionSection S E U s)) :=
      (PresheafOfModules.naturality_apply (F.forward S).val (homOfLE h).op _).symm
    rw [q, e, F.rebuild_forward]
  inv_hom_id := by
    let N := (smoothScalarExtension S).obj E
    let G := smoothBundleModule F.bundle
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    let U := W.unop
    change ((F.forward S).val.app (op U)).hom (F.inverseSection S U t) = t
    apply F.frame_ext G
    intro i V a h
    have q : res G h (((F.forward S).val.app (op U)).hom (F.inverseSection S U t)) =
        ((F.forward S).val.app (op V)).hom (res N h (F.inverseSection S U t)) :=
      (PresheafOfModules.naturality_apply (F.forward S).val (homOfLE h).op _).symm
    rw [q, F.res_inverse S i a]
    exact F.forward_rebuild i S a _

/-- The smooth comparison for frames `F` and scalar inclusion `S` has the adjoint of the section
map as its forward morphism. -/
public theorem comparison_hom : (F.comparison S).hom = F.forward S := by
  rfl

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
