/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ComplexPointsTopology
public import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.SoftComplex
import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.AffineCharts
import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.AffineInduction

/-!
# Direct images with proper supports on complex points

Let `Γ` be a soft complex on the complex points of a separated scheme `X` locally of finite type
over `ℂ`, whose stalk cohomology vanishes in large degrees and is locally constant along the
complex points of locally closed subsets covering `X` (`StratConst`). For a quasi-compact morphism
`f : X ⟶ Y` to a separated scheme of finite type, the direct image of `Γ` with proper supports on
the complex points of `Y` has the same property (`StratConst.map`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set Filter
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.ComplexPointsTopology
open MathlibExt.AlgebraicGeometry.PerverseSheaves

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

attribute [local instance] sectionAlgebra t2Space_space

variable {k : Type} [Field k] {X Y : ComplexScheme}

/-- The complex points over a subset of a scheme. -/
@[expose] public def overPts (T : Set X.left) : Set (space X) :=
  {p : ComplexPoints X.hom | p.schemePoint ∈ T}

/-- Monotonicity of `overPts` is `Set.preimage_mono` for `ComplexPoints.schemePoint`. -/
public theorem overPts_mono {T T' : Set X.left} (h : T ⊆ T') : overPts T ⊆ overPts T' :=
  Set.preimage_mono (f := ComplexPoints.schemePoint (y := X.hom)) h

/-- The stalk cohomology of a soft complex on complex points vanishes in degrees greater than `c`
and is locally constant along the complex points of locally closed subsets covering the scheme. -/
public structure StratConst [IsSeparated X.hom] (Γ : SoftComplex k (space X)) (c : ℤ) : Prop where
  /-- The stalk cohomology vanishes in degrees greater than `c`. -/
  vanishAt : ∀ x, Γ.stalks.VanishAt c x
  /-- Every scheme point lies in a locally closed subset along which the stalk cohomology is locally
  constant. -/
  locConst : ∀ ξ : X.left, ∃ T : Set X.left, IsLocallyClosed T ∧ ξ ∈ T ∧
    ∀ x ∈ overPts T, Γ.LocConst (overPts T) x

/- In an affine chart, local constancy along locally closed subsets gives generic
constructibility. -/
private theorem StratConst.genConst [IsSeparated X.hom] {Γ : SoftComplex k (space X)} {c : ℤ}
    (h : StratConst Γ c) {U : X.left.Opens} (hU : IsAffineOpen U) :
    GenConst ((Γ.onOpen (opensPts U) (isOpen_opensPts U)).map (affineChart hU)
      (affineChart hU).continuous) c where
  vanishAt := SoftComplex.vanishAt_map _ (affineChart hU).isEmbedding fun x ↦
    Γ.vanishAt_onOpen _ x (h.vanishAt x.1)
  locConst 𝔮 h𝔮 := by
    let ξ : U := ⟨hU.fromSpec ⟨𝔮, h𝔮⟩, by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]
      exact mem_range_self _⟩
    have hξ : hU.primeIdealOf ξ = ⟨𝔮, h𝔮⟩ :=
      hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ξ)
    obtain ⟨T, hT, hξT, hl⟩ := h.locConst ξ.1
    obtain ⟨g, hg, hsub⟩ := exists_cell_subset hU ξ hT hξT
    rw [hξ] at hg hsub
    refine ⟨g, hg, fun z hz ↦ ?_⟩
    have hmem (z : ComplexPts Γ(X.left, U)) (hz : z ∈ ComplexPts.cell 𝔮 g) :
        ((affineChart hU).symm z).1 ∈ overPts T :=
      hsub _ (by rwa [Homeomorph.apply_symm_apply])
    have h1 := ((hl _ (hmem z hz)).onOpen (isOpen_opensPts U)).map (affineChart hU).isEmbedding
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1.mono fun z' hz' ↦ ⟨_, hmem z' hz', Homeomorph.apply_symm_apply _ _⟩

section Target

variable [IsSeparated X.hom] [IsSeparated Y.hom] [LocallyOfFiniteType X.hom]
  [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) {V : Y.left.Opens} (hV : IsAffineOpen V)

/- The complex points of a cell in an affine chart. -/
private def cellPts (η : V) (g : Γ(Y.left, V)) : Set (space Y) :=
  {y | ∃ hy : y ∈ opensPts V, affineChart hV ⟨y, hy⟩ ∈
    ComplexPts.cell (hV.primeIdealOf η).asIdeal g}

/- The inverse of an affine chart, as a map to all complex points. -/
private def chartInv (z : ComplexPts Γ(Y.left, V)) : space Y := ((affineChart hV).symm z).1

omit [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] in
private theorem isEmbedding_chartInv : IsEmbedding (chartInv hV) :=
  IsEmbedding.subtypeVal.comp (affineChart hV).symm.isEmbedding

omit [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] in
private theorem image_chartInv_cell (η : V) (g : Γ(Y.left, V)) :
    chartInv hV '' ComplexPts.cell (hV.primeIdealOf η).asIdeal g = cellPts hV η g := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨((affineChart hV).symm z).2, ?_⟩
    change affineChart hV ((affineChart hV).symm z) ∈ _
    rwa [Homeomorph.apply_symm_apply]
  · rintro ⟨hy, hz⟩
    refine ⟨_, hz, ?_⟩
    change ((affineChart hV).symm (affineChart hV ⟨y, hy⟩)).1 = y
    rw [Homeomorph.symm_apply_apply]

omit [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] in
private theorem cellPts_mul_subset_left (η : V) (g h : Γ(Y.left, V)) :
    cellPts hV η (g * h) ⊆ cellPts hV η g :=
  fun _ ⟨hy, hz⟩ ↦ ⟨hy, ComplexPts.cell_mul_subset_left _ g h hz⟩

omit [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] in
private theorem cellPts_mul_subset_right (η : V) (g h : Γ(Y.left, V)) :
    cellPts hV η (g * h) ⊆ cellPts hV η h :=
  fun _ ⟨hy, hz⟩ ↦ ⟨hy, ComplexPts.cell_mul_subset_right _ g h hz⟩

/- Generic constructibility over an affine open `V` of the direct image of the sections of `Γ`
supported in an open set. -/
private def GenConstOver (Γ : SoftComplex k (space X)) (O : Set (space X)) : Prop :=
  ∃ c, (∀ y ∈ opensPts V, ((Γ.restrict O).map (spaceMap f)
      (spaceMap f).hom.continuous).stalks.VanishAt c y) ∧
    ∀ η : V, ∃ g ∉ (hV.primeIdealOf η).asIdeal, ∀ y ∈ cellPts hV η g,
      ((Γ.restrict O).map (spaceMap f) (spaceMap f).hom.continuous).LocConst (cellPts hV η g) y

variable {Γ : SoftComplex k (space X)}

private theorem genConstOver_affine {c : ℤ} (h : StratConst Γ c) {U : X.left.Opens}
    (hU : IsAffineOpen U) (hUV : U ≤ f.left ⁻¹ᵁ V) : GenConstOver f hV Γ (opensPts U) := by
  have hfX := finiteType_sections X hU
  have hfY := finiteType_sections Y hV
  have : IsNoetherianRing Γ(Y.left, V) := Algebra.FiniteType.isNoetherianRing ℂ _
  obtain ⟨s, hs⟩ := hfX.out
  have hv : Algebra.adjoin ℂ (range (appLEAlgHom f V U hUV) ∪
      range fun i ↦ (s.equivFin.symm i).1) = ⊤ := by
    refine top_le_iff.mp (hs.ge.trans (Algebra.adjoin_mono fun a ha ↦ Or.inr ?_))
    exact ⟨s.equivFin ⟨a, ha⟩, congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨a, ha⟩)⟩
  have key := GenConst.map_of_generators _ (appLEAlgHom f V U hUV) _ hv (h.genConst hU)
  have hι := isEmbedding_chartInv hV
  have e : ((((Γ.onOpen (opensPts U) (isOpen_opensPts U)).map (affineChart hU)
      (affineChart hU).continuous).map (ComplexPts.comap (appLEAlgHom f V U hUV))
      (ComplexPts.continuous_comap _)).map (chartInv hV) hι.continuous) =
      (Γ.restrict (opensPts U)).map (spaceMap f) (spaceMap f).hom.continuous := by
    rw [SoftComplex.map_map, SoftComplex.map_map]
    refine Γ.map_onOpen (spaceMap f).hom.continuous (isOpen_opensPts U) _ fun p ↦ ?_
    have hp : spaceMap f p.1 ∈ opensPts V :=
      (ComplexPoints.map_mem_iff f.left f.w p.1 V).mpr (ComplexPoints.Mem.mono hUV p.2)
    change chartInv hV (ComplexPts.comap (appLEAlgHom f V U hUV) (affineChart hU p)) = _
    rw [← affineChart_map f hV hU hUV p hp]
    change ((affineChart hV).symm (affineChart hV ⟨spaceMap f p.1, hp⟩)).1 = _
    rw [Homeomorph.symm_apply_apply]
  have hchart (y : space Y) (hy : y ∈ opensPts V) :
      chartInv hV (affineChart hV ⟨y, hy⟩) = y := by
    change ((affineChart hV).symm (affineChart hV ⟨y, hy⟩)).1 = y
    rw [Homeomorph.symm_apply_apply]
  refine ⟨c + 2 * (s.card : ℕ), fun y hy ↦ ?_, fun η ↦ ?_⟩
  · have := SoftComplex.vanishAt_map_apply _ hι (key.vanishAt (affineChart hV ⟨y, hy⟩))
    rwa [e, hchart] at this
  · obtain ⟨g, hg, hl⟩ := key.locConst _ (hV.primeIdealOf η).isPrime
    refine ⟨g, hg, fun y ⟨hy, hz⟩ ↦ ?_⟩
    have := (hl _ hz).map hι
    rwa [e, hchart, image_chartInv_cell] at this

omit [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] in
private theorem genConstOver_empty : GenConstOver f hV Γ ∅ := by
  refine ⟨0, fun y _ j _ ↦ Γ.Z_le_N_map_restrict_empty _ y j, fun η ↦ ⟨1, ?_, fun y _ j ↦ ?_⟩⟩
  · exact (Ideal.ne_top_iff_one _).mp (hV.primeIdealOf η).isPrime.ne_top
  · exact StalkSystem.isLocSys_of_le (Γ.Z_le_N_map_restrict_empty _ y j)
      (Eventually.of_forall fun y ↦ Γ.Z_le_N_map_restrict_empty _ y j)

omit [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] in
private theorem genConstOver_union {O₁ O₂ : Set (space X)} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (h₁ : GenConstOver f hV Γ O₁) (h₂ : GenConstOver f hV Γ O₂)
    (h : GenConstOver f hV Γ (O₁ ∩ O₂)) : GenConstOver f hV Γ (O₁ ∪ O₂) := by
  obtain ⟨c₁, v₁, l₁⟩ := h₁
  obtain ⟨c₂, v₂, l₂⟩ := h₂
  obtain ⟨c, v, l⟩ := h
  refine ⟨max c (max c₁ c₂), fun y hy ↦ ?_, fun η ↦ ?_⟩
  · exact Γ.vanishAt_map_restrict_union _ hO₁ hO₂
      ((v₁ y hy).mono ((le_max_left _ _).trans (le_max_right _ _)))
      ((v₂ y hy).mono ((le_max_right _ _).trans (le_max_right _ _)))
      ((v y hy).mono (le_max_left _ _))
  · obtain ⟨g₁, hg₁, l₁⟩ := l₁ η
    obtain ⟨g₂, hg₂, l₂⟩ := l₂ η
    obtain ⟨g, hg, l⟩ := l η
    have hprime := (hV.primeIdealOf η).isPrime
    refine ⟨g₁ * g₂ * g, fun hm ↦ ((hprime.mem_or_mem hm).elim
      (fun hm ↦ (hprime.mem_or_mem hm).elim hg₁ hg₂) hg), fun y hy ↦ ?_⟩
    have s₁ : cellPts hV η (g₁ * g₂ * g) ⊆ cellPts hV η g₁ :=
      (cellPts_mul_subset_left hV η _ _).trans (cellPts_mul_subset_left hV η _ _)
    have s₂ : cellPts hV η (g₁ * g₂ * g) ⊆ cellPts hV η g₂ :=
      (cellPts_mul_subset_left hV η _ _).trans (cellPts_mul_subset_right hV η _ _)
    have s₃ : cellPts hV η (g₁ * g₂ * g) ⊆ cellPts hV η g := cellPts_mul_subset_right hV η _ _
    exact Γ.locConst_map_restrict_union _ hO₁ hO₂ ((l₁ y (s₁ hy)).mono s₁)
      ((l₂ y (s₂ hy)).mono s₂) ((l y (s₃ hy)).mono s₃)

omit [IsSeparated X.hom] [LocallyOfFiniteType X.hom] in
private theorem opensPts_inf (U W : X.left.Opens) : opensPts (U ⊓ W) = opensPts U ∩ opensPts W := by
  ext p
  exact ⟨fun h ↦ ⟨ComplexPoints.Mem.mono inf_le_left h, ComplexPoints.Mem.mono inf_le_right h⟩,
    fun h ↦ mem_inf h.1 h.2⟩

private theorem genConstOver_iUnion {c : ℤ} (h : StratConst Γ c) :
    ∀ (n : ℕ) (U : Fin n → X.left.Opens), (∀ i, IsAffineOpen (U i)) → (∀ i, U i ≤ f.left ⁻¹ᵁ V) →
      GenConstOver f hV Γ (⋃ i, opensPts (U i))
  | 0, U, _, _ => by
    rw [iUnion_of_empty]
    exact genConstOver_empty f hV
  | n + 1, U, hU, hUV => by
    have e : (⋃ i, opensPts (U i)) = opensPts (U 0) ∪ ⋃ i : Fin n, opensPts (U i.succ) := by
      ext p
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
    rw [e]
    refine genConstOver_union f hV (isOpen_opensPts _)
      (isOpen_iUnion fun i ↦ isOpen_opensPts _) (genConstOver_affine f hV h (hU 0) (hUV 0))
      (genConstOver_iUnion h n _ (fun i ↦ hU i.succ) fun i ↦ hUV i.succ) ?_
    rw [inter_iUnion]
    simp only [← opensPts_inf]
    exact genConstOver_iUnion h n _ (fun i ↦ isAffineOpen_inf X (hU 0) (hU i.succ))
      fun i ↦ inf_le_left.trans (hUV 0)

/- The direct image of all sections is generically constructible over an affine open. -/
private theorem exists_locConst_over_affine [QuasiCompact f.left] {c : ℤ} (h : StratConst Γ c) :
    ∃ c, (∀ y ∈ opensPts V, (Γ.map (spaceMap f) (spaceMap f).hom.continuous).stalks.VanishAt c y) ∧
      ∀ η : V, ∃ g ∉ (hV.primeIdealOf η).asIdeal, ∀ y ∈ cellPts hV η g,
        (Γ.map (spaceMap f) (spaceMap f).hom.continuous).LocConst (cellPts hV η g) y := by
  obtain ⟨s, hs, hcov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (f.left.isCompact_preimage hV.isCompact)
  have := hs.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  have hle (i : Fin n) : (e.symm i).1.1 ≤ f.left ⁻¹ᵁ V := by
    rw [hcov]
    exact le_iSup₂ (f := fun (U : X.left.affineOpens) (_ : U ∈ s) ↦ U.1) (e.symm i).1 (e.symm i).2
  have hU : (⋃ i, opensPts (e.symm i).1.1) = spaceMap f ⁻¹' opensPts V := by
    ext p
    have h1 : p ∈ spaceMap f ⁻¹' opensPts V ↔
        ComplexPoints.schemePoint (y := X.hom) p ∈ f.left ⁻¹ᵁ V :=
      ((ComplexPoints.map_mem_iff f.left f.w p V).trans
        (ComplexPoints.schemePoint_mem_iff (y := X.hom) p _).symm)
    rw [h1]
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact hle i (mem_opensPts.mp hi)
    · intro hp
      rw [hcov, TopologicalSpace.Opens.mem_iSup] at hp
      obtain ⟨U, hp⟩ := hp
      obtain ⟨hU, hp⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
      refine mem_iUnion.mpr ⟨e ⟨U, hU⟩, mem_opensPts.mpr ?_⟩
      rwa [Equiv.symm_apply_apply]
  obtain ⟨c', hv, hl⟩ := genConstOver_iUnion f hV h n (fun i ↦ (e.symm i).1.1)
    (fun i ↦ (e.symm i).1.2) hle
  rw [hU] at hv hl
  refine ⟨c', fun y hy ↦ Γ.vanishAt_map_of_restrict _ (isOpen_opensPts V) hy (hv y hy),
    fun η ↦ ?_⟩
  obtain ⟨g, hg, hl⟩ := hl η
  exact ⟨g, hg, fun y hy ↦ Γ.locConst_map_of_restrict _ (isOpen_opensPts V) hy.1 (hl y hy)⟩

/-- Let `f : X ⟶ Y` be a quasi-compact morphism of separated schemes locally of finite type over
`ℂ`, with `Y` quasi-compact. If `Γ` satisfies `StratConst`, then so does its direct image with
proper supports, for some bound on the degrees. -/
public theorem StratConst.map [QuasiCompact Y.hom] [QuasiCompact f.left] {c : ℤ}
    (h : StratConst Γ c) :
    ∃ c, StratConst (Γ.map (spaceMap f) (spaceMap f).hom.continuous) c := by
  have hY : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  obtain ⟨s, hs, hcov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : Y.left.Opens) : Set Y.left) from isCompact_univ)
  have key (V : Y.left.affineOpens) := exists_locConst_over_affine f V.2 h
  choose cV hv hl using key
  obtain ⟨c', hc'⟩ := (hs.image cV).bddAbove
  have hmem (η : Y.left) : ∃ V ∈ s, η ∈ V.1 := by
    have hη : η ∈ (⊤ : Y.left.Opens) := trivial
    rw [hcov, TopologicalSpace.Opens.mem_iSup] at hη
    obtain ⟨V, hη⟩ := hη
    obtain ⟨hV, hη⟩ := TopologicalSpace.Opens.mem_iSup.mp hη
    exact ⟨V, hV, hη⟩
  refine ⟨c', fun y ↦ ?_, fun η ↦ ?_⟩
  · obtain ⟨V, hV, hyV⟩ := hmem (ComplexPoints.schemePoint (y := Y.hom) y)
    exact (hv V y (mem_opensPts.mpr hyV)).mono (hc' (mem_image_of_mem _ hV))
  · obtain ⟨V, -, hηV⟩ := hmem η
    obtain ⟨g, hg, hl⟩ := hl V ⟨η, hηV⟩
    have hsub : overPts (closure {η} ∩ (Y.left.basicOpen g : Set Y.left)) ⊆
        cellPts V.2 ⟨η, hηV⟩ g := by
      rintro y ⟨hy, hyg⟩
      have hyV : y ∈ opensPts V.1 := mem_opensPts.mpr (Y.left.basicOpen_le g hyg)
      exact ⟨hyV, affineChart_mem_cell V.2 ⟨η, hηV⟩ g ⟨y, hyV⟩
        (specializes_iff_mem_closure.mpr hy) hyg⟩
    refine ⟨_, isClosed_closure.isLocallyClosed.inter (Y.left.basicOpen g).isOpen.isLocallyClosed,
      ⟨subset_closure rfl, (V.2.mem_basicOpen_iff_notMem_primeIdealOf ⟨η, hηV⟩ g).mpr hg⟩,
      fun y hy ↦ (hl y (hsub hy)).mono hsub⟩

end Target

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal
