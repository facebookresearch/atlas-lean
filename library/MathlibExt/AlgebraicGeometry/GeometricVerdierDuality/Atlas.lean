/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.Gluing
public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.Orientation
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The dualizing complex of an oriented topological manifold

## Main results

* `dualizing_iso_of_atlas`: if a Hausdorff space has charts to `ℝ^N` around all its points whose
  transition maps coincide, near every point, with homeomorphisms of `ℝ^N` of degree one, then
  every dualizing complex on it is isomorphic to `ℚ[N]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.BettiRealization
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.Topology.Sheaves

variable {Z : TopCat.{0}} {N : ℕ}

private theorem exists_box_subset {y : Fin N → ℝ} {T : Set (Fin N → ℝ)} (hT : T ∈ 𝓝 y) :
    ∃ a b : Fin N → ℝ, (∀ i, a i < y i ∧ y i < b i) ∧ Icc a b ⊆ T := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hT
  refine ⟨fun i => y i - δ, fun i => y i + δ, fun i => ⟨by linarith, by linarith⟩, fun x hx => h ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hδ.le]
  intro i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1 i, hx.2 i]

/-- A closed box with nonempty interior contained in the target of a chart from the set `A`. -/
structure ChartBox (A : Set (OpenPartialHomeomorph Z (Fin N → ℝ))) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph Z (Fin N → ℝ)
  /-- It belongs to the atlas. -/
  mem : chart ∈ A
  /-- The lower corner of the box. -/
  a : Fin N → ℝ
  /-- The upper corner of the box. -/
  b : Fin N → ℝ
  /-- The box has nonempty interior. -/
  lt : ∀ i, a i < b i
  /-- The box lies in the target of the chart. -/
  subset : Icc a b ⊆ chart.target

namespace ChartBox

variable {A : Set (OpenPartialHomeomorph Z (Fin N → ℝ))} (β : ChartBox A)

/-- The closed box, as an object of the category of topological spaces. -/
abbrev space : TopCat.{0} := TopCat.of (Icc β.a β.b)

/-- The inclusion of the closed box in `ℝ^N`. -/
def incl : β.space ⟶ Coord N := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- For a chart box, the inclusion of its closed box in `ℝ^N` is a closed embedding. -/
theorem incl_isClosedEmbedding : IsClosedEmbedding β.incl :=
  (isClosed_Icc (α := Fin N → ℝ)).isClosedEmbedding_subtypeVal

/-- The restriction of the inverse of the chart to the closed box. -/
def param : β.space ⟶ Z := TopCat.ofHom ⟨fun y => β.chart.symm y.1,
  β.chart.continuousOn_symm.comp_continuous continuous_subtype_val fun y => β.subset y.2⟩

/-- For a chart box in a Hausdorff space `Z`, the restriction of the inverse of its chart to its
closed box is a closed embedding in `Z`. -/
theorem param_isClosedEmbedding [T2Space Z] : IsClosedEmbedding β.param := by
  have : CompactSpace β.space := isCompact_iff_compactSpace.1 (isCompact_Icc (α := Fin N → ℝ))
  refine Continuous.isClosedEmbedding β.param.hom.continuous fun x y h => Subtype.ext ?_
  exact β.chart.symm.injOn (β.subset x.2) (β.subset y.2) h

/-- The open box, as a subset of the closed box. -/
def inner : Set β.space := {y | y.1 ∈ openBox β.a β.b}

private theorem incl_image_inner : β.incl '' β.inner = openBox β.a β.b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun hx => ⟨⟨x, openBox_subset_Icc _ _ hx⟩, hx, rfl⟩

private theorem param_image_inner : β.param '' β.inner = β.chart.symm '' openBox β.a β.b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, openBox_subset_Icc _ _ hy⟩, hy, rfl⟩

/-- The open subset of `Z` corresponding to the open box under the chart. -/
def opens : Opens Z := ⟨β.param '' β.inner, by
  rw [β.param_image_inner]
  exact β.chart.symm.isOpen_image_of_subset_source (isOpen_openBox _ _)
    ((openBox_subset_Icc _ _).trans β.subset)⟩

private theorem mem_opens {x : Z} :
    x ∈ β.opens ↔ x ∈ β.chart.source ∧ β.chart x ∈ openBox β.a β.b := by
  change x ∈ β.param '' β.inner ↔ _
  rw [β.param_image_inner]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' := β.subset (openBox_subset_Icc _ _ hy)
    refine ⟨β.chart.map_target hy', ?_⟩
    rw [β.chart.right_inv hy']
    exact hy
  · rintro ⟨hx, hx'⟩
    exact ⟨_, hx', β.chart.left_inv hx⟩

/-- The open box of a chart box, as a subset of `ℝ^N`, and the whole space `ℝ^N` satisfy `Compat`:
their intersection is open in `ℝ^N` and closed in the open box. -/
theorem compat_incl : Compat (β.incl '' β.inner) univ :=
  Compat.of_subset_isOpen (by rw [incl_image_inner]; exact isOpen_openBox _ _) (subset_univ _)

/-- For a chart box `β`, the image of its open box under the inverse of its chart and the open
subset `β.opens` of `Z` satisfy `Compat`: their intersection is open in `β.opens` and closed in the
image. -/
theorem compat_param : Compat (β.param '' β.inner) (β.opens : Set Z) :=
  Compat.of_subset_isOpen β.opens.isOpen Subset.rfl

/-- For a chart box and every degree `m`, the pushforward along the inclusion of the closed box in
`ℝ^N` is a bijection from the cohomology with compact supports of the constant sheaf `ℚ` on the open
box, extended by zero to the closed box, to the cohomology with compact supports of the constant
sheaf `ℚ` on `ℝ^N`. -/
theorem push_incl_bijective (m : ℕ) :
    Function.Bijective (hcPush m β.incl_isClosedEmbedding β.compat_incl) := by
  have c₁ : Compat (β.incl '' β.inner) (β.incl '' β.inner) :=
    Compat.of_subset_isOpen (by rw [incl_image_inner]; exact isOpen_openBox _ _) Subset.rfl
  have h : ⇑(hcPush m β.incl_isClosedEmbedding β.compat_incl) =
      hcOnMap m β.compat_incl ∘ hcPush m β.incl_isClosedEmbedding c₁ :=
    funext fun α => (hcOnMap_hcPush m β.incl_isClosedEmbedding c₁ β.compat_incl β.compat_incl
      inter_subset_left α).symm
  rw [h]
  refine Function.Bijective.comp ?_ (hcPush_bijective m β.incl_isClosedEmbedding c₁)
  have key : ∀ C : Set (Coord N), C = openBox β.a β.b → ∀ h : Compat C univ,
      Function.Bijective (hcOnMap m h) := by
    rintro C rfl h
    exact bijective_openBox_univ m β.lt h
  exact key _ β.incl_image_inner _

variable [T2Space Z]

/-- For a chart box `β` in a Hausdorff space `Z` and every degree `m`, the pushforward along the
restriction of the inverse of the chart to the closed box is a bijection from the cohomology with
compact supports of the constant sheaf `ℚ` on the open box, extended by zero to the closed box, to
that of the constant sheaf `ℚ` on the open set `β.opens`, extended by zero to `Z`. -/
theorem push_param_bijective (m : ℕ) :
    Function.Bijective (hcPush m β.param_isClosedEmbedding β.compat_param) :=
  hcPush_bijective m β.param_isClosedEmbedding β.compat_param

private theorem hcOn_opens_subsingleton {m : ℕ} (hm : m ≠ N) :
    Subsingleton (HcOn m (β.opens : Set Z)) := by
  have h₁ : Subsingleton (HcOn (Y := Coord N) m univ) := by
    have h₂ : Compat (openBox β.a β.b) univ :=
      Compat.of_subset_isOpen (isOpen_openBox _ _) (subset_univ _)
    have := hcOn_openBox_subsingleton β.lt hm
    exact (bijective_openBox_univ m β.lt h₂).2.subsingleton
  have h₂ : Subsingleton (HcOn m β.inner) := (β.push_incl_bijective m).1.subsingleton
  exact (β.push_param_bijective m).2.subsingleton

/-- The isomorphism `H_c^N(ℚ_U) ≅ ℚ` for the constant sheaf on `U` extended by zero, where `U` is
the open set corresponding to the open box, given by the chart, extension by zero from the open box
to `ℝ^N` and `coordTrace N`. -/
def trace : HcOn N (β.opens : Set Z) ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.ofBijective _ (β.push_param_bijective N)).symm.trans
    ((LinearEquiv.ofBijective _ (β.push_incl_bijective N)).trans (coordTrace N))

private theorem trace_push (α : HcOn N β.inner) :
    β.trace (hcPush N β.param_isClosedEmbedding β.compat_param α) =
      coordTrace N (hcPush N β.incl_isClosedEmbedding β.compat_incl α) := by
  change coordTrace N (hcPush N β.incl_isClosedEmbedding β.compat_incl
    ((LinearEquiv.ofBijective _ (β.push_param_bijective N)).symm
      (LinearEquiv.ofBijective _ (β.push_param_bijective N) α))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Let `β` and `γ` be chart boxes such that the open set of `γ` is contained in that of `β`, and
let `G` be a homeomorphism of `ℝ^N` of degree one which maps the closed box of `γ` into that of `β`
and is compatible with the inverses of the two charts. Then the trace of `β` restricts to that of
`γ`. -/
theorem trace_restrict (γ : ChartBox A) (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) (hG : degree G = 1)
    (h : γ.opens ≤ β.opens)
    (hmem : ∀ y ∈ Icc γ.a γ.b, G y ∈ Icc β.a β.b)
    (heq : ∀ y ∈ Icc γ.a γ.b, β.chart.symm (G y) = γ.chart.symm y)
    (α : HcOn N (γ.opens : Set Z)) :
    β.trace (hcOnMap N (Compat.of_subset_isOpen γ.opens.isOpen h) α) = γ.trace α := by
  let j : γ.space ⟶ β.space := TopCat.ofHom ⟨fun y => ⟨G y.1, hmem y.1 y.2⟩,
    (G.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hγ : CompactSpace γ.space := isCompact_iff_compactSpace.1 (isCompact_Icc (α := Fin N → ℝ))
  have hj : IsClosedEmbedding j := Continuous.isClosedEmbedding j.hom.continuous fun x y hxy =>
    Subtype.ext (G.injective (congrArg Subtype.val hxy))
  have hinner : j '' γ.inner ⊆ β.inner := by
    rintro _ ⟨y, hy, rfl⟩
    have h₁ : γ.chart.symm y.1 ∈ β.opens := h ⟨y, hy, rfl⟩
    have h₂ := (β.mem_opens.1 h₁).2
    rw [← heq y.1 y.2, β.chart.right_inv (β.subset (hmem y.1 y.2))] at h₂
    exact h₂
  have hopen : IsOpen (j '' γ.inner) := by
    have e : j '' γ.inner = {z : β.space | z.1 ∈ G '' openBox γ.a γ.b} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.1, hy, rfl⟩
      · rintro ⟨y, hy, hyz⟩
        exact ⟨⟨y, openBox_subset_Icc _ _ hy⟩, hy, Subtype.ext hyz⟩
    rw [e]
    exact (G.isOpenMap _ (isOpen_openBox _ _)).preimage continuous_subtype_val
  have cj : Compat (j '' γ.inner) β.inner := Compat.of_subset_isOpen hopen hinner
  have e₁ : γ.param = j ≫ β.param := by
    apply TopCat.ext
    intro y
    exact (heq y.1 y.2).symm
  have e₂ : j ≫ β.incl = γ.incl ≫ homeoHom G := rfl
  obtain ⟨α₀, rfl⟩ := (γ.push_param_bijective N).2 α
  have c₁ : Compat (γ.param '' γ.inner) (β.opens : Set Z) :=
    Compat.of_subset_isOpen γ.opens.isOpen h
  rw [hcOnMap_hcPush N γ.param_isClosedEmbedding γ.compat_param _ c₁ inter_subset_left, trace_push]
  have hjp : IsClosedEmbedding (j ≫ β.param) := e₁ ▸ γ.param_isClosedEmbedding
  have c₂ : Compat ((j ≫ β.param) '' γ.inner) (β.opens : Set Z) := e₁ ▸ c₁
  rw [hcPush_congr N e₁ γ.param_isClosedEmbedding hjp c₁ c₂,
    ← hcPush_comp N hj β.param_isClosedEmbedding hjp cj β.compat_param c₂ inter_subset_right,
    trace_push]
  have hji : IsClosedEmbedding (j ≫ β.incl) := β.incl_isClosedEmbedding.comp hj
  have hsub : (j ≫ β.incl) '' γ.inner ⊆ β.incl '' β.inner := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨j y, hinner ⟨y, hy, rfl⟩, rfl⟩
  have c₃ : Compat ((j ≫ β.incl) '' γ.inner) (univ : Set (Coord N)) := by
    refine Compat.of_subset_isOpen ?_ (subset_univ _)
    have e : (j ≫ β.incl) '' γ.inner = G '' openBox γ.a γ.b := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.1, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, openBox_subset_Icc _ _ hy⟩, hy, rfl⟩
    rw [e]
    exact G.isOpenMap _ (isOpen_openBox _ _)
  rw [hcPush_comp N hj β.incl_isClosedEmbedding hji cj β.compat_incl c₃
    (inter_subset_left.trans hsub)]
  have h₄ : hcPush N hji c₃ α₀ =
      homeoPush G (hcPush N γ.incl_isClosedEmbedding γ.compat_incl α₀) :=
    (hcPush_comp N γ.incl_isClosedEmbedding (homeoHom_isClosedEmbedding G) hji γ.compat_incl _ c₃
      (by
        rintro _ ⟨⟨y, _, rfl⟩, _⟩
        exact ⟨γ.incl y, trivial, rfl⟩) α₀).symm
  rw [h₄, coordTrace_homeoPush, hG, one_mul]

end ChartBox

/-- **The dualizing complex of an oriented manifold.** Let `Z` be a Hausdorff space and `A` a set of
charts of `Z` with values in `ℝ^N` whose sources cover `Z`, such that the transition map between two
charts of `A` coincides, near the image of every common point, with a homeomorphism of `ℝ^N` of
degree one. Then every dualizing complex on `Z` is isomorphic to `ℚ[N]`. -/
theorem dualizing_iso_of_atlas [T2Space Z] (D : DualizingComplex Z)
    (A : Set (OpenPartialHomeomorph Z (Fin N → ℝ))) (hA : ∀ x : Z, ∃ e ∈ A, x ∈ e.source)
    (hG : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source, x ∈ e'.source →
      ∃ G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ), degree G = 1 ∧ ∀ᶠ y in 𝓝 (e x), e' (e.symm y) = G y) :
    Nonempty (D.obj ≅ (rationalUnit Z)⟦(N : ℤ)⟧) := by
  refine dualizing_iso_of_traces D N (fun β : ChartBox A => β.opens) ?_
    (fun β m hm => β.hcOn_opens_subsingleton hm) (fun β => β.trace.toLinearMap)
    (fun β => β.trace.bijective) ?_
  · refine Opens.isBasis_iff_nbhd.2 fun {V x} hx => ?_
    obtain ⟨e, he, hxe⟩ := hA x
    have hT : e.target ∩ e.symm ⁻¹' (V : Set Z) ∈ 𝓝 (e x) :=
      Filter.inter_mem (e.open_target.mem_nhds (e.map_source hxe))
        ((e.symm.continuousAt (e.map_source hxe)).preimage_mem_nhds
          (V.isOpen.mem_nhds (by rw [e.left_inv hxe]; exact hx)))
    obtain ⟨a, b, hab, hsub⟩ := exists_box_subset hT
    let β : ChartBox A := ⟨e, he, a, b, fun i => (hab i).1.trans (hab i).2,
      hsub.trans inter_subset_left⟩
    refine ⟨β.opens, ⟨β, rfl⟩, β.mem_opens.2 ⟨hxe, fun i => hab i⟩, fun z hz => ?_⟩
    obtain ⟨hz₁, hz₂⟩ := β.mem_opens.1 hz
    have h₁ := (hsub (openBox_subset_Icc _ _ hz₂)).2
    have h₂ : e.symm (e z) ∈ V := h₁
    rwa [e.left_inv hz₁] at h₂
  · intro β β' x hx hx'
    obtain ⟨hxs, hxb⟩ := β.mem_opens.1 hx
    obtain ⟨G, hG₁, hG₂⟩ := hG β.chart β.mem β'.chart β'.mem x hxs (β'.mem_opens.1 hx').1
    have hT : openBox β.a β.b ∩ β.chart.symm ⁻¹' (β'.opens : Set Z) ∩
        {y | β'.chart (β.chart.symm y) = G y} ∈ 𝓝 (β.chart x) :=
      Filter.inter_mem (Filter.inter_mem ((isOpen_openBox _ _).mem_nhds hxb)
        ((β.chart.symm.continuousAt (β.chart.map_source hxs)).preimage_mem_nhds
          (β'.opens.isOpen.mem_nhds (by rw [β.chart.left_inv hxs]; exact hx')))) hG₂
    obtain ⟨a, b, hab, hsub⟩ := exists_box_subset hT
    let γ : ChartBox A := ⟨β.chart, β.mem, a, b, fun i => (hab i).1.trans (hab i).2,
      fun y hy => β.subset (openBox_subset_Icc _ _ (hsub hy).1.1)⟩
    have h₁ : γ.opens ≤ β.opens := fun z hz => by
      obtain ⟨hz₁, hz₂⟩ := γ.mem_opens.1 hz
      exact β.mem_opens.2 ⟨hz₁, (hsub (openBox_subset_Icc _ _ hz₂)).1.1⟩
    have h₂ : γ.opens ≤ β'.opens := fun z hz => by
      obtain ⟨hz₁, hz₂⟩ := γ.mem_opens.1 hz
      have h₃ : β.chart.symm (β.chart z) ∈ β'.opens := (hsub (openBox_subset_Icc _ _ hz₂)).1.2
      rwa [β.chart.left_inv hz₁] at h₃
    refine ⟨γ, γ.mem_opens.2 ⟨hxs, fun i => hab i⟩, h₁, h₂, fun α => ?_⟩
    refine (β.trace_restrict γ 1 (map_one _) h₁
      (fun y hy => openBox_subset_Icc _ _ (hsub hy).1.1) (fun y _ => rfl) α).trans
        (β'.trace_restrict γ G hG₁ h₂ (fun y hy => ?_) (fun y hy => ?_) α).symm
    · have h₃ := (β'.mem_opens.1 (hsub hy).1.2).2
      have h₄ : β'.chart (β.chart.symm y) = G y := (hsub hy).2
      rw [h₄] at h₃
      exact openBox_subset_Icc _ _ h₃
    · have h₃ := (β'.mem_opens.1 (hsub hy).1.2).1
      have h₄ : β'.chart (β.chart.symm y) = G y := (hsub hy).2
      rw [← h₄]
      exact β'.chart.left_inv h₃

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
