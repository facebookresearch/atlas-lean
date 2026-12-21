/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import MathlibExt.Geometry.Euclidean.DiscreteIsometryGroups.NormalAbelian

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Crystallographic groups and their translation lattices

Let `E` be a finite-dimensional real inner product space. A group `Γ` of affine isometries of `E`
is crystallographic if it is discrete and its orbit space is compact
(`AffineIsometryEquiv.IsCrystallographic`,
`AffineIsometryEquiv.isCrystallographic_iff_compactSpace`).
This file proves that the translations of a crystallographic group form a lattice of full rank and
a subgroup of finite index, so that its point group is finite, and conversely.

* `AffineIsometryEquiv.translationSubgroup Γ`: the elements of `Γ` with trivial linear part;
  `AffineIsometryEquiv.translationLattice Γ`: the vectors `v` such that the translation by `v`
  lies in `Γ`, a `ℤ`-submodule of `E`; `AffineIsometryEquiv.pointGroup Γ`: the group of linear
  parts of the elements of `Γ`.
* `AffineIsometryEquiv.IsCrystallographic.le_translationSubgroup`: an abelian subgroup of finite
  index of a crystallographic group consists of translations: its elements commute with a group
  whose orbits meet a compact set, so they move points by a bounded amount.
* `AffineIsometryEquiv.IsCrystallographic.finiteIndex_translationSubgroup`: hence, by the
  bounded-index theorem (`AffineIsometryEquiv.exists_abelian_normal_finiteIndex`), the translations
  of a crystallographic group form a subgroup of finite index.
* `AffineIsometryEquiv.IsCrystallographic.isZLattice`: the translation lattice is discrete and
  spans `E`, so it is a full-rank lattice (`AffineIsometryEquiv.IsCrystallographic.finrank_eq`).
* `AffineIsometryEquiv.IsCrystallographic.finite_pointGroup`: the point group is finite.
* `AffineIsometryEquiv.isCrystallographic_iff`: a group of affine isometries is crystallographic if
  and only if it is discrete and its translation lattice spans `E`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  3rd ed., Springer, 2019, Chapter 7, §7.5 (crystallographic groups).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Filter Topology Metric

open scoped RealInnerProductSpace

noncomputable section

namespace AffineIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Definitions -/

/-- A group `Γ` of affine isometries of `E` is crystallographic if it is discrete and some compact
set meets every orbit. Equivalently, when `E` is proper (for example finite-dimensional), it is
discrete and its orbit space is compact
(`AffineIsometryEquiv.isCrystallographic_iff_compactSpace`). -/
structure IsCrystallographic (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : Prop where
  discreteTopology : DiscreteTopology Γ
  exists_isCompact : ∃ K : Set E, IsCompact K ∧ ∀ x, ∃ g ∈ Γ, g x ∈ K

/-- The translations of a group `Γ` of affine isometries: its elements with trivial linear part. -/
def translationSubgroup (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : Subgroup (E ≃ᵃⁱ[ℝ] E) :=
  Γ ⊓ (linearIsometryEquivHom E).ker

theorem mem_translationSubgroup {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {f : E ≃ᵃⁱ[ℝ] E} :
    f ∈ translationSubgroup Γ ↔ f ∈ Γ ∧ f.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E :=
  Iff.rfl

theorem translationSubgroup_le (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : translationSubgroup Γ ≤ Γ :=
  inf_le_left

/-- The translation lattice of a group `Γ` of affine isometries: the vectors `v` such that the
translation by `v` lies in `Γ`, as a `ℤ`-submodule of `E`. -/
def translationLattice (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : Submodule ℤ E :=
  AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup' (Γ.comap (constVAddHom E)))

@[simp]
theorem mem_translationLattice {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {v : E} :
    v ∈ translationLattice Γ ↔ constVAdd ℝ E v ∈ Γ :=
  Iff.rfl

/-- The point group of a group `Γ` of affine isometries: the group of linear parts of its
elements. -/
def pointGroup (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : Subgroup (E ≃ₗᵢ[ℝ] E) :=
  Γ.map (linearIsometryEquivHom E)

theorem mem_pointGroup {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {A : E ≃ₗᵢ[ℝ] E} :
    A ∈ pointGroup Γ ↔ ∃ f ∈ Γ, f.linearIsometryEquiv = A :=
  Iff.rfl

/-- An element of `Γ` lies in the translation subgroup exactly when it is the translation by a
vector of the translation lattice. -/
theorem mem_translationSubgroup_iff {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {f : E ≃ᵃⁱ[ℝ] E} :
    f ∈ translationSubgroup Γ ↔ ∃ v ∈ translationLattice Γ, f = constVAdd ℝ E v := by
  rw [mem_translationSubgroup]
  constructor
  · rintro ⟨hf, hlin⟩
    have h := (linearIsometryEquiv_eq_refl_iff f).1 hlin
    exact ⟨f 0, by rw [mem_translationLattice, ← h]; exact hf, h⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, linearIsometryEquiv_constVAdd v⟩

/-! ### Compact sets meeting every orbit -/

/-- If some compact set meets every orbit of `Γ`, the same holds for a subgroup of finite index
of `Γ`. -/
theorem exists_isCompact_of_finiteIndex {Γ H : Subgroup (E ≃ᵃⁱ[ℝ] E)}
    [(H.subgroupOf Γ).FiniteIndex] {K : Set E} (hK : IsCompact K)
    (hΓK : ∀ x, ∃ g ∈ Γ, g x ∈ K) :
    ∃ K' : Set E, IsCompact K' ∧ ∀ x, ∃ h ∈ H, h x ∈ K' := by
  classical
  have : Finite (Γ ⧸ H.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (Γ ⧸ H.subgroupOf Γ)
  refine ⟨⋃ q : Γ ⧸ H.subgroupOf Γ, ⇑((q.out : E ≃ᵃⁱ[ℝ] E)⁻¹) '' K,
    isCompact_iUnion fun q ↦ hK.image ((q.out : E ≃ᵃⁱ[ℝ] E)⁻¹).continuous, fun x ↦ ?_⟩
  obtain ⟨g, hg, hgK⟩ := hΓK x
  set q : Γ ⧸ H.subgroupOf Γ := QuotientGroup.mk ⟨g, hg⟩
  have hmem : (q.out : E ≃ᵃⁱ[ℝ] E)⁻¹ * g ∈ H := by
    have h := QuotientGroup.leftRel_apply.1 (Quotient.exact (q.out_eq.trans rfl))
    exact (Subgroup.mem_subgroupOf).1 h
  refine ⟨(q.out : E ≃ᵃⁱ[ℝ] E)⁻¹ * g, hmem, mem_iUnion.2 ⟨q, g x, hgK, ?_⟩⟩
  rfl

/-- An affine isometry that moves every point by at most a fixed distance is a translation. -/
theorem linearIsometryEquiv_eq_refl_of_dist_le (f : E ≃ᵃⁱ[ℝ] E) {R : ℝ}
    (hR : ∀ x, dist (f x) x ≤ R) : f.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E := by
  ext v
  change f.linearIsometryEquiv v = v
  by_contra hne
  set d := f.linearIsometryEquiv v - v
  have hd : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set t := (|R| + ‖f 0‖ + 1) / ‖d‖
  have ht : 0 < t := by positivity
  have htd : ‖t • d‖ = |R| + ‖f 0‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact div_mul_cancel₀ _ hd.ne'
  have hdisp : f (t • v) - t • v = t • d + f 0 := by
    rw [apply_eq_add f, map_smul]
    simp only [d, smul_sub]
    abel
  have h1 := hR (t • v)
  rw [dist_eq_norm, hdisp] at h1
  have h2 : ‖t • d‖ ≤ ‖t • d + f 0‖ + ‖f 0‖ := by
    have := norm_sub_le (t • d + f 0) (f 0)
    rwa [add_sub_cancel_right] at this
  linarith [le_abs_self R]

/-- An affine isometry commuting with every element of a set `S` of affine isometries is a
translation, provided some compact set meets every orbit of `S`. -/
theorem linearIsometryEquiv_eq_refl_of_commute (f : E ≃ᵃⁱ[ℝ] E) {S : Set (E ≃ᵃⁱ[ℝ] E)}
    {K : Set E} (hK : IsCompact K) (hSK : ∀ x, ∃ g ∈ S, g x ∈ K) (hf : ∀ g ∈ S, Commute f g) :
    f.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E := by
  obtain ⟨R, hR⟩ := (hK.image (f.continuous.dist continuous_id)).isBounded.exists_norm_le
  refine f.linearIsometryEquiv_eq_refl_of_dist_le (R := R) fun x ↦ ?_
  obtain ⟨g, hg, hgK⟩ := hSK x
  have hcomm : f (g x) = g (f x) := congrArg (fun h : E ≃ᵃⁱ[ℝ] E ↦ h x) (hf g hg).eq
  have h := hR _ (mem_image_of_mem _ hgK)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h
  calc dist (f x) x = dist (g (f x)) (g x) := (g.dist_map _ _).symm
    _ = dist (f (g x)) (g x) := by rw [hcomm]
    _ ≤ R := h

/-! ### Bieberbach's first theorem -/

variable [FiniteDimensional ℝ E] {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)}

omit [FiniteDimensional ℝ E] in
/-- Two affine isometries with trivial linear parts commute. -/
theorem commute_of_linearIsometryEquiv_eq_refl {f g : E ≃ᵃⁱ[ℝ] E}
    (hf : f.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E)
    (hg : g.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E) : Commute f g := by
  rw [(linearIsometryEquiv_eq_refl_iff f).1 hf, (linearIsometryEquiv_eq_refl_iff g).1 hg]
  ext x
  simp only [coe_mul, Function.comp_apply, coe_constVAdd, vadd_eq_add]
  abel

omit [FiniteDimensional ℝ E] in
/-- An abelian subgroup of finite index of a crystallographic group consists of translations. -/
theorem IsCrystallographic.le_translationSubgroup (hΓ : IsCrystallographic Γ)
    {H : Subgroup (E ≃ᵃⁱ[ℝ] E)} (hHΓ : H ≤ Γ) [(H.subgroupOf Γ).FiniteIndex]
    (hH : ∀ x ∈ H, ∀ y ∈ H, Commute x y) : H ≤ translationSubgroup Γ := by
  obtain ⟨K, hK, hΓK⟩ := hΓ.exists_isCompact
  obtain ⟨K', hK', hHK'⟩ := exists_isCompact_of_finiteIndex (H := H) hK hΓK
  intro x hx
  exact ⟨hHΓ hx, x.linearIsometryEquiv_eq_refl_of_commute hK' hHK' fun y hy ↦ hH x hx y hy⟩

/-- The translations of a crystallographic group form a subgroup of finite index. -/
theorem IsCrystallographic.finiteIndex_translationSubgroup (hΓ : IsCrystallographic Γ) :
    ((translationSubgroup Γ).subgroupOf Γ).FiniteIndex := by
  have := hΓ.discreteTopology
  obtain ⟨_, hNorm⟩ := exists_abelian_normal_finiteIndex (E := E)
  obtain ⟨N, hNΓ, -, hcomm, -, hfin, -⟩ := hNorm Γ
  have hle := hΓ.le_translationSubgroup hNΓ hcomm
  exact Subgroup.finiteIndex_of_le fun n hn ↦ (Subgroup.mem_subgroupOf).2
    (hle ((Subgroup.mem_subgroupOf).1 hn))

omit [FiniteDimensional ℝ E] in
/-- The translation lattice of a discrete group of affine isometries is discrete. -/
instance discreteTopology_translationLattice [DiscreteTopology Γ] :
    DiscreteTopology (translationLattice Γ) := by
  let φ : translationLattice Γ → Γ := fun v ↦ ⟨constVAdd ℝ E v, v.2⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    refine isInducing_coeFn.continuous_iff.2 (continuous_pi fun x ↦ ?_)
    exact continuous_subtype_val.add continuous_const
  refine DiscreteTopology.of_continuous_injective hφ fun v w h ↦ ?_
  exact Subtype.ext (constVAddHom_injective (congrArg Subtype.val h))

/-- The translation lattice of a crystallographic group spans `E`. -/
theorem IsCrystallographic.span_translationLattice (hΓ : IsCrystallographic Γ) :
    Submodule.span ℝ (translationLattice Γ : Set E) = ⊤ := by
  have := hΓ.finiteIndex_translationSubgroup
  obtain ⟨K, hK, hΓK⟩ := hΓ.exists_isCompact
  obtain ⟨K', hK', hTK'⟩ :=
    exists_isCompact_of_finiteIndex (H := translationSubgroup Γ) hK hΓK
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  set W := Submodule.span ℝ (translationLattice Γ : Set E)
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro w hw
  by_contra hw0
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  -- Write `t • w = v + k` with `v` in the lattice and `k ∈ K'`, and pair with `w`.
  set t := (|R| + 1) / ‖w‖
  have ht : 0 < t := by positivity
  obtain ⟨h, hh, hhK⟩ := hTK' (t • w)
  obtain ⟨v, hv, rfl⟩ := mem_translationSubgroup_iff.1 hh
  have hvw : ⟪w, v⟫ = 0 := by
    exact (Submodule.mem_orthogonal' W w).1 hw v (Submodule.subset_span hv)
  have hk := hR _ hhK
  change ‖v + t • w‖ ≤ R at hk
  have hinner : ⟪w, v + t • w⟫ = t * ‖w‖ ^ 2 := by
    rw [inner_add_right, hvw, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hle : t * ‖w‖ ^ 2 ≤ ‖w‖ * R := by
    rw [← hinner]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg w))
  have htw : t * ‖w‖ = |R| + 1 := div_mul_cancel₀ _ hwpos.ne'
  have : t * ‖w‖ ^ 2 = (|R| + 1) * ‖w‖ := by rw [sq, ← mul_assoc, htw]
  rw [this] at hle
  nlinarith [le_abs_self R]

/-- The translation lattice of a crystallographic group is a full-rank lattice. -/
theorem IsCrystallographic.isZLattice [DiscreteTopology Γ] (hΓ : IsCrystallographic Γ) :
    IsZLattice ℝ (translationLattice Γ) :=
  ⟨hΓ.span_translationLattice⟩

/-- The translation lattice of a crystallographic group has rank `dim E`. -/
theorem IsCrystallographic.finrank_eq (hΓ : IsCrystallographic Γ) :
    Module.finrank ℤ (translationLattice Γ) = Module.finrank ℝ E := by
  have := hΓ.discreteTopology
  have := hΓ.isZLattice
  exact ZLattice.rank ℝ (translationLattice Γ)

/-- The point group of a crystallographic group is finite. -/
theorem IsCrystallographic.finite_pointGroup (hΓ : IsCrystallographic Γ) :
    Finite (pointGroup Γ) := by
  have := hΓ.finiteIndex_translationSubgroup
  have : Finite (Γ ⧸ (translationSubgroup Γ).subgroupOf Γ) :=
    Subgroup.finite_quotient_of_finiteIndex
  -- The linear part of an element only depends on its coset modulo the translations.
  let f : Γ ⧸ (translationSubgroup Γ).subgroupOf Γ → E ≃ₗᵢ[ℝ] E :=
    Quotient.lift (fun g : Γ ↦ (g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv) fun g g' hgg' ↦ by
      have h := (Subgroup.mem_subgroupOf).1 (QuotientGroup.leftRel_apply.1 hgg')
      have hlin := (mem_translationSubgroup.1 h).2
      change linearIsometryEquivHom E ((g : E ≃ᵃⁱ[ℝ] E)⁻¹ * g') = 1 at hlin
      rw [map_mul, map_inv, inv_mul_eq_one] at hlin
      exact hlin
  have hsub : (pointGroup Γ : Set (E ≃ₗᵢ[ℝ] E)) ⊆ range f := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨QuotientGroup.mk ⟨g, hg⟩, rfl⟩
  exact ((finite_range f).subset hsub).to_subtype

/-- A discrete group of affine isometries whose translation lattice spans `E` is
crystallographic. -/
theorem isCrystallographic_of_span_eq_top [DiscreteTopology Γ]
    (hspan : Submodule.span ℝ (translationLattice Γ : Set E) = ⊤) : IsCrystallographic Γ := by
  classical
  obtain ⟨s, hsL, hss, hli⟩ := exists_linearIndependent ℝ (translationLattice Γ : Set E)
  have : Finite s := hli.finite
  have := Fintype.ofFinite s
  let b : Module.Basis s ℝ E := Module.Basis.mk hli (by rw [Subtype.range_coe, hss, hspan])
  have hb (i : s) : b i ∈ translationLattice Γ := by
    rw [Module.Basis.mk_apply]
    exact hsL i.2
  have hspanZ : Submodule.span ℤ (range b) ≤ translationLattice Γ :=
    Submodule.span_le.2 (range_subset_iff.2 hb)
  refine ⟨inferInstance, closure (ZSpan.fundamentalDomain b),
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun x ↦ ?_⟩
  have hfl : (ZSpan.floor b x : E) ∈ translationLattice Γ := hspanZ (ZSpan.floor b x).2
  refine ⟨constVAdd ℝ E (-(ZSpan.floor b x : E)), ?_, subset_closure ?_⟩
  · rw [← mem_translationLattice]
    exact neg_mem hfl
  · have := ZSpan.fract_mem_fundamentalDomain b x
    rw [ZSpan.fract_apply] at this
    simpa [neg_add_eq_sub] using this

/-- A group of affine isometries is crystallographic if and only if it is discrete and its
translation lattice spans `E`. -/
theorem isCrystallographic_iff :
    IsCrystallographic Γ ↔
      DiscreteTopology Γ ∧ Submodule.span ℝ (translationLattice Γ : Set E) = ⊤ :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.span_translationLattice⟩, fun ⟨_, h⟩ ↦
    isCrystallographic_of_span_eq_top h⟩

/-! ### Compact orbit spaces -/

omit [FiniteDimensional ℝ E] in
/-- A group of affine isometries is crystallographic if and only if it is discrete and its orbit
space is compact. -/
theorem isCrystallographic_iff_compactSpace [ProperSpace E] :
    IsCrystallographic Γ ↔
      DiscreteTopology Γ ∧ CompactSpace (MulAction.orbitRel.Quotient Γ E) := by
  constructor
  · rintro ⟨hd, K, hK, hΓK⟩
    refine ⟨hd, ⟨?_⟩⟩
    have : (univ : Set (MulAction.orbitRel.Quotient Γ E)) =
        (Quotient.mk (MulAction.orbitRel Γ E)) '' K := by
      refine (eq_univ_of_forall fun q ↦ ?_).symm
      induction q using Quotient.inductionOn with
      | h x =>
        obtain ⟨g, hg, hgK⟩ := hΓK x
        refine ⟨g x, hgK, Quotient.sound ?_⟩
        change (MulAction.orbitRel Γ E) (g x) x
        rw [MulAction.orbitRel_apply]
        exact ⟨⟨g, hg⟩, rfl⟩
    rw [this]
    exact hK.image continuous_quotient_mk'
  · rintro ⟨hd, hc⟩
    refine ⟨hd, ?_⟩
    have hopen (x : E) : IsOpen ((Quotient.mk (MulAction.orbitRel Γ E)) '' ball x 1) :=
      isOpenMap_quotient_mk'_mul _ isOpen_ball
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : E ↦ (Quotient.mk (MulAction.orbitRel Γ E)) '' ball x 1) hopen
      fun q _ ↦ by
        induction q using Quotient.inductionOn with
        | h x => exact mem_iUnion.2 ⟨x, x, mem_ball_self one_pos, rfl⟩
    refine ⟨⋃ x ∈ t, closedBall x 1, t.finite_toSet.isCompact_biUnion fun x _ ↦
      isCompact_closedBall x 1, fun x ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ (Quotient.mk _ x)))
    obtain ⟨z, hz, hzx⟩ := hyx
    have hrel : (MulAction.orbitRel Γ E) z x := Quotient.exact hzx
    rw [MulAction.orbitRel_apply] at hrel
    obtain ⟨g, hg⟩ := hrel
    refine ⟨g, g.2, mem_iUnion₂.2 ⟨y, hy, ?_⟩⟩
    change g • x ∈ closedBall y 1
    rw [show g • x = z from hg]
    exact ball_subset_closedBall hz

end AffineIsometryEquiv
