/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Smooth quotients by free, properly discontinuous actions

Let a group `G` act on a Hausdorff, locally compact `C^n` manifold `M` by `C^n` maps, freely and
properly discontinuously. Mathlib equips the orbit space `MulAction.orbitRel.Quotient G M` with a
charted space structure whose charts are local inverses of the quotient map followed by charts of
`M`. This file proves that this charted space is a `C^n` manifold and that the quotient map is a
`C^n` local diffeomorphism.

The argument is general: if `f : M → N` is a local homeomorphism with a right inverse, and the
fibres of `f` are related by local `C^n` maps commuting with `f` (local deck transformations),
then the charted space on `N` pushed forward along `f` is a `C^n` manifold and `f` is a `C^n`
local diffeomorphism. This hypothesis is necessary for `f` to be a `C^n` local diffeomorphism
(`IsLocalDiffeomorph.exists_deck`). For a group action, the translations by group elements
provide the deck transformations.

## Main results

* `IsLocalHomeomorph.isManifold_chartedSpaceOfRightInverse` and
  `IsLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse`: the general statements
  for the charted space pushed forward along a local homeomorphism with a right inverse.
* `IsLocalHomeomorph.isManifold_chartedSpace` and
  `IsLocalHomeomorph.isLocalDiffeomorph_chartedSpace`: the same for a surjective local
  homeomorphism.
* `IsLocalDiffeomorph.exists_deck`: conversely, any two points with the same image under a `C^n`
  local diffeomorphism are related by a local `C^n` deck transformation.
* `IsQuotientCoveringMap.isManifold_chartedSpace` and
  `IsQuotientCoveringMap.isLocalDiffeomorph`: the same for a quotient covering map by a group
  acting by `C^n` maps.
* `MulAction.isManifold_quotient` and `MulAction.isLocalDiffeomorph_quotientMk`: the orbit space
  of a free, properly discontinuous action by `C^n` maps is a `C^n` manifold, and the quotient map
  is a `C^n` local diffeomorphism.
* `Subgroup.isManifold_quotientGroup` and `Subgroup.isLocalDiffeomorph_quotientGroupMk`: the
  quotient `G ⧸ Γ` of a topological group with `C^n` multiplication by a discrete subgroup, with
  the charted space pushed forward along the quotient covering map `Subgroup.isQuotientCoveringMap`.
* `Subgroup.isManifold_quotient_op` and `Subgroup.isLocalDiffeomorph_quotientMk_op`: the same
  quotient presented as the orbit space of the subgroup acting by right multiplication, with
  Mathlib's charted space on orbit spaces.

Additive versions are generated with `to_additive`. Along the way we record that a group acts
freely on itself by right multiplication (`MulOpposite.instIsCancelSMulSelf`) and that a discrete
subgroup of a `T₁` topological group acts properly discontinuously by right multiplication
(`Subgroup.properlyDiscontinuousSMul_opposite_of_discreteTopology`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 21.13, existence part: a
  smooth structure on the quotient for which the quotient map is a smooth covering map (the
  topological-manifold and uniqueness parts are not included).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped Manifold Topology ContDiff
open Set Filter

namespace IsLocalHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] {f : M → N}

/-- A local inverse of `f`, composed with `f`, is `C^n` at every point where the composition is
defined, provided the fibres of `f` are related by local `C^n` deck transformations. -/
private theorem contMDiffAt_localInverseAt_comp (hf : IsLocalHomeomorph f)
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f)
    {x y : M} (hx : f x ∈ (hf.localInverseAt y).source) :
    ContMDiffAt I I n (hf.localInverseAt y ∘ f) x := by
  set e := hf.localInverseAt y with he
  obtain ⟨φ, hφ, hφx, hφf⟩ :=
    hdeck x (e (f x)) (hf.apply_localInverseAt_of_mem hx).symm
  refine hφ.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ w in 𝓝 x, φ w ∈ e.target :=
    hφ.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hφx ▸ e.map_source hx))
  filter_upwards [h1, hφf] with w hw1 hw2
  have hsymm : e.symm (φ w) = f w := by
    rw [he, hf.localInverseAt_symm]
    exact hw2
  simp only [Function.comp_apply]
  rw [← hsymm, e.right_inv hw1]

/-- Let `f : M → N` be a local homeomorphism with a right inverse `g`, and let `M` be a `C^n`
manifold. Suppose that any two points `x, y` of `M` with `f x = f y` are related by a local deck
transformation: a map `φ : M → M` that is `C^n` at `x`, sends `x` to `y` and satisfies
`f ∘ φ = f` near `x`. Then `N`, with the charted space pushed forward from `M` along `f` (charts
are local inverses of `f` followed by charts of `M`), is a `C^n` manifold. -/
theorem isManifold_chartedSpaceOfRightInverse [IsManifold I n M] (hf : IsLocalHomeomorph f)
    {g : N → M} (hg : Function.RightInverse g f)
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    IsManifold I n N := by
  let _ := hf.chartedSpaceOfRightInverse (H := H) hg
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩ w hw
  set e := hf.localInverseAt (g q)
  set e' := hf.localInverseAt (g q')
  have hT : (I ∘ ((e.trans (chartAt H (g q))).symm.trans (e'.trans (chartAt H (g q')))) ∘
      I.symm : E → E) =
      extChartAt I (g q') ∘ (e' ∘ f) ∘ (extChartAt I (g q)).symm := by
    funext v
    simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, extChartAt_coe, extChartAt_coe_symm,
      e, hf.localInverseAt_symm]
  rw [hT]
  obtain ⟨hwT, hwr⟩ := hw
  simp only [mem_preimage, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.trans_apply, mem_inter_iff] at hwT
  obtain ⟨⟨hw1, hw2⟩, hw3, hw4⟩ := hwT
  have hfe : ⇑e.symm = f := hf.localInverseAt_symm (g q)
  rw [hfe] at hw3 hw4
  have hwt : w ∈ (extChartAt I (g q)).target := by
    rw [extChartAt_target]
    exact ⟨hw1, hwr⟩
  have hS := contMDiffAt_localInverseAt_comp (n := n) hf hdeck hw3
  have hext : ContMDiffAt I 𝓘(𝕜, E) n (extChartAt I (g q'))
      ((e' ∘ f) ((chartAt H (g q)).symm (I.symm w))) :=
    contMDiffAt_extChartAt' hw4
  have hcomp := (hext.comp _ hS).comp_contMDiffWithinAt w
    (contMDiffWithinAt_extChartAt_symm_range (n := n) (g q) hwt)
  exact (contMDiffWithinAt_iff_contDiffWithinAt.mp hcomp).mono inter_subset_right

/-- Under the hypotheses of `isManifold_chartedSpaceOfRightInverse`, `f` is `C^n` for the
pushed-forward charted space on `N`. -/
private theorem contMDiff_of_chartedSpaceOfRightInverse (hf : IsLocalHomeomorph f)
    {g : N → M} (hg : Function.RightInverse g f) [IsManifold I n M]
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    ContMDiff I I n f := by
  let _ := hf.chartedSpaceOfRightInverse (H := H) hg
  intro z
  rw [contMDiffAt_iff_target]
  refine ⟨hf.continuous.continuousAt, ?_⟩
  set x := g (f z)
  have hx : f x = f z := hg (f z)
  have hsrc : f z ∈ (hf.localInverseAt x).source := by
    rw [← hx]
    exact hf.apply_self_mem_localInverseAt_source
  have hval : hf.localInverseAt x (f z) = x := by
    rw [← hx]
    exact hf.localInverseAt_apply_self
  have hS := contMDiffAt_localInverseAt_comp (n := n) hf hdeck hsrc
  have hext : ContMDiffAt I 𝓘(𝕜, E) n (extChartAt I x) ((hf.localInverseAt x ∘ f) z) :=
    contMDiffAt_extChartAt' (by simp only [Function.comp_apply, hval]; exact mem_chart_source H x)
  exact hext.comp z hS

/-- Let `f : M → N` be a local homeomorphism with a right inverse `g`, and let `M` be a `C^n`
manifold. Suppose that any two points `x, y` of `M` with `f x = f y` are related by a local deck
transformation: a map `φ : M → M` that is `C^n` at `x`, sends `x` to `y` and satisfies
`f ∘ φ = f` near `x`. Then, for the charted space on `N` pushed forward from `M` along `f`, the
map `f` is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_chartedSpaceOfRightInverse [IsManifold I n M]
    (hf : IsLocalHomeomorph f) {g : N → M} (hg : Function.RightInverse g f)
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    IsLocalDiffeomorph I I n f := by
  let _ := hf.chartedSpaceOfRightInverse (H := H) hg
  have : IsManifold I n N := hf.isManifold_chartedSpaceOfRightInverse hg hdeck
  have hfs : ContMDiff I I n f := hf.contMDiff_of_chartedSpaceOfRightInverse hg hdeck
  intro x
  set e := hf.localInverseAt x with he
  have hfe : ⇑e.symm = f := hf.localInverseAt_symm x
  have hinv : ContMDiffOn I I n e e.source := by
    intro q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff_source_of_mem_source (mem_chart_source H q)]
    set y := g q
    have hy : f y = q := hg q
    have hchart : (extChartAt I q).symm = f ∘ (extChartAt I y).symm := by
      funext v
      simp only [extChartAt_coe_symm, Function.comp_apply, y]
      change (hf.localInverseAt (g q)).symm _ = _
      rw [hf.localInverseAt_symm]
      rfl
    have hpt : extChartAt I q q = extChartAt I y y := by
      change I (chartAt H y (hf.localInverseAt y q)) = I (chartAt H y y)
      rw [← hy, hf.localInverseAt_apply_self]
    rw [hchart, hpt, ← Function.comp_assoc]
    have hS := contMDiffAt_localInverseAt_comp (n := n) (x := y) hf hdeck
      (by rw [hy]; exact hq)
    refine ContMDiffAt.comp_contMDiffWithinAt _ ?_
      (contMDiffWithinAt_extChartAt_symm_range (n := n) y (mem_extChartAt_target y))
    rw [extChartAt_to_inv]
    exact hS
  have htoFun : ContMDiffOn I I n e.symm e.target := by
    rw [hfe]
    exact hfs.contMDiffOn
  let Φ : PartialDiffeomorph I I M N n :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := htoFun
      contMDiffOn_invFun := hinv }
  have hΦ : (Φ : M → N) = f := hfe
  have h := PartialDiffeomorph.isLocalDiffeomorphAt (I := I) (J := I) (M := M) (N := N) (n := n)
    Φ (x := x) hf.self_mem_localInverseAt_target
  rwa [hΦ] at h

/-- Let `f : M → N` be a surjective local homeomorphism from a `C^n` manifold `M`. Suppose that
any two points `x, y` of `M` with `f x = f y` are related by a local deck transformation: a map
`φ : M → M` that is `C^n` at `x`, sends `x` to `y` and satisfies `f ∘ φ = f` near `x`. Then `N`,
with the charted space pushed forward from `M` along `f`, is a `C^n` manifold. -/
theorem isManifold_chartedSpace [IsManifold I n M] (hf : IsLocalHomeomorph f)
    (hf' : Function.Surjective f)
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f) :
    letI := hf.chartedSpace (H := H) hf'
    IsManifold I n N :=
  hf.isManifold_chartedSpaceOfRightInverse _ hdeck

/-- Let `f : M → N` be a surjective local homeomorphism from a `C^n` manifold `M`. Suppose that
any two points `x, y` of `M` with `f x = f y` are related by a local deck transformation: a map
`φ : M → M` that is `C^n` at `x`, sends `x` to `y` and satisfies `f ∘ φ = f` near `x`. Then, for
the charted space on `N` pushed forward from `M` along `f`, the map `f` is a `C^n` local
diffeomorphism. -/
theorem isLocalDiffeomorph_chartedSpace [IsManifold I n M] (hf : IsLocalHomeomorph f)
    (hf' : Function.Surjective f)
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f) :
    letI := hf.chartedSpace (H := H) hf'
    IsLocalDiffeomorph I I n f :=
  hf.isLocalDiffeomorph_chartedSpaceOfRightInverse _ hdeck

end IsLocalHomeomorph

/-- Let `f : M → N` be a `C^n` local diffeomorphism between `C^n` manifolds (for any manifold
structure on `N`). Then any two points `x, y` of `M` with `f x = f y` are related by a local deck
transformation: a map `φ : M → M` that is `C^n` at `x`, sends `x` to `y` and satisfies
`f ∘ φ = f` near `x`. Hence the hypothesis of
`IsLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse` is necessary for its
conclusion. -/
theorem IsLocalDiffeomorph.exists_deck {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} (hf : IsLocalDiffeomorph I J n f) {x y : M} (hxy : f x = f y) :
    ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f := by
  set hy := hf y
  have hsrc : f x ∈ hy.localInverse.source := hxy ▸ hy.localInverse_mem_source
  have hψ : ContMDiffAt J I n hy.localInverse (f x) := hxy ▸ hy.contMDiffAt_localInverse
  refine ⟨hy.localInverse ∘ f, hψ.comp x (hf x).contMDiffAt, ?_, ?_⟩
  · simp only [Function.comp_apply, hxy]
    exact hy.localInverse_left_inv hy.localInverse_mem_target
  · filter_upwards [(hf x).contMDiffAt.continuousAt.preimage_mem_nhds
      (hy.localInverse.open_source.mem_nhds hsrc)] with w hw
    exact hy.localInverse_right_inv hw

namespace IsQuotientCoveringMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : Type*} [TopologicalSpace X] {f : M → X} {G : Type*} [Group G] [MulAction G M]

/-- If `f : M → X` is a quotient covering map for an action of a group `G` on a `C^n` manifold
`M`, then two points with the same image under `f` are related by a translation, and this
translation is a deck transformation. -/
@[to_additive /-- If `f : M → X` is a quotient covering map for an additive action of a group `G`
on a `C^n` manifold `M`, then two points with the same image under `f` are related by a
translation, and this translation is a deck transformation. -/]
private theorem exists_deck (hf : IsQuotientCoveringMap f G)
    (hG : ∀ g : G, ContMDiff I I n (g • · : M → M)) (x y : M) (hxy : f x = f y) :
    ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp hxy.symm
  refine ⟨(g • · : M → M), (hG g).contMDiffAt, hg, Eventually.of_forall fun w => ?_⟩
  exact hf.map_smul g

/-- Let a group `G` act on a `C^n` manifold `M` so that every translation `x ↦ g • x` is `C^n`,
and let `f : M → X` be a quotient covering map for this action in the sense of
`IsQuotientCoveringMap`: a quotient map whose fibres are the orbits of the action, the
translations being continuous and every point having a neighbourhood that meets none of its
translates by non-identity elements. Then `X`, with the charted space pushed forward from `M` along
`f`, is a `C^n` manifold. -/
@[to_additive /-- Let an additive group `G` act on a `C^n` manifold `M` so that every translation
`x ↦ g +ᵥ x` is `C^n`, and let `f : M → X` be a quotient covering map for this action in the sense
of `IsAddQuotientCoveringMap`: a quotient map whose fibres are the orbits of the action, the
translations being continuous and every point having a neighbourhood that meets none of its
translates by non-zero elements. Then `X`, with the charted space pushed forward from `M` along
`f`, is a `C^n` manifold. -/]
theorem isManifold_chartedSpace [IsManifold I n M] (hf : IsQuotientCoveringMap f G)
    (hG : ∀ g : G, ContMDiff I I n (g • · : M → M)) :
    letI := hf.isLocalHomeomorph.chartedSpace (H := H) hf.surjective
    IsManifold I n X :=
  hf.isLocalHomeomorph.isManifold_chartedSpace hf.surjective (hf.exists_deck hG)

/-- Let a group `G` act on a `C^n` manifold `M` so that every translation `x ↦ g • x` is `C^n`,
and let `f : M → X` be a quotient covering map for this action in the sense of
`IsQuotientCoveringMap`: a quotient map whose fibres are the orbits of the action, the
translations being continuous and every point having a neighbourhood that meets none of its
translates by non-identity elements. Then, for the charted space on `X` pushed forward from `M`
along `f`, the map `f` is a `C^n` local diffeomorphism. -/
@[to_additive /-- Let an additive group `G` act on a `C^n` manifold `M` so that every translation
`x ↦ g +ᵥ x` is `C^n`, and let `f : M → X` be a quotient covering map for this action in the sense
of `IsAddQuotientCoveringMap`: a quotient map whose fibres are the orbits of the action, the
translations being continuous and every point having a neighbourhood that meets none of its
translates by non-zero elements. Then, for the charted space on `X` pushed forward from `M` along
`f`, the map `f` is a `C^n` local diffeomorphism. -/]
theorem isLocalDiffeomorph [IsManifold I n M] (hf : IsQuotientCoveringMap f G)
    (hG : ∀ g : G, ContMDiff I I n (g • · : M → M)) :
    letI := hf.isLocalHomeomorph.chartedSpace (H := H) hf.surjective
    IsLocalDiffeomorph I I n f :=
  hf.isLocalHomeomorph.isLocalDiffeomorph_chartedSpace hf.surjective (hf.exists_deck hG)

end IsQuotientCoveringMap

namespace MulAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] [ProperlyDiscontinuousSMul G M]
  [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M] [LocallyCompactSpace M]

/-- Let a group `G` act freely and properly discontinuously on a Hausdorff, locally compact `C^n`
manifold `M` by continuous maps, with every translation `x ↦ g • x` of class `C^n`. Then the
orbit space `M / G`, with Mathlib's charted space structure (`MulAction.instChartedSpaceQuotient`),
is a `C^n` manifold. -/
@[to_additive /-- Let an additive group `G` act freely and properly discontinuously on a
Hausdorff, locally compact `C^n` manifold `M` by continuous maps, with every translation
`x ↦ g +ᵥ x` of class `C^n`. Then the orbit space `M / G`, with Mathlib's charted space structure
(`AddAction.instChartedSpaceAddQuotient`), is a `C^n` manifold. -/]
theorem isManifold_quotient [IsManifold I n M] (hG : ∀ g : G, ContMDiff I I n (g • · : M → M)) :
    IsManifold I n (orbitRel.Quotient G M) :=
  let hf : IsQuotientCoveringMap (Quotient.mk (orbitRel G M)) G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  hf.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
    (g := Quotient.out) Quotient.out_eq (hf.exists_deck hG)

/-- Let a group `G` act freely and properly discontinuously on a Hausdorff, locally compact `C^n`
manifold `M` by continuous maps, with every translation `x ↦ g • x` of class `C^n`. Then the
quotient map from `M` to the orbit space `M / G`, with Mathlib's charted space structure, is a
`C^n` local diffeomorphism. -/
@[to_additive /-- Let an additive group `G` act freely and properly discontinuously on a
Hausdorff, locally compact `C^n` manifold `M` by continuous maps, with every translation
`x ↦ g +ᵥ x` of class `C^n`. Then the quotient map from `M` to the orbit space `M / G`, with
Mathlib's charted space structure, is a `C^n` local diffeomorphism. -/]
theorem isLocalDiffeomorph_quotientMk [IsManifold I n M]
    (hG : ∀ g : G, ContMDiff I I n (g • · : M → M)) :
    IsLocalDiffeomorph I I n (Quotient.mk (orbitRel G M)) :=
  let hf : IsQuotientCoveringMap (Quotient.mk (orbitRel G M)) G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  hf.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse
    (g := Quotient.out) Quotient.out_eq (hf.exists_deck hG)

end MulAction

/-- A cancellative monoid acts freely on itself by right multiplication: `x * a = y * a` implies
`x = y`, and `x * a = x * b` implies `a = b`. -/
@[to_additive /-- An additive cancellative monoid acts freely on itself by right addition. -/]
instance MulOpposite.instIsCancelSMulSelf {G : Type*} [CancelMonoid G] : IsCancelSMul Gᵐᵒᵖ G where
  left_cancel' a x y h := by
    simp only [MulOpposite.smul_eq_mul_unop] at h
    exact mul_right_cancel h
  right_cancel' a b x h := by
    simp only [MulOpposite.smul_eq_mul_unop] at h
    exact MulOpposite.unop_injective (mul_left_cancel h)

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A subgroup `Γ` of a `T₁` topological group `G` that is discrete in the subspace topology acts
properly discontinuously on `G` by right multiplication. -/
@[to_additive /-- An additive subgroup `Γ` of a `T₁` additive topological group `G` that is
discrete in the subspace topology acts properly discontinuously on `G` by right addition. -/]
instance properlyDiscontinuousSMul_opposite_of_discreteTopology [IsTopologicalGroup G] [T1Space G]
    (Γ : Subgroup G) [DiscreteTopology Γ] : ProperlyDiscontinuousSMul Γ.op G :=
  have hΓ : IsDiscrete (Γ : Set G) := isDiscrete_iff_discreteTopology.mpr ‹_›
  Γ.properlyDiscontinuousSMul_opposite_of_tendsto_cofinite <|
    (Γ.isClosed_of_isDiscrete hΓ).tendsto_coe_cofinite_of_isDiscrete hΓ

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} [ChartedSpace H G] [ContMDiffMul I n G]

/-- Right multiplication by an element of a subgroup is `C^n` on a group with `C^n`
multiplication. -/
@[to_additive /-- Right addition of an element of an additive subgroup is `C^n` on an additive
group with `C^n` addition. -/]
private theorem contMDiff_smul_op (Γ : Subgroup G) (γ : Γ.op) :
    ContMDiff I I n (γ • · : G → G) := by
  have h : (γ • · : G → G) = fun x => x * MulOpposite.unop (γ : Gᵐᵒᵖ) := by
    funext x
    rw [Subgroup.smul_def, MulOpposite.smul_eq_mul_unop]
  rw [h]
  exact contMDiff_mul_right

variable [IsTopologicalGroup G]

/-- Let `G` be a topological group whose charted space structure makes it a `C^n` manifold with
`C^n` multiplication (for example a Lie group), and let `Γ` be a discrete subgroup. Then the
quotient `G ⧸ Γ` of left cosets, with the charted space pushed forward from `G` along the
projection (a quotient covering map by `Subgroup.isQuotientCoveringMap`), is a `C^n` manifold.
When `G` is Hausdorff and locally compact, this charted space is definitionally Mathlib's charted
space on the orbit space of `Γ` acting by right multiplication. -/
@[to_additive /-- Let `G` be an additive topological group whose charted space structure makes it
a `C^n` manifold with `C^n` addition, and let `Γ` be a discrete additive subgroup. Then the
quotient `G ⧸ Γ`, with the charted space pushed forward from `G` along the projection (a quotient
covering map by `AddSubgroup.isAddQuotientCoveringMap`), is a `C^n` manifold. -/]
theorem isManifold_quotientGroup (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G)) :
    letI := (Γ.isQuotientCoveringMap hΓ).isLocalHomeomorph.chartedSpaceOfRightInverse
      (H := H) (g := Quotient.out) Quotient.out_eq
    IsManifold I n (G ⧸ Γ) :=
  let hf := Γ.isQuotientCoveringMap hΓ
  hf.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
    (g := Quotient.out) Quotient.out_eq (hf.exists_deck (contMDiff_smul_op Γ))

/-- Let `G` be a topological group whose charted space structure makes it a `C^n` manifold with
`C^n` multiplication (for example a Lie group), and let `Γ` be a discrete subgroup. Then, for the
charted space on `G ⧸ Γ` pushed forward from `G` along the projection (a quotient covering map by
`Subgroup.isQuotientCoveringMap`), the projection `G → G ⧸ Γ` is a `C^n` local
diffeomorphism. When `G` is Hausdorff and locally compact, this charted space is definitionally
Mathlib's charted space on the orbit space of `Γ` acting by right multiplication. -/
@[to_additive /-- Let `G` be an additive topological group whose charted space structure makes it
a `C^n` manifold with `C^n` addition, and let `Γ` be a discrete additive subgroup. Then, for the
charted space on `G ⧸ Γ` pushed forward from `G` along the projection (a quotient covering map by
`AddSubgroup.isAddQuotientCoveringMap`), the projection `G → G ⧸ Γ` is a `C^n` local
diffeomorphism. -/]
theorem isLocalDiffeomorph_quotientGroupMk (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G)) :
    letI := (Γ.isQuotientCoveringMap hΓ).isLocalHomeomorph.chartedSpaceOfRightInverse
      (H := H) (g := Quotient.out) Quotient.out_eq
    IsLocalDiffeomorph I I n (QuotientGroup.mk : G → G ⧸ Γ) :=
  let hf := Γ.isQuotientCoveringMap hΓ
  hf.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse
    (g := Quotient.out) Quotient.out_eq (hf.exists_deck (contMDiff_smul_op Γ))

variable [T2Space G] [LocallyCompactSpace G]

/-- Let `G` be a Hausdorff, locally compact topological group whose charted space structure makes
it a `C^n` manifold with `C^n` multiplication (for example a Lie group), and let `Γ` be a
subgroup that is discrete in the subspace topology. Then the space of orbits of `Γ` acting on `G`
by right multiplication (the left cosets `x Γ`), with Mathlib's charted space structure, is a
`C^n` manifold. -/
@[to_additive /-- Let `G` be a Hausdorff, locally compact additive topological group whose charted
space structure makes it a `C^n` manifold with `C^n` addition, and let `Γ` be an additive subgroup
that is discrete in the subspace topology. Then the space of orbits of `Γ` acting on `G` by right
addition, with Mathlib's charted space structure, is a `C^n` manifold. -/]
theorem isManifold_quotient_op (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsManifold I n (MulAction.orbitRel.Quotient Γ.op G) :=
  MulAction.isManifold_quotient (contMDiff_smul_op Γ)

/-- Let `G` be a Hausdorff, locally compact topological group whose charted space structure makes
it a `C^n` manifold with `C^n` multiplication (for example a Lie group), and let `Γ` be a
subgroup that is discrete in the subspace topology. Then the projection from `G` to the space of
orbits of `Γ` acting by right multiplication, with Mathlib's charted space structure, is a `C^n`
local diffeomorphism. -/
@[to_additive /-- Let `G` be a Hausdorff, locally compact additive topological group whose charted
space structure makes it a `C^n` manifold with `C^n` addition, and let `Γ` be an additive subgroup
that is discrete in the subspace topology. Then the projection from `G` to the space of orbits of
`Γ` acting by right addition, with Mathlib's charted space structure, is a `C^n` local
diffeomorphism. -/]
theorem isLocalDiffeomorph_quotientMk_op (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsLocalDiffeomorph I I n (Quotient.mk (MulAction.orbitRel Γ.op G)) :=
  MulAction.isLocalDiffeomorph_quotientMk (contMDiff_smul_op Γ)

end Subgroup
