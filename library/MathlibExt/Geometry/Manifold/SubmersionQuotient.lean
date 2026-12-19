/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Submersion

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import MathlibExt.Geometry.Manifold.SubmersionOfSurjectiveMFDeriv

/-!
# Surjective submersions are smooth quotient maps

Let `f : M → N` be a `C^n` submersion at every point, in the sense of Mathlib's
`Manifold.IsSubmersionAt` (local normal forms in charts of the maximal atlases), where the model of
`M` is boundaryless (`N` may have boundary). This file proves:

* through every point `x` of `M` there is a `C^n` local section of `f`: a map `σ : N → M` that is
  `C^n` on an open neighbourhood `U` of `f x`, satisfies `f (σ y) = y` on `U`, and sends `f x`
  to `x`. Conversely, over `ℝ` or `ℂ`, for `C^n` manifolds `M` modelled on a complete space and
  `N` on a finite-dimensional one, with `1 ≤ n`, a map that is `C^n` near `x` and has a `C^n`
  local section through `x` is a submersion at `x`;
* a set is a neighbourhood of `f x` exactly when its preimage is a neighbourhood of `x`; hence
  images of open sets are open, and if `f` is surjective, `N` carries the quotient topology of
  `f`;
* if `f` is surjective, smoothness of a map `F` out of `N` can be tested on `F ∘ f`: for `m ≤ n`,
  `F` is `C^m` exactly when `F ∘ f` is;
* if `f` is surjective and `m ≤ n`, every `C^m` map out of `M` that takes equal values at points
  with equal images under `f` is `Φ' ∘ f` for exactly one `C^m` map `Φ'` out of `N`;
* if `f₁ : M → N₁` and `f₂ : M → N₂` are surjective submersions identifying the same points of
  `M`, exactly one `C^n` diffeomorphism `e : N₁ ≃ N₂` satisfies `e ∘ f₁ = f₂`.

## Main results

* `Manifold.IsSubmersionAt.exists_contMDiffOn_section`: local sections through every point.
* `Manifold.surjective_mfderiv_of_section`: a map that is differentiable at `x` and has a `C^n`
  local section through `x` with `n ≥ 1` has surjective differential at `x`.
* `Manifold.IsSubmersionAt.of_exists_section`: over `ℝ` or `ℂ`, such a map that is `C^n` near
  `x` is a submersion at `x`; `Manifold.forall_isSubmersionAt_iff_forall_exists_section`
  combines both directions.
* `Manifold.IsSubmersionAt.map_nhds_eq`, `Manifold.isOpenMap_of_forall_isSubmersionAt`,
  `Manifold.isQuotientMap_of_forall_isSubmersionAt`: neighbourhoods, openness and the quotient
  topology (also `Manifold.IsSubmersion.isOpenMap` and `Manifold.IsSubmersion.isQuotientMap`).
* `Manifold.contMDiff_iff_contMDiff_comp_of_forall_isSubmersionAt`: testing smoothness after
  composing with a surjective submersion.
* `Manifold.existsUnique_contMDiff_comp_eq_of_forall_isSubmersionAt`: factoring maps through a
  surjective submersion.
* `Manifold.existsUnique_diffeomorph_comp_eq_of_forall_isSubmersionAt`: uniqueness of smooth
  quotients.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 4.26, Proposition 4.28 and
  Theorems 4.29, 4.30 and 4.31.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped Manifold Topology ContDiff
open Set Filter Function

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H G K : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace K]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {L : ModelWithCorners 𝕜 E'' K}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace P] [ChartedSpace K P]
  {n m : ℕ∞ω} {f : M → N} {x : M}

/-- Let `f : M → N` be a `C^n` submersion at `x`, where the model of `M` is boundaryless. Then
`f` has a `C^n` local section through `x`: there are an open set `U ∋ f x` and a map
`σ : N → M` that is `C^n` on `U`, satisfies `f (σ y) = y` for `y ∈ U`, and sends `f x` to `x`. -/
theorem IsSubmersionAt.exists_contMDiffOn_section [I.Boundaryless]
    (h : IsSubmersionAt I J n f x) :
    ∃ U : Set N, IsOpen U ∧ f x ∈ U ∧ ∃ σ : N → M,
      ContMDiffOn J I n σ U ∧ EqOn (f ∘ σ) id U ∧ σ (f x) = x := by
  set φ := h.domChart.extend I with hφ
  set ψ := h.codChart.extend J with hψ
  set v₀ := (h.equiv (φ x)).2
  set s : E' → E := fun u => h.equiv.symm (u, v₀) with hs
  have hxφ : x ∈ φ.source := by
    rw [hφ, OpenPartialHomeomorph.extend_source]
    exact h.mem_domChart_source
  have hxt : φ x ∈ φ.target := φ.map_source hxφ
  have hφx : φ.symm (φ x) = x := φ.left_inv hxφ
  have hψfx : ψ (f x) = (h.equiv (φ x)).1 := by
    have hw := h.writtenInCharts hxt
    simp only [Function.comp_apply] at hw
    rw [← hw, ← hφ, ← hψ, hφx]
  have hsfx : s (ψ (f x)) = φ x := by
    simp only [hs, hψfx, v₀, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
  have hsc : ContDiff 𝕜 n s := h.equiv.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  set U : Set N := h.codChart.source ∩ ψ ⁻¹' (s ⁻¹' φ.target) with hU
  have hUo : IsOpen U := by
    have h' := (h.codChart.continuousOn_extend (I := J)).isOpen_inter_preimage
      h.codChart.isOpen_extend_source
      ((h.domChart.isOpen_extend_target (I := I)).preimage hsc.continuous)
    rwa [OpenPartialHomeomorph.extend_source] at h'
  have hfxU : f x ∈ U := ⟨h.mem_codChart_source, by
    change s (ψ (f x)) ∈ φ.target
    rw [hsfx]
    exact hxt⟩
  refine ⟨U, hUo, hfxU, φ.symm ∘ s ∘ ψ, ?_, ?_, ?_⟩
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h2 : ContMDiffAt J 𝓘(𝕜, E') n ψ y :=
      h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas hy.1
    have h3 : ContMDiffAt 𝓘(𝕜, E') 𝓘(𝕜, E) n s (ψ y) := hsc.contDiffAt.contMDiffAt
    have hmem : s (ψ y) ∈ I '' h.domChart.target := by
      rw [← OpenPartialHomeomorph.extend_target']
      exact hy.2
    have hopen : IsOpen (I '' h.domChart.target) := by
      rw [← OpenPartialHomeomorph.extend_target']
      exact h.domChart.isOpen_extend_target
    have h4 : ContMDiffAt 𝓘(𝕜, E) I n φ.symm (s (ψ y)) :=
      (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas _ hmem).contMDiffAt
        (hopen.mem_nhds hmem)
    exact h4.comp y (h3.comp y h2)
  · intro y hy
    have ha : s (ψ y) ∈ φ.target := hy.2
    have hsrc : φ.symm (s (ψ y)) ∈ h.domChart.source := by
      have h1 := φ.map_target ha
      rwa [hφ, OpenPartialHomeomorph.extend_source] at h1
    have hfsrc : f (φ.symm (s (ψ y))) ∈ ψ.source := by
      rw [hψ, OpenPartialHomeomorph.extend_source]
      exact h.source_subset_preimage_source hsrc
    have hysrc : y ∈ ψ.source := by
      rw [hψ, OpenPartialHomeomorph.extend_source]
      exact hy.1
    have hw := h.writtenInCharts ha
    simp only [Function.comp_apply, hs, ContinuousLinearEquiv.apply_symm_apply] at hw
    exact ψ.injOn hfsrc hysrc hw
  · simp only [Function.comp_apply, hsfx, hφx]

/-- Let `f : M → N` be differentiable at `x`, and let `σ : N → M` be `C^n` on an open set
`U ∋ f x`, with `n ≠ 0`, `f (σ y) = y` for `y ∈ U` and `σ (f x) = x`. Then the differential of
`f` at `x` is surjective. -/
theorem surjective_mfderiv_of_section (hn : n ≠ 0) (hf : MDifferentiableAt I J f x)
    {U : Set N} (hU : IsOpen U) (hxU : f x ∈ U) {σ : N → M} (hσ : ContMDiffOn J I n σ U)
    (hσf : EqOn (f ∘ σ) id U) (hσx : σ (f x) = x) :
    Surjective (mfderiv I J f x) := by
  have hσd : MDifferentiableAt J I σ (f x) :=
    ((hσ (f x) hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt hn
  have hfd : MDifferentiableAt I J f (σ (f x)) := by rwa [hσx]
  have hcomp := mfderiv_comp (f x) hfd hσd
  have hev : (f ∘ σ) =ᶠ[𝓝 (f x)] id := hσf.eventuallyEq_of_mem (hU.mem_nhds hxU)
  rw [hev.mfderiv_eq, mfderiv_id] at hcomp
  intro w
  refine ⟨mfderiv J I σ (f x) w, ?_⟩
  have h' := congrArg (fun A => A w) hcomp
  have hx : mfderiv I J f x = mfderiv I J f (σ (f x)) := by rw [hσx]
  rw [hx]
  exact h'.symm

/-- Over `ℝ` or `ℂ`, let `M` be a `C^n` manifold modelled on a complete space with a boundaryless
model, `N` a `C^n` manifold modelled on a finite-dimensional space, and `1 ≤ n`. Let `f : M → N`
be `C^n` at every point near `x`, and suppose that `f` has a `C^n` local section through `x`: a
map `σ : N → M` that is `C^n` on an open set `U ∋ f x`, with `f (σ y) = y` for `y ∈ U` and
`σ (f x) = x`. Then `f` is a `C^n` submersion at `x`. -/
theorem IsSubmersionAt.of_exists_section [IsRCLikeNormedField 𝕜] [CompleteSpace E]
    [FiniteDimensional 𝕜 E'] [I.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : 1 ≤ n) (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hσ : ∃ U : Set N, IsOpen U ∧ f x ∈ U ∧ ∃ σ : N → M,
      ContMDiffOn J I n σ U ∧ EqOn (f ∘ σ) id U ∧ σ (f x) = x) :
    IsSubmersionAt I J n f x := by
  obtain ⟨U, hU, hxU, σ, hσ, hσf, hσx⟩ := hσ
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  exact IsSubmersionAt.of_surjective_mfderiv hn hf <|
    surjective_mfderiv_of_section hn0 (hf.self_of_nhds.mdifferentiableAt hn0) hU hxU hσ hσf hσx

/-- Submersions are characterised by local sections. Over `ℝ` or `ℂ`, let `M` be a `C^n` manifold
modelled on a complete space with a boundaryless model, `N` a `C^n` manifold modelled on a
finite-dimensional space, `1 ≤ n`, and `f : M → N` a `C^n` map. Then `f` is a `C^n` submersion at
every point if and only if through every point `x` it has a `C^n` local section: a map
`σ : N → M` that is `C^n` on an open set `U ∋ f x`, with `f (σ y) = y` for `y ∈ U` and
`σ (f x) = x`. -/
theorem forall_isSubmersionAt_iff_forall_exists_section [IsRCLikeNormedField 𝕜]
    [CompleteSpace E] [FiniteDimensional 𝕜 E'] [I.Boundaryless] [IsManifold I n M]
    [IsManifold J n N] (hn : 1 ≤ n) (hf : ContMDiff I J n f) :
    (∀ x, IsSubmersionAt I J n f x) ↔ ∀ x, ∃ U : Set N, IsOpen U ∧ f x ∈ U ∧ ∃ σ : N → M,
      ContMDiffOn J I n σ U ∧ EqOn (f ∘ σ) id U ∧ σ (f x) = x := by
  exact ⟨fun h x => (h x).exists_contMDiffOn_section,
    fun h x => IsSubmersionAt.of_exists_section hn (Eventually.of_forall hf) (h x)⟩

/-- Let `f : M → N` be a `C^n` submersion at `x`, where the model of `M` is boundaryless. Then `f`
maps the neighbourhood filter of `x` onto that of `f x`: a set is a neighbourhood of `f x` if and
only if its preimage under `f` is a neighbourhood of `x`; in particular, images of neighbourhoods
of `x` are neighbourhoods of `f x`. -/
theorem IsSubmersionAt.map_nhds_eq [I.Boundaryless] (h : IsSubmersionAt I J n f x) :
    (𝓝 x).map f = 𝓝 (f x) := by
  refine le_antisymm h.contMDiffAt.continuousAt fun t ht => ?_
  obtain ⟨U, hU, hxU, σ, hσ, hσf, hσx⟩ := h.exists_contMDiffOn_section
  have hσc : ContinuousAt σ (f x) := (hσ.continuousOn.continuousAt (hU.mem_nhds hxU))
  have hpre : σ ⁻¹' (f ⁻¹' t) ∈ 𝓝 (f x) := hσc.preimage_mem_nhds (by rwa [hσx])
  filter_upwards [hpre, hU.mem_nhds hxU] with y hy hyU
  have : f (σ y) = y := hσf hyU
  rwa [← this]

/-- Let `f : M → N` be a `C^n` submersion at every point, where the model of `M` is boundaryless.
Then the image under `f` of every open subset of `M` is open in `N`. -/
theorem isOpenMap_of_forall_isSubmersionAt [I.Boundaryless]
    (h : ∀ x, IsSubmersionAt I J n f x) : IsOpenMap f :=
  IsOpenMap.of_nhds_le fun x => (h x).map_nhds_eq.ge

/-- Let `f : M → N` be a surjective map that is a `C^n` submersion at every point, where the model
of `M` is boundaryless. Then `N` carries the quotient topology of `f`: a subset of `N` is open if
and only if its preimage under `f` is open. -/
theorem isQuotientMap_of_forall_isSubmersionAt [I.Boundaryless]
    (h : ∀ x, IsSubmersionAt I J n f x) (hsurj : Surjective f) : Topology.IsQuotientMap f :=
  (isOpenMap_of_forall_isSubmersionAt h).isQuotientMap
    (continuous_iff_continuousAt.mpr fun x => (h x).contMDiffAt.continuousAt) hsurj

/-- Let `f : M → N` be a `C^n` submersion in the sense of `Manifold.IsSubmersion`, where the model
of `M` is boundaryless. Then the image under `f` of every open subset of `M` is open in `N`. -/
theorem IsSubmersion.isOpenMap [I.Boundaryless] (h : IsSubmersion I J n f) : IsOpenMap f :=
  isOpenMap_of_forall_isSubmersionAt h.isSubmersionAt

/-- Let `f : M → N` be a surjective `C^n` submersion in the sense of `Manifold.IsSubmersion`,
where the model of `M` is boundaryless. Then `N` carries the quotient topology of `f`: a subset of
`N` is open if and only if its preimage under `f` is open. -/
theorem IsSubmersion.isQuotientMap [I.Boundaryless] (h : IsSubmersion I J n f)
    (hsurj : Surjective f) : Topology.IsQuotientMap f :=
  isQuotientMap_of_forall_isSubmersionAt h.isSubmersionAt hsurj

/-- Let `f : M → N` be a surjective map that is a `C^n` submersion at every point, where the model
of `M` is boundaryless, and let `m ≤ n`. For a map `F : N → P` into any charted space `P`, being
`C^m` can be tested after composing with `f`: `F` is `C^m` exactly when `F ∘ f` is. -/
theorem contMDiff_iff_contMDiff_comp_of_forall_isSubmersionAt [I.Boundaryless]
    (h : ∀ x, IsSubmersionAt I J n f x) (hsurj : Surjective f) (hmn : m ≤ n)
    {F : N → P} : ContMDiff J L m F ↔ ContMDiff I L m (F ∘ f) := by
  refine ⟨fun hF => hF.comp (fun x => ((h x).contMDiffAt).of_le hmn), fun hF q => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj q
  obtain ⟨U, hU, hxU, σ, hσ, hσf, hσx⟩ := (h x).exists_contMDiffOn_section
  have hσa : ContMDiffAt J I m σ (f x) :=
    ((hσ (f x) hxU).contMDiffAt (hU.mem_nhds hxU)).of_le hmn
  have hcomp : ContMDiffAt J L m ((F ∘ f) ∘ σ) (f x) := by
    refine ContMDiffAt.comp (f x) ?_ hσa
    rw [hσx]
    exact hF x
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU] with y hy
  simp only [Function.comp_apply]
  rw [show f (σ y) = y from hσf hy]

/-- Let `f : M → N` be a surjective map that is a `C^n` submersion at every point, where the model
of `M` is boundaryless, let `m ≤ n`, and let `Φ : M → P` be a `C^m` map into any charted space `P`
such that `Φ x = Φ y` whenever `f x = f y`. Then `Φ` factors through `f` by a `C^m` map, and by
only one: exactly one `C^m` map `Φ' : N → P` satisfies `Φ' ∘ f = Φ`. -/
theorem existsUnique_contMDiff_comp_eq_of_forall_isSubmersionAt [I.Boundaryless]
    (h : ∀ x, IsSubmersionAt I J n f x) (hsurj : Surjective f) (hmn : m ≤ n)
    {Φ : M → P} (hΦ : ContMDiff I L m Φ) (hconst : ∀ x y, f x = f y → Φ x = Φ y) :
    ∃! Φ' : N → P, ContMDiff J L m Φ' ∧ Φ' ∘ f = Φ := by
  set Φ' : N → P := fun q => Φ (surjInv hsurj q)
  have hΦ' : Φ' ∘ f = Φ := funext fun x => hconst _ x (surjInv_eq hsurj (f x))
  refine ⟨Φ', ⟨(contMDiff_iff_contMDiff_comp_of_forall_isSubmersionAt h hsurj hmn).mpr
    (hΦ'.symm ▸ hΦ), hΦ'⟩, fun Ψ hΨ => ?_⟩
  exact hsurj.injective_comp_right (hΨ.2.trans hΦ'.symm)

variable {E₁ E₂ H₁ H₂ N₁ N₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
  {J₁ : ModelWithCorners 𝕜 E₁ H₁} {J₂ : ModelWithCorners 𝕜 E₂ H₂}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [TopologicalSpace N₂] [ChartedSpace H₂ N₂]

/-- Let `f₁ : M → N₁` and `f₂ : M → N₂` be surjective maps that are `C^n` submersions at every
point, where the model of `M` is boundaryless, and suppose that they identify the same points of
`M` (`f₁ x = f₁ y ↔ f₂ x = f₂ y`). Then `N₁` and `N₂` are identified by a `C^n` diffeomorphism
compatible with the two maps, and by only one: exactly one `C^n` diffeomorphism `e : N₁ ≃ N₂`
satisfies `e ∘ f₁ = f₂`. -/
theorem existsUnique_diffeomorph_comp_eq_of_forall_isSubmersionAt [I.Boundaryless]
    {f₁ : M → N₁} {f₂ : M → N₂}
    (h₁ : ∀ x, IsSubmersionAt I J₁ n f₁ x) (h₂ : ∀ x, IsSubmersionAt I J₂ n f₂ x)
    (hsurj₁ : Surjective f₁) (hsurj₂ : Surjective f₂)
    (hfib : ∀ x y, f₁ x = f₁ y ↔ f₂ x = f₂ y) :
    ∃! e : N₁ ≃ₘ^n⟮J₁, J₂⟯ N₂, ⇑e ∘ f₁ = f₂ := by
  have hc₁ : ContMDiff I J₁ n f₁ := fun x => (h₁ x).contMDiffAt
  have hc₂ : ContMDiff I J₂ n f₂ := fun x => (h₂ x).contMDiffAt
  obtain ⟨F, ⟨hF, hFe⟩, -⟩ :=
    existsUnique_contMDiff_comp_eq_of_forall_isSubmersionAt h₁ hsurj₁ le_rfl hc₂
    fun x y hxy => (hfib x y).mp hxy
  obtain ⟨G, ⟨hG, hGe⟩, -⟩ :=
    existsUnique_contMDiff_comp_eq_of_forall_isSubmersionAt h₂ hsurj₂ le_rfl hc₁
    fun x y hxy => (hfib x y).mpr hxy
  have hGF : G ∘ F = id := hsurj₁.injective_comp_right <| by
    change (G ∘ F) ∘ f₁ = id ∘ f₁
    rw [Function.comp_assoc, hFe, hGe, Function.id_comp]
  have hFG : F ∘ G = id := hsurj₂.injective_comp_right <| by
    change (F ∘ G) ∘ f₂ = id ∘ f₂
    rw [Function.comp_assoc, hGe, hFe, Function.id_comp]
  let e₀ : N₁ ≃ₘ^n⟮J₁, J₂⟯ N₂ :=
    { toEquiv := ⟨F, G, congrFun hGF, congrFun hFG⟩
      contMDiff_toFun := hF
      contMDiff_invFun := hG }
  refine ⟨e₀, hFe, fun e he => ?_⟩
  ext x
  exact congrFun (hsurj₁.injective_comp_right (he.trans hFe.symm)) x

end Manifold
