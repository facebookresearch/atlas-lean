/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.RiemannSurface.Degree
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Holomorphic maps of degree one

Let `X` and `Y` be connected Hausdorff complex-analytic one-dimensional manifolds, `X` compact and
`Y` nonempty, and `f : X → Y` holomorphic.

## Main results

* `RiemannSurface.degree_eq_one_iff`: `RiemannSurface.degree f hf = 1` if and only if `f` is a
  biholomorphism, that is, the underlying map of a `C^ω` diffeomorphism `X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y`.

For degree one, every fibre consists of one point of multiplicity `1`, so `f` is bijective with
nonvanishing differential; it is a homeomorphism since `X` is compact and `Y` Hausdorff, and in
charts its inverse is the local inverse of an analytic function with nonzero derivative, hence
analytic (`AnalyticAt.analyticAt_localInverse`).

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, AMS, 1995, Chapter II, Corollary 4.10.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [Nonempty Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space Y] [ConnectedSpace Y]
  [Nonempty Y] in
/-- At a point of multiplicity `1`, the derivative of `f` in the preferred charts does not
vanish. -/
private lemma deriv_ne_zero_of_multiplicityAt_eq_one {f : X → Y}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x : X} (h : multiplicityAt f x = 1) :
    deriv (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  have hX := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
  have hY := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (f x)
  have hF := analyticAt_comp_comp_symm hX hY (mem_chart_source ℂ x) (mem_chart_source ℂ (f x))
    (Eventually.of_forall hf)
  rw [multiplicityAt_eq_analyticOrderNatAt hX hY (mem_chart_source ℂ x)
    (mem_chart_source ℂ (f x)) (Eventually.of_forall hf), analyticOrderNatAt,
    ENat.toNat_eq_iff one_ne_zero] at h
  have hord := hF.analyticOrderAt_deriv_add_one
  rw [h] at hord
  have h0 : analyticOrderAt (deriv (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm))
      (chartAt ℂ x x) = 0 := by simpa using hord
  exact hF.deriv.analyticOrderAt_eq_zero.mp h0

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space Y] [ConnectedSpace Y]
  [Nonempty Y] in
/-- The inverse of a holomorphic bijection is holomorphic at the image of a point of
multiplicity `1`, provided it is continuous. -/
private lemma contMDiffAt_symm (e : X ≃ Y) (hcont : Continuous e.symm)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e) {x : X} (hx : multiplicityAt e x = 1) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm (e x) := by
  have hf' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := hf.mdifferentiable (by simp)
  have hp : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hq : e x ∈ (chartAt ℂ (e x)).source := mem_chart_source ℂ (e x)
  have hF := analyticAt_comp_comp_symm (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (e x)) hp hq (Eventually.of_forall hf')
  have hd := deriv_ne_zero_of_multiplicityAt_eq_one hf' hx
  -- the inverse read in charts is a left inverse of `e` read in charts
  have hleft : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      (chartAt ℂ x ∘ e.symm ∘ (chartAt ℂ (e x)).symm)
        ((chartAt ℂ (e x) ∘ e ∘ (chartAt ℂ x).symm) z) = z := by
    have hsymm : (chartAt ℂ x).symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv hp
    have hmem : e ⁻¹' (chartAt ℂ (e x)).source ∈ 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)) := by
      rw [hsymm]
      exact hf'.continuous.continuousAt.preimage_mem_nhds
        ((chartAt ℂ (e x)).open_source.mem_nhds hq)
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hp),
      ((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hp)).preimage_mem_nhds hmem]
      with z hz1 hz2
    simp [(chartAt ℂ (e x)).left_inv hz2, (chartAt ℂ x).right_inv hz1]
  have hloc := (hF.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).localInverse_unique hleft
  have hGa : AnalyticAt ℂ (chartAt ℂ x ∘ e.symm ∘ (chartAt ℂ (e x)).symm)
      ((chartAt ℂ (e x) ∘ e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) :=
    (hF.analyticAt_localInverse hd).congr (EventuallyEq.symm hloc)
  have hFx :
      (chartAt ℂ (e x) ∘ e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = chartAt ℂ (e x) (e x) := by
    simp [(chartAt ℂ x).left_inv hp]
  rw [hFx] at hGa
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  simp only [Equiv.symm_apply_apply, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, Function.id_comp, Function.comp_id,
    contDiffWithinAt_univ, Function.comp_apply]
  exact hGa.contDiffAt

/-- **Degree one and biholomorphisms.** Let `X` and `Y` be connected Hausdorff complex-analytic
one-dimensional manifolds, `X` compact and `Y` nonempty, and `f : X → Y` holomorphic. Then
`degree f hf = 1` if and only if `f` is the underlying map of a `C^ω` diffeomorphism
`X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y`. -/
theorem degree_eq_one_iff {f : X → Y} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    degree f hf = 1 ↔ ∃ Φ : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y, ⇑Φ = f := by
  have hf' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := hf.mdifferentiable (by simp)
  constructor
  · intro h1
    have hne : degree f hf ≠ 0 := by omega
    obtain ⟨a, b, hab⟩ : ∃ a b, f a ≠ f b := by
      simpa using fun hc ↦ hne ((degree_eq_zero_iff hf).mpr hc)
    have hnc := not_eventually_eq_of_ne hf' hab
    have hm1 : ∀ x, 1 ≤ multiplicityAt f x := fun x ↦
      (one_le_multiplicityAt_iff (Eventually.of_forall hf')).mpr (hnc x)
    have hsum : ∀ y, ∑ x ∈ (finite_preimage_singleton hf' hnc y).toFinset,
        multiplicityAt f x = 1 := fun y ↦ by
      rw [← finsum_mem_eq_finite_toFinset_sum, ← fiberDegree, ← degree_eq_fiberDegree hf y, h1]
    have hcard : ∀ y, (finite_preimage_singleton hf' hnc y).toFinset.card ≤ 1 := fun y ↦ by
      calc (finite_preimage_singleton hf' hnc y).toFinset.card
          = ∑ x ∈ (finite_preimage_singleton hf' hnc y).toFinset, 1 := by simp
        _ ≤ ∑ x ∈ (finite_preimage_singleton hf' hnc y).toFinset, multiplicityAt f x :=
          Finset.sum_le_sum fun x _ ↦ hm1 x
        _ = 1 := hsum y
    have hinj : Function.Injective f := by
      intro x x' hxx'
      exact Finset.card_le_one.mp (hcard (f x)) x (by simp) x' (by simp [hxx'])
    have hsurj : Function.Surjective f := surjective_of_degree_ne_zero hf hne
    have hmult : ∀ x, multiplicityAt f x = 1 := fun x ↦ by
      have hle : multiplicityAt f x ≤ 1 := by
        rw [← hsum (f x)]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp)
      have := hm1 x
      omega
    set e := Equiv.ofBijective f ⟨hinj, hsurj⟩
    have hcont : Continuous e.symm :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e) hf'.continuous
    refine ⟨{ toEquiv := e, contMDiff_toFun := hf, contMDiff_invFun := fun y ↦ ?_ }, rfl⟩
    obtain ⟨x, rfl⟩ := hsurj y
    exact contMDiffAt_symm e hcont hf (hmult x)
  · rintro ⟨Φ, rfl⟩
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hmd : mfderiv 𝓘(ℂ) 𝓘(ℂ) Φ (Φ.symm y) ≠ 0 := by
      intro h0
      have h1 : Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm y) (1 : ℂ) = 0 := by
        rw [← ContinuousLinearEquiv.coe_coe, Φ.mfderivToContinuousLinearEquiv_coe, h0]
        rfl
      exact one_ne_zero (α := ℂ) ((ContinuousLinearEquiv.map_eq_zero_iff _).mp h1)
    have hm : multiplicityAt Φ (Φ.symm y) = 1 :=
      (multiplicityAt_eq_one_iff (Eventually.of_forall hf')).mpr hmd
    have hfib : ⇑Φ ⁻¹' {y} = {Φ.symm y} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, Φ.symm_apply_apply], fun h ↦ by rw [h, Φ.apply_symm_apply]⟩
    rw [degree_eq_fiberDegree hf y, fiberDegree, hfib, finsum_mem_singleton, hm]

end RiemannSurface
