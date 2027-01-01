/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import MathlibExt.Geometry.Manifold.Instances.RiemannSphere

import MathlibExt.Geometry.Manifold.RiemannSurface.DegreeOne

/-!
# Compact Riemann surfaces with a function that has one simple pole

A function on a compact connected Riemann surface `X` that is holomorphic except for one simple
pole extends to a holomorphic map from `X` to the Riemann sphere `OnePoint ℂ`. The fibre of this
map over `∞` is the pole, with multiplicity one, so the map has degree one and is a biholomorphism
(`RiemannSurface.exists_diffeomorph_onePoint_of_meromorphicOrderAt_eq_neg_one`).
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

private lemma chartAt_mem_maximalAtlas {n : ℕ∞ω} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) n Y] (q : Y) :
    chartAt ℂ q ∈ IsManifold.maximalAtlas 𝓘(ℂ) n Y :=
  IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := n) q

/-- A function on `X` whose expression in the preferred chart at `q` is analytic is analytic. -/
private lemma contMDiffAt_of_analyticAt {F : X → ℂ} {q : X}
    (h : AnalyticAt ℂ (F ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F q := by
  have hq := (chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ q) q :=
    (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := q)).contMDiffAt hq
  refine (h.contDiffAt.contMDiffAt.comp q h1).congr_of_eventuallyEq ?_
  filter_upwards [hq] with y hy
  simp [(chartAt ℂ q).left_inv hy]

/-- **A compact Riemann surface with a function that has one simple pole is the Riemann sphere.**
Let `X` be a compact connected Riemann surface, that is, a compact connected Hausdorff space with a
complex-analytic atlas modelled on `ℂ`, and let `p` be a point of `X`. Let `F : X → ℂ` be complex
differentiable at every point other than `p`, and suppose that `F` has a simple pole at `p`: in the
preferred chart at `p` its meromorphic order is `-1`. Then the map from `X` to the Riemann sphere
`OnePoint ℂ` that sends `p` to `∞` and every other point `x` to `F x` is a biholomorphism. -/
theorem exists_diffeomorph_onePoint_of_meromorphicOrderAt_eq_neg_one [T2Space X] [CompactSpace X]
    [ConnectedSpace X] {F : X → ℂ} {p : X}
    (hF : ∀ x, x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x)
    (hp : meromorphicOrderAt (F ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = -1) :
    ∃ Φ : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ, Φ p = OnePoint.infty ∧ ∀ x, x ≠ p → Φ x = F x := by
  classical
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) (by simp)
  have : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) (by simp)
  set φ := chartAt ℂ p
  set z₀ := φ p
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  have hpt : z₀ ∈ φ.target := mem_chart_target ℂ p
  have hsymm : φ.symm z₀ = p := φ.left_inv hps
  -- the map to the Riemann sphere
  set Φ : X → OnePoint ℂ := fun x ↦ if x = p then OnePoint.infty else ((F x : ℂ) : OnePoint ℂ)
    with hΦ
  have hΦp : Φ p = OnePoint.infty := by simp [hΦ]
  have hΦx : ∀ x, x ≠ p → Φ x = ((F x : ℂ) : OnePoint ℂ) := fun x hx ↦ by simp [hΦ, hx]
  -- near `p` it is the inverse of a function `G` with a simple zero, read in the chart at infinity
  obtain ⟨g, hg, hg0, hFg⟩ := (meromorphicOrderAt_eq_int_iff (n := -1)
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hp]; decide))).mp hp
  set G : ℂ → ℂ := fun z ↦ (z - z₀) * (g z)⁻¹ with hG
  have hGa : AnalyticAt ℂ G z₀ := (analyticAt_id.sub analyticAt_const).mul (hg.inv hg0)
  have hΦG : ∀ᶠ z in 𝓝 z₀, Φ (φ.symm z) = OnePoint.invCoe (G z) := by
    filter_upwards [eventually_nhdsWithin_iff.mp hFg, hg.continuousAt.eventually_ne hg0,
      φ.open_target.mem_nhds hpt] with z hz hgz hzt
    by_cases hzz : z = z₀
    · simp [hzz, hsymm, hΦp, hG]
    · have hne : φ.symm z ≠ p := fun h ↦ hzz (by rw [← φ.right_inv hzt, h])
      have hGz : G z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hzz) (inv_ne_zero hgz)
      rw [hΦx _ hne, OnePoint.invCoe_of_ne_zero hGz, ← Function.comp_apply (f := F), hz hzz]
      simp [hG, mul_comm]
  have hΦm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Φ := by
    intro x
    by_cases hx : x = p
    · subst hx
      have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (G ∘ φ) x := by
        refine contMDiffAt_of_analyticAt (hGa.congr ?_)
        filter_upwards [φ.open_target.mem_nhds hpt] with z hz
        exact congrArg G (φ.right_inv hz).symm
      refine (RiemannSphere.contMDiff_invCoe.contMDiffAt.comp x h1).congr_of_eventuallyEq ?_
      filter_upwards [(φ.continuousAt hps).eventually hΦG, φ.open_source.mem_nhds hps] with y hy hys
      rwa [φ.left_inv hys] at hy
    · have hev : ∀ᶠ y in 𝓝 x, y ≠ p := isOpen_ne.mem_nhds hx
      have h1 : AnalyticAt ℂ (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
        analyticAt_comp_comp_symm (e' := chartAt ℂ (F x)) (chartAt_mem_maximalAtlas x)
          (chartAt_mem_maximalAtlas _) (mem_chart_source ℂ x) (mem_chart_source ℂ _)
          (hev.mono fun y hy ↦ hF y hy)
      refine (RiemannSphere.contMDiff_coe.contMDiffAt.comp x
        (contMDiffAt_of_analyticAt h1)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy using hΦx y hy
  -- the fibre over infinity is the pole, with multiplicity one
  have hfib : Φ ⁻¹' {OnePoint.infty} = {p} := by
    ext x
    refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hx ↦ by rw [mem_singleton_iff.mp hx]; exact hΦp⟩
    rw [mem_preimage, mem_singleton_iff, hΦx x hne] at hx
    exact OnePoint.coe_ne_infty _ hx
  have hmult : multiplicityAt Φ p = 1 := by
    rw [multiplicityAt_eq_analyticOrderNatAt (chartAt_mem_maximalAtlas p)
      (chartAt_mem_maximalAtlas (OnePoint.infty : OnePoint ℂ)) hps
      (by rw [hΦp]; exact mem_chart_source ℂ _)
      (Eventually.of_forall (hΦm.mdifferentiable (by simp)))]
    have h1 : (fun z ↦ (chartAt ℂ (OnePoint.infty : OnePoint ℂ) ∘ Φ ∘ φ.symm) z -
        (chartAt ℂ (OnePoint.infty : OnePoint ℂ) ∘ Φ ∘ φ.symm) (φ p)) =ᶠ[𝓝 z₀] G := by
      filter_upwards [hΦG] with z hz
      have e1 : Φ (φ.symm (φ p)) = OnePoint.infty := by rw [φ.left_inv hps, hΦp]
      simp only [Function.comp_apply, e1, hz, RiemannSphere.chartAt_infty,
        RiemannSphere.chartInfty_infty, sub_zero, ← RiemannSphere.chartInfty_symm_apply]
      exact RiemannSphere.chartInfty.right_inv (by simp)
    have h2 : analyticOrderAt G z₀ = (1 : ℕ) := hGa.analyticOrderAt_eq_natCast.mpr
      ⟨fun z ↦ (g z)⁻¹, hg.inv hg0, inv_ne_zero hg0, Eventually.of_forall fun z ↦ by simp [hG]⟩
    rw [analyticOrderNatAt, analyticOrderAt_congr h1, h2]
    simp
  have hdeg : degree Φ hΦm = 1 := by
    rw [degree_eq_fiberDegree hΦm OnePoint.infty, fiberDegree, hfib, finsum_mem_singleton, hmult]
  obtain ⟨Ψ, hΨ⟩ := (degree_eq_one_iff hΦm).mp hdeg
  exact ⟨Ψ, by rw [hΨ, hΦp], fun x hx ↦ by rw [hΨ, hΦx x hx]⟩

end RiemannSurface
