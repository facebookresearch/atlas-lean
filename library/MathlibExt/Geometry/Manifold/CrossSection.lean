/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.UnitInterval

/-!
# Cross-sections of products and their images under diffeomorphisms

For a point `y` of a manifold `X` modelled on a normed space and a manifold `Y`, the cross-section
`p ↦ (y, p)` of `X × Y` is a smooth embedding. If `X` with `y` removed is connected and `Y` is
connected, its complement is connected. Composing the cross-section with a diffeomorphism
`Φ` of `X × Y` that is homotopic to the identity keeps all three properties: the composite is a
smooth embedding, its complement is connected, and it is homotopic to the cross-section.

The knotted 3-spheres of Budney and Gabai's Corollary 8.6 are images of the cross-section
`{x₀} × S³` of `S¹ × S³` under diffeomorphisms homotopic to the identity, the elements of
their group `Diff₀(S¹ × S³)`. The last theorem of this file specializes the results above to
`S¹ × S³`, in the form of the per-sphere conditions of `budney_gabai_knotted_three_spheres`.
All results here are derived here. They do not construct such diffeomorphisms or show that
their images are pairwise non-isotopic.

## References

* R. Budney and D. Gabai, *Knotted 3-balls in S⁴*, arXiv:1912.09029v3 (2021)
  (§1; Theorem 8.5; Corollary 8.6), https://arxiv.org/abs/1912.09029v3
-/

open scoped ContDiff Manifold
open Set Metric

@[expose] public section

/-- If `X` with the point `y` removed is connected and `Y` is connected, then the complement of
the cross-section `{y} × Y` in `X × Y` is connected. -/
theorem isConnected_compl_range_prodMk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] {y : X} (h : IsConnected ({y}ᶜ : Set X)) :
    IsConnected (range (Prod.mk y : Y → X × Y))ᶜ := by
  have : (range (Prod.mk y : Y → X × Y))ᶜ = ({y}ᶜ : Set X) ×ˢ (univ : Set Y) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [this]
  exact h.prod isConnected_univ

/-- The unit sphere of a real inner product space with one point removed is connected. -/
theorem isConnected_sphere_compl_singleton {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : sphere (0 : V) 1) :
    IsConnected ({v}ᶜ : Set (sphere (0 : V) 1)) := by
  have hv : ‖(v : V)‖ = 1 := by simp
  have : ({v}ᶜ : Set (sphere (0 : V) 1)) = (stereographic hv).symm '' univ := by
    rw [← stereographic_target hv, (stereographic hv).symm_image_target_eq_source,
      stereographic_source]
  rw [this]
  exact isConnected_univ.image _
    ((stereographic hv).continuousOn_symm.mono (by simp [stereographic_target]))

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M N N' X : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [TopologicalSpace N'] [ChartedSpace G N']
  [TopologicalSpace X] [ChartedSpace E' X]
  {n : ℕ∞ω}

/-- Post-composing a `C^n` embedding with a `C^n` diffeomorphism for the same model with corners
gives a `C^n` embedding. -/
theorem IsSmoothEmbedding.diffeomorph_comp [IsManifold J n N'] {f : M → N}
    (hf : IsSmoothEmbedding I J n f) (Φ : Diffeomorph J J N N' n) :
    IsSmoothEmbedding I J n (Φ ∘ f) :=
  ⟨hf.isImmersion.comp_diffeomorph Φ, Φ.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩

/-- A manifold modelled on a normed space `E'` has, around each point `y`, a chart of its
maximal atlas sending `y` to `0`. -/
theorem exists_mem_maximalAtlas_apply_eq_zero [IsManifold 𝓘(𝕜, E') n X] (y : X) :
    ∃ ψ : OpenPartialHomeomorph X E', ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n X ∧
      y ∈ ψ.source ∧ ψ y = 0 := by
  set c := chartAt E' y y
  let T : E' ≃ₜ E' := Homeomorph.addRight (-c)
  have hT : ContMDiff 𝓘(𝕜, E') 𝓘(𝕜, E') n T :=
    (contDiff_id.add contDiff_const).contMDiff
  have hT' : ContMDiff 𝓘(𝕜, E') 𝓘(𝕜, E') n T.symm :=
    (contDiff_id.add contDiff_const).contMDiff
  refine ⟨(chartAt E' y).trans T.toOpenPartialHomeomorph, ?_, ?_, ?_⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact hT.comp_contMDiffOn (contMDiffOn_chart.mono fun z hz ↦ hz.1)
    · exact contMDiffOn_chart_symm.comp hT'.contMDiffOn fun z hz ↦ hz.2
  · simp
  · simp [T, c]

/-- For a point `y` of a manifold `X` modelled on a normed space `E'`, the cross-section
`p ↦ (y, p)` from a manifold `M` to `X × M` is a `C^n` embedding. -/
theorem isSmoothEmbedding_prodMk_left [IsManifold I n M] [IsManifold 𝓘(𝕜, E') n X] (y : X) :
    IsSmoothEmbedding I (𝓘(𝕜, E').prod I) n (fun p : M ↦ (y, p)) := by
  obtain ⟨ψ, hψ, hyψ, hψy⟩ := exists_mem_maximalAtlas_apply_eq_zero (𝕜 := 𝕜) (E' := E') (n := n) y
  refine ⟨IsImmersionOfComplement.isImmersion (F := E') fun p ↦ ?_,
    isEmbedding_prodMkRight y⟩
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.prodComm 𝕜 E E')
    (chartAt H p) (ψ.prod (chartAt H p)) (mem_chart_source H p) ⟨hyψ, mem_chart_source H p⟩
    (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.mem_maximalAtlas_prod hψ (IsManifold.chart_mem_maximalAtlas p))
    (fun q hq ↦ ⟨hyψ, hq⟩) ?_
  intro u hu
  have h₁ := ((chartAt H p).extend I).right_inv hu
  simp only [Function.comp_apply, ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk]
  rw [OpenPartialHomeomorph.extend_prod, PartialEquiv.prod_coe]
  dsimp only
  rw [h₁]
  simp [hψy]

/-- Let `Φ` be a `C^n` diffeomorphism of `X × M` homotopic to the identity through a homotopy
`G` with `G (0, ·) = Φ` and `G (1, ·) = id`. Then `e = Φ ∘ (p ↦ (y, p))` is a `C^n` embedding,
`e` is homotopic to the cross-section `p ↦ (y, p)` through `(t, p) ↦ G (t, (y, p))`, and if
the complement of the cross-section is connected then so is the complement of the range of
`e`. -/
theorem diffeomorph_comp_prodMk [IsManifold I n M] [IsManifold 𝓘(𝕜, E') n X]
    (Φ : Diffeomorph (𝓘(𝕜, E').prod I) (𝓘(𝕜, E').prod I) (X × M) (X × M) n)
    (G : unitInterval × (X × M) → X × M) (hG : Continuous G)
    (hG₀ : ∀ q, G (0, q) = Φ q) (hG₁ : ∀ q, G (1, q) = q) (y : X)
    (hc : IsConnected (range (Prod.mk y : M → X × M))ᶜ) :
    IsSmoothEmbedding I (𝓘(𝕜, E').prod I) n (fun p ↦ Φ (y, p)) ∧
      IsConnected (range fun p ↦ Φ (y, p))ᶜ ∧
      ∃ K : unitInterval × M → X × M, Continuous K ∧
        (∀ p, K (0, p) = Φ (y, p)) ∧ ∀ p, K (1, p) = (y, p) := by
  refine ⟨(isSmoothEmbedding_prodMk_left y).diffeomorph_comp Φ, ?_,
    fun q ↦ G (q.1, (y, q.2)), by fun_prop, fun p ↦ hG₀ _, fun p ↦ hG₁ _⟩
  have : (range fun p ↦ Φ (y, p))ᶜ = Φ '' (range (Prod.mk y : M → X × M))ᶜ := by
    rw [image_compl_eq (f := ⇑Φ) Φ.toHomeomorph.bijective, ← range_comp]
    rfl
  rw [this]
  exact hc.image _ Φ.continuous.continuousOn

/-- **Diffeomorphisms of `S¹ × S³` homotopic to the identity, applied to the cross-section.**
Let `S¹ ⊂ ℝ²` and `S³ ⊂ ℝ⁴` be the unit spheres, `x₀ ∈ S¹`, and `Φ` a smooth diffeomorphism of
`S¹ × S³` with a homotopy `G` from `Φ` to the identity. Then `e = (p ↦ Φ (x₀, p))` is a smooth
embedding `S³ → S¹ × S³`, the complement of its image is connected, and `e` is homotopic to the
cross-section `p ↦ (x₀, p)`. These are the conditions that
`budney_gabai_knotted_three_spheres` asks of each of its spheres.

Derived here. Budney and Gabai obtain their knotted 3-spheres as such images
(R. Budney and D. Gabai, *Knotted 3-balls in S⁴*, arXiv:1912.09029v3 (2021), §1 and
Theorem 8.5); this theorem neither constructs such diffeomorphisms nor compares their images
up to isotopy. -/
theorem sphere_diffeomorph_comp_prodMk
    (Φ : Diffeomorph ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    (G : unitInterval ×
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hG : Continuous G) (hG₀ : ∀ q, G (0, q) = Φ q) (hG₁ : ∀ q, G (1, q) = q)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsSmoothEmbedding (𝓡 3) ((𝓡 1).prod (𝓡 3)) ∞ (fun p ↦ Φ (x₀, p)) ∧
      IsConnected (range fun p ↦ Φ (x₀, p))ᶜ ∧
      ∃ K : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Continuous K ∧ (∀ p, K (0, p) = Φ (x₀, p)) ∧ ∀ p, K (1, p) = (x₀, p) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  exact diffeomorph_comp_prodMk Φ G hG hG₀ hG₁ x₀
    (isConnected_compl_range_prodMk (isConnected_sphere_compl_singleton x₀))

end Manifold
