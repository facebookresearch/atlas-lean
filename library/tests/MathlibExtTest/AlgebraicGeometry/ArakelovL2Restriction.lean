/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ArakelovL2Restriction

/-!
# Tests for the restriction of `L²` norms to a submanifold

`MetaMathlibExt.exists_integral_submanifold_sq_le_integral_sq` is applied to a point `x₀` of `M`,
a closed complex submanifold of dimension `0`, with the unit mass as its volume. All the hypotheses
on the submanifold hold there, and the inequality bounds `|s|²(x₀)`. A second corollary states the
inequality for the `L²` norms themselves.
-/

open MeasureTheory MetaMathlibExt
open scoped Manifold ContDiff

namespace MathlibExtTest.AlgebraicGeometry.ArakelovL2Restriction

noncomputable section

variable {n k l : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]

section Point

attribute [local instance] ChartedSpace.ofDiscreteTopology

/-- A point is a complex manifold of dimension `0`. -/
instance isManifold_point (x₀ : M) : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω ({x₀} : Set M) :=
  IsManifold.of_discreteTopology ω

/-- The inclusion of a point is a holomorphic embedding. -/
theorem isSmoothEmbedding_point (x₀ : M) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 0 → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Subtype.val : ({x₀} : Set M) → M) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := Fin n → ℂ) fun y ↦ ?_, .subtypeVal⟩
  have hval : ∀ z : ({x₀} : Set M), (z : M) = x₀ := fun z ↦ z.2
  -- the preferred chart of `M` at `x₀`, translated so that it takes `x₀` to the origin
  refine .mk_of_charts (.uniqueProd ℂ _ _) (chartAt (Fin 0 → ℂ) y)
    ((chartAt (Fin n → ℂ) x₀).transHomeomorph (.subRight (chartAt (Fin n → ℂ) x₀ x₀)))
    (mem_chart_source _ y) ?_ (IsManifold.chart_mem_maximalAtlas y)
    (OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_) ?_ ?_
  · simp [hval]
  · exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn contMDiffOn_chart
  · exact contMDiffOn_chart_symm.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      fun _ h ↦ h
  · intro z _
    simp [hval]
  · intro z _
    simp [hval]

/-- The cover of a point by its one chart. -/
def pointCover (x₀ : M) : Gromov.ChartCover 0 1 ({x₀} : Set M) where
  chart _ := chartAt (Fin 0 → ℂ) (⟨x₀, rfl⟩ : ({x₀} : Set M))
  compatible _ := IsManifold.chart_mem_maximalAtlas _
  covers y := ⟨0, by
    rw [Subsingleton.elim y ⟨x₀, rfl⟩]
    exact mem_chart_source _ _⟩

/-- The unit mass is a smooth positive volume on a point. -/
def pointVolume [MeasurableSpace M] (x₀ : M) : Gromov.PositiveVolume (pointCover x₀) where
  measure := Measure.dirac ⟨x₀, rfl⟩
  density _ _ := 1
  smooth _ := contDiffOn_const
  positive _ _ _ := one_pos
  map_restrict i := by
    have hs : ((pointCover x₀).chart i).source = Set.univ :=
      Subsingleton.eq_univ_of_nonempty ⟨_, mem_chart_source (Fin 0 → ℂ) _⟩
    have ht : ((pointCover x₀).chart i).target = Set.univ :=
      Subsingleton.eq_univ_of_nonempty ⟨_, mem_chart_target (Fin 0 → ℂ) _⟩
    rw [hs, ht, Measure.restrict_univ, Measure.restrict_univ,
      Measure.map_dirac' (measurable_of_subsingleton_codomain _),
      Measure.volume_pi_eq_dirac ((pointCover x₀).chart i ⟨x₀, rfl⟩)]
    simp

/-- **Restriction to a point.** For `V = {x₀}` with the unit mass, the inequality bounds the squared
norm of a section at `x₀` by a multiple of its squared `L²` norm on `M`. -/
theorem exists_sq_le_integral_sq [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {U : Gromov.ChartCover n k M} (Ω : Gromov.PositiveVolume U) (H : Gromov.HermitianLines U l)
    (x₀ : M) :
    ∃ C : ℝ, ∀ (m : Fin l → ℕ) (s : Gromov.Section H m), s.pointwiseNorm x₀ ^ 2 ≤
      C * (1 + ∑ a, (m a : ℝ)) ^ (2 * n) * ∫ x, s.pointwiseNorm x ^ 2 ∂Ω.measure := by
  simpa [pointVolume] using exists_integral_submanifold_sq_le_integral_sq Ω H
    isClosed_singleton (isSmoothEmbedding_point x₀) (pointVolume x₀)

end Point

/-- **`L²` norms.** The `L²` norm of a section on a closed complex submanifold `V` is at most
`C' (1 + ∑ m)^n` times its `L²` norm on `M`. -/
theorem exists_sqrt_integral_submanifold_le [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {U : Gromov.ChartCover n k M} (ΩM : Gromov.PositiveVolume U) (H : Gromov.HermitianLines U l)
    {V : Set M} (hV : IsClosed V) {d k' : ℕ} [ChartedSpace (Fin d → ℂ) V]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω V]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (Subtype.val : V → M))
    {W : Gromov.ChartCover d k' V} (ΩV : Gromov.PositiveVolume W) :
    ∃ C' : ℝ, ∀ (m : Fin l → ℕ) (s : Gromov.Section H m),
      √(∫ y : V, s.pointwiseNorm y ^ 2 ∂ΩV.measure) ≤
        C' * (1 + ∑ a, (m a : ℝ)) ^ n * √(∫ x, s.pointwiseNorm x ^ 2 ∂ΩM.measure) := by
  obtain ⟨C, h⟩ := exists_integral_submanifold_sq_le_integral_sq ΩM H hV hemb ΩV
  refine ⟨√C, fun m s ↦ (Real.sqrt_le_sqrt (h m s)).trans_eq ?_⟩
  rw [Real.sqrt_mul' _ (integral_nonneg fun x ↦ sq_nonneg _), Real.sqrt_mul' _ (by positivity),
    pow_mul', Real.sqrt_sq (by positivity)]

end

end MathlibExtTest.AlgebraicGeometry.ArakelovL2Restriction
