/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Compact groups are amenable

The bounded continuous real functions on a compact topological group admit a normalized, positive
and left-invariant linear functional. Only continuous functions are averaged. The means of
`MetaMathlibExt.LeftInvariantMean` are defined on all bounded functions instead.

## Main results

* `MetaMathlibExt.exists_leftInvariantMean_boundedContinuousFunction_of_compactSpace`: compact
  groups are amenable.

## References

* [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)* (Chapter 1,
  Theorem 1.1.6)][bekka2008kazhdan]
-/

open BoundedContinuousFunction MeasureTheory

namespace MetaMathlibExt

/-- **Compact groups are amenable.** Let $G$ be a compact topological group, which need not be
Hausdorff. There is a positive real linear functional $m$ on the bounded continuous real functions
on $G$ such that $m(1) = 1$ and $m(x \mapsto f(g^{-1}x)) = m(f)$ for every $g \in G$ and every such
function $f$.

Source: [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)* (Chapter 1,
Theorem 1.1.6)][bekka2008kazhdan], for compact Hausdorff groups. -/
public theorem exists_leftInvariantMean_boundedContinuousFunction_of_compactSpace (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    ∃ m : (G →ᵇ ℝ) →ₚ[ℝ] ℝ, m 1 = 1 ∧
      ∀ (g : G) (f : G →ᵇ ℝ), m (f.compContinuous (.mulLeft g⁻¹)) = m f := by
  borelize G
  obtain ⟨μ, _, _⟩ : ∃ μ : Measure G, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ :=
    let K : TopologicalSpace.PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    ⟨Measure.haarMeasure K, Measure.isHaarMeasure_haarMeasure K, ⟨Measure.haarMeasure_self⟩⟩
  let I : (G →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f h ↦ integral_add (f.integrable μ) (h.integrable μ)
      map_smul' := fun c f ↦ integral_const_mul c f }
  refine ⟨.mk₀ I fun f hf ↦ integral_nonneg hf, ?_, fun g f ↦ integral_mul_left_eq_self f g⁻¹⟩
  change ∫ _, (1 : ℝ) ∂μ = 1
  simp

end MetaMathlibExt
