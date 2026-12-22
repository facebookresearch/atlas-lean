/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.BoundaryHardySpace

set_option autoImplicit false

/-!
Tests for `MetaMathlibExt.boundaryHardySpace`. The class of a square-integrable trace of a
function holomorphic on `U` and continuous on its closure lies in the space, and the space is
closed and complete. When `U` is bounded and its boundary has finite surface measure, as for the
bounded domains with smooth boundary of the source, every such trace is square-integrable, since
the function is bounded on the compact boundary. The inner product of two elements is the integral
the docstring names, and the empty set, whose boundary is empty, gives the whole (zero) space.
-/

open MeasureTheory
open scoped ComplexConjugate

namespace MetaMathlibExtTest.BoundaryHardySpace

open MetaMathlibExt

variable {n : ℕ}

/-- The surface measure of the boundary of `U`, as in `boundaryHardySpace`. -/
private noncomputable abbrev σ (U : Set (EuclideanSpace ℂ (Fin n))) :
    Measure (EuclideanSpace ℂ (Fin n)) :=
  (Manifold.normalizedHausdorffMeasure (2 * n - 1) (EuclideanSpace ℂ (Fin n))).restrict
    (frontier U)

/-- A square-integrable trace of a function holomorphic on `U` and continuous on its closure. -/
example (U : Set (EuclideanSpace ℂ (Fin n))) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (hd : DifferentiableOn ℂ f U) (hc : ContinuousOn f (closure U)) (hf : MemLp f 2 (σ U)) :
    hf.toLp f ∈ boundaryHardySpace U :=
  Submodule.le_topologicalClosure _ ⟨f, hd, hc, hf.coeFn_toLp⟩

/-- The space is closed in `L²(∂U, σ)`. -/
example (U : Set (EuclideanSpace ℂ (Fin n))) : IsClosed (SetLike.coe (boundaryHardySpace U)) :=
  Submodule.isClosed_topologicalClosure _

/-- The space is complete, a Hilbert space. -/
example (U : Set (EuclideanSpace ℂ (Fin n))) : CompleteSpace (boundaryHardySpace U) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- For a bounded `U` whose boundary has finite surface measure, the trace of every function
holomorphic on `U` and continuous on its closure is square-integrable, and its class lies in the
space. -/
example (U : Set (EuclideanSpace ℂ (Fin n))) (hU : Bornology.IsBounded U)
    [IsFiniteMeasure (σ U)] (f : EuclideanSpace ℂ (Fin n) → ℂ) (hd : DifferentiableOn ℂ f U)
    (hc : ContinuousOn f (closure U)) :
    ∃ hf : MemLp f 2 (σ U), hf.toLp f ∈ boundaryHardySpace U := by
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hU.closure.subset frontier_subset_closure)
  have hcf : ContinuousOn f (frontier U) := hc.mono frontier_subset_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcf
  have hf : MemLp f 2 (σ U) :=
    MemLp.of_bound (hcf.aestronglyMeasurable isClosed_frontier.measurableSet) C
      (ae_restrict_of_forall_mem isClosed_frontier.measurableSet hC)
  exact ⟨hf, Submodule.le_topologicalClosure _ ⟨f, hd, hc, hf.coeFn_toLp⟩⟩

/-- The inner product: the source's `⟨f, g⟩ = ∫ f ζ * conj (g ζ) dσ(ζ)` is Mathlib's `⟪g, f⟫`. -/
example (U : Set (EuclideanSpace ℂ (Fin n))) (f g : boundaryHardySpace U) :
    inner ℂ g f = ∫ ζ, (f : Lp ℂ 2 (σ U)) ζ * conj ((g : Lp ℂ 2 (σ U)) ζ) ∂(σ U) := by
  simp only [Submodule.coe_inner, L2.inner_def, RCLike.inner_apply]

/-- The empty set has empty boundary, so `L²(∂∅, σ)` is zero and the space is all of it. -/
example : boundaryHardySpace (∅ : Set (EuclideanSpace ℂ (Fin n))) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.le_topologicalClosure _
    ⟨0, differentiableOn_empty, continuousOn_const,
      ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun _ hx => by
        simp only [frontier_empty, Set.mem_empty_iff_false] at hx⟩

end MetaMathlibExtTest.BoundaryHardySpace
