/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079ExistsWanderingComponentRankZeroHolds
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Tests for the rank-zero wandering component of a polynomial automorphism of `ℂ²`

The examples derive consequences of the theorem: a wandering component exists, limits of
subsequences of iterates on it are constant, and the iterates shrink a closed ball of positive
radius. Two more examples show that the definition of a wandering component excludes the identity
map, whose set of bounded forward orbits is the whole plane.
-/

open Filter Topology
open MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079Wanted

namespace MathlibExtTest.Dynamics.HenonWanderingStableComponentAMR52Problem0079ExistsWanderingComponentRankZeroHolds

-- Some polynomial automorphism has a wandering component.
example : ∃ f U, IsPolynomialAutomorphism f ∧ IsWanderingComponent f U := by
  obtain ⟨f, U, hf, hU, -⟩ := existsWanderingComponentRankZero_holds
  exact ⟨f, U, hf, hU⟩

-- Every pointwise limit of a subsequence of the iterates is constant on the component.
example : ∃ f U, IsPolynomialAutomorphism f ∧ IsWanderingComponent f U ∧
    ∀ (φ : ℕ → ℕ) (g : (Fin 2 → ℂ) → Fin 2 → ℂ), StrictMono φ →
      (∀ x ∈ U, Tendsto (fun n => f^[φ n] x) atTop (𝓝 (g x))) →
        ∀ x ∈ U, ∀ y ∈ U, g x = g y := by
  obtain ⟨f, U, hf, hU, h⟩ := existsWanderingComponentRankZero_holds
  refine ⟨f, U, hf, hU, fun φ g hφ hg x hx y hy => ?_⟩
  have h1 := (h {x, y} (Set.pair_subset hx hy) (Set.toFinite _).isCompact).comp hφ.tendsto_atTop
  have h2 : Tendsto (fun n => dist (f^[φ n] x) (f^[φ n] y)) atTop (𝓝 0) := by
    refine h1.congr fun n => ?_
    rw [Function.comp_apply, Set.image_pair, Metric.diam_pair]
  exact dist_eq_zero.1 (tendsto_nhds_unique ((hg x hx).dist (hg y hy)) h2)

-- The iterates shrink a closed ball of positive radius to diameter zero.
example : ∃ f x, ∃ r > 0, IsPolynomialAutomorphism f ∧
    Metric.closedBall x r ⊆ boundedForwardOrbitSet f ∧
      Tendsto (fun n => Metric.diam (f^[n] '' Metric.closedBall x r)) atTop (𝓝 0) := by
  obtain ⟨f, U, hf, ⟨⟨x, hx, rfl⟩, -⟩, h⟩ := existsWanderingComponentRankZero_holds
  have hU : IsOpen (connectedComponentIn (interior (boundedForwardOrbitSet f)) x) :=
    isOpen_interior.connectedComponentIn
  obtain ⟨r, hr, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (mem_connectedComponentIn hx))
  exact ⟨f, x, r, hr, hf, (hball.trans (connectedComponentIn_subset _ _)).trans interior_subset,
    h _ hball (isCompact_closedBall x r)⟩

-- Every point has a bounded forward orbit under the identity.
example : boundedForwardOrbitSet id = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  change Bornology.IsBounded (Set.range fun n : ℕ => id^[n] x)
  simp only [Function.iterate_id, id_eq, Set.range_const]
  exact Bornology.isBounded_singleton

-- The identity has no wandering component, so the disjointness condition matters.
example (U : Set (Fin 2 → ℂ)) : ¬ IsWanderingComponent id U := by
  rintro ⟨⟨x, hx, rfl⟩, h⟩
  have h1 := h 0 1 zero_ne_one
  simp only [Function.iterate_id, Set.image_id] at h1
  exact Set.disjoint_left.1 h1 (mem_connectedComponentIn hx) (mem_connectedComponentIn hx)

end MathlibExtTest.Dynamics.HenonWanderingStableComponentAMR52Problem0079ExistsWanderingComponentRankZeroHolds
