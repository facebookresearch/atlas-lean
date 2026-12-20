/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.IntegralCurveLimitSets

/-!
# Tests for the forward and backward limit sets of an integral curve

* Limit sets are closed in `U`, by their description as ω-limit sets.
* When the maximal domain is bounded above, as when the integral curve blows up or leaves `U` in
  finite time, the forward limit set is empty; likewise backward.
* For the zero field on `ℝ²` every point is an equilibrium, and its forward and backward limit sets
  are the point itself.
-/

namespace MathlibExtTest.Dynamics.IntegralCurveLimitSets

open Set Filter TopologicalSpace MathlibExt.Dynamics
open scoped Manifold Topology

-- Limit sets are closed in `U`.
example {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : U) :
    IsClosed (forwardLimitSet U f x) ∧ IsClosed (backwardLimitSet U f x) := by
  rw [forwardLimitSet_eq_omegaLimit, backwardLimitSet_eq_omegaLimit]
  exact ⟨isClosed_omegaLimit _ _ _, isClosed_omegaLimit _ _ _⟩

-- A maximal domain bounded above leaves no forward limit points.
example {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : U)
    (h : BddAbove (maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) x)) :
    forwardLimitSet U f x = ∅ := by
  refine eq_empty_of_forall_notMem fun y ⟨t, ht, htop, _⟩ => ?_
  obtain ⟨B, hB⟩ := h
  obtain ⟨j, hj⟩ := (htop.eventually_gt_atTop B).exists
  exact absurd (hB (ht j)) (not_le.mpr hj)

-- A maximal domain bounded below leaves no backward limit points.
example {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : U)
    (h : BddBelow (maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun p : U ↦ (f p : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p)) x)) :
    backwardLimitSet U f x = ∅ := by
  refine eq_empty_of_forall_notMem fun y ⟨t, ht, hbot, _⟩ => ?_
  obtain ⟨B, hB⟩ := h
  obtain ⟨j, hj⟩ := (hbot.eventually_lt_atBot B).exists
  exact absurd (hB (ht j)) (not_le.mpr hj)

/-! The zero field on `ℝ²` -/

-- For the zero field on `ℝ²`, the maximal domain at `x` is all of `ℝ` and the flow stays at `x`.
private theorem zero_field (x : (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) :
    maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (fun p : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↦
        ((0 : EuclideanSpace ℝ (Fin 2)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)) x =
        univ ∧
      ∀ t, maximalMFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (fun p : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↦
          ((0 : EuclideanSpace ℝ (Fin 2)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p))
        (t, x) = x := by
  have hγ := (isMIntegralCurve_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (v := fun p : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↦
      ((0 : EuclideanSpace ℝ (Fin 2)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p))
    (x := x) rfl).isMIntegralCurveOn univ
  have hv : CMDiff 1 (fun p : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↦
      (⟨p, (0 : EuclideanSpace ℝ (Fin 2))⟩ :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
  refine ⟨eq_univ_of_univ_subset (subset_maximalMIntegralCurveDomain isOpen_univ ordConnected_univ
    (mem_univ 0) rfl hγ), fun t => ?_⟩
  exact eqOn_maximalMIntegralCurve hv isOpen_univ ordConnected_univ (mem_univ 0) rfl hγ
    (mem_univ t)

-- An equilibrium of the zero field is its own forward limit set.
example (x : (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) :
    forwardLimitSet ⊤ (fun _ => 0) x = {x} := by
  obtain ⟨hdom, hflow⟩ := zero_field x
  ext y
  constructor
  · rintro ⟨t, -, -, hlim⟩
    simp only [hflow] at hlim
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  · rintro rfl
    refine ⟨fun j => j, fun j => hdom ▸ mem_univ _, tendsto_natCast_atTop_atTop, ?_⟩
    simp only [hflow]
    exact tendsto_const_nhds

-- An equilibrium of the zero field is its own backward limit set.
example (x : (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) :
    backwardLimitSet ⊤ (fun _ => 0) x = {x} := by
  obtain ⟨hdom, hflow⟩ := zero_field x
  ext y
  constructor
  · rintro ⟨t, -, -, hlim⟩
    simp only [hflow] at hlim
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  · rintro rfl
    refine ⟨fun j => -(j : ℝ), fun j => hdom ▸ mem_univ _,
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop, ?_⟩
    simp only [hflow]
    exact tendsto_const_nhds

end MathlibExtTest.Dynamics.IntegralCurveLimitSets
