/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckState
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! State uniqueness at the final time and positivity under a discontinuous bounded control. -/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl
open WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted

private noncomputable def step (t : ℝ) (_i : Fin 3) : ℝ := if t < 1 / 2 then 0 else 1

private noncomputable def diffusion (_x : E 2) (w : Fin 3 → ℝ) (j : Fin 2) : ℝ :=
  1 + w j.succ ^ 2

private lemma wellPosed (P : Params) {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω)
    {f₀ : E 2 → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) :
    ∃ f, IsStateSolution P diffusion Ω 1 step f₀ f ∧
      ((∀ᵐ x ∂volume.restrict Ω, 0 ≤ f₀ x) →
        ∀ t ∈ Icc 0 1, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f t x) ∧
      ∀ g, IsStateSolution P diffusion Ω 1 step f₀ g →
        ∀ t ∈ Icc 0 1, g t =ᵐ[volume.restrict Ω] f t :=
  existsUnique_stateSolution P (σsq := diffusion) (U := step) (c := 1) (C := 1) (T := 1) hΩ
    (by norm_num) (fun j => by unfold diffusion; fun_prop) (by norm_num)
    (fun _ =>
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable)
    (fun t _ i => by unfold step; split <;> norm_num)
    (fun x _ t _ j => le_add_of_nonneg_right (sq_nonneg _)) hf₀

-- Uniqueness compares spatial equivalence classes at the endpoint, not just on the open cylinder.
example (P : Params) {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) {g : ℝ → E 2 → ℝ}
    (hg : IsStateSolution P diffusion Ω 1 step 0 g) : g 1 =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨f, _, _, huniq⟩ := wellPosed P hΩ (f₀ := 0) MemLp.zero
  have hzero : IsStateSolution P diffusion Ω 1 step 0 0 := by
    refine ⟨MemLp.zero, memCSobolev_zero 0 1 Ω, MemLp.zero, 0, fun _ => MemLp.zero,
      ae_of_all _ fun _ _ => isWeakDerivOn_zero Ω _, fun ψ _ t _ => ?_⟩
    simp
  have htime : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  exact (huniq g hg 1 htime).trans (huniq 0 hzero 1 htime).symm

-- No unit-mass hypothesis: nonnegative data produce a nonnegative state even at the jump time.
example (P : Params) {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ f, IsStateSolution P diffusion Ω 1 step (fun _ => 7) f ∧
      ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f (1 / 2) x := by
  have hμ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.1.measure_lt_top.ne
  obtain ⟨f, hf, hpos, _⟩ := wellPosed P hΩ (memLp_const (7 : ℝ))
  exact ⟨f, hf, hpos (ae_of_all _ fun _ => by norm_num) (1 / 2) (by constructor <;> norm_num)⟩

-- The domain predicate permits the empty set, with no restriction on the initial function.
example (P : Params) (f₀ : E 2 → ℝ) :
    ∃ f, IsStateSolution P diffusion ∅ 1 step f₀ f := by
  have hΩ : IsBoundedLipschitzDomain (∅ : Set (E 2)) := by simp [IsBoundedLipschitzDomain]
  have h₀ : MemLp f₀ 2 (volume.restrict (∅ : Set (E 2))) := by simp [MemLp]
  obtain ⟨f, hf, _, _⟩ := wellPosed P hΩ h₀
  exact ⟨f, hf⟩
