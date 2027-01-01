/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.NonlocalChemotherapySensitivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum

/-! # Regression tests for the nonlocal chemotherapy sensitivity system -/

namespace DomainsTest.Biology.CancerGenomics.NonlocalChemotherapySensitivity

open MeasureTheory Set
open Domains.Biology.CancerGenomics.NonlocalChemotherapy

/-- Coefficient probes of the actual model structure. These simple coefficients are used to
check the differentiated terms, not to assume or check the full PDE hypotheses. -/
private noncomputable def probeModel (v : Space 1) : Model 1 where
  T := 1
  Mtol := 1
  Ω := Metric.ball 0 1
  K := fun _ _ ↦ 1
  V := fun a ↦ a • v
  F := fun p ↦ p ^ 2
  C := fun d p ↦ d ^ 2 + 3 * p ^ 2
  D := fun _ ↦ 1
  Γ := fun I d ↦ I * d + I ^ 2
  p₀ := 0
  d₀ := 0
  α := 0
  β := 0
  γ := 0

/-- At a point outside the sensing ball, the local variation is zero but the nonlocal variation
is not: the flux derivative there is the ball's positive volume times `v`. -/
theorem nonlocalFlux_not_frozen (v : Space 1) (hv : ‖v‖ = 1) :
    let M := probeModel v
    let ξ := M.Ω.indicator (fun _ ↦ (1 : ℝ))
    ξ ((2 : ℝ) • v) = 0 ∧ M.sensitivityFlux (fun _ ↦ 1) ξ ((2 : ℝ) • v) ≠ 0 := by
  dsimp only
  let Ω := Metric.ball (0 : Space 1) 1
  have hx : (2 : ℝ) • v ∉ Ω := by
    simp [Ω, Metric.mem_ball, dist_zero_right, norm_smul, hv]
  have hpos : 0 < volume.real Ω := by
    unfold Measure.real
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space 1) zero_lt_one).ne'
      (measure_ball_lt_top.ne)
  have hw : (probeModel v).nonlocalField (Ω.indicator (fun _ ↦ 1)) ((2 : ℝ) • v) =
      volume.real Ω := by
    unfold Model.nonlocalField
    change (∫ y in Ω, 1 * Ω.indicator (fun _ ↦ (1 : ℝ)) y) = _
    calc
      _ = ∫ _ in Ω, (1 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        change y ∈ Ω at hy
        simp only [Set.indicator_of_mem hy, one_mul]
      _ = _ := by simp
  have hd (a : ℝ) : deriv (probeModel v).V a = v := by
    have h := ((hasDerivAt_id' a).smul_const v).deriv
    simpa [probeModel] using h
  have hvv : v ≠ 0 := by intro h; simp [h] at hv
  change Ω.indicator (fun _ ↦ (1 : ℝ)) ((2 : ℝ) • v) = 0 ∧ _
  have hz : Ω.indicator (fun _ ↦ (1 : ℝ)) ((2 : ℝ) • v) = 0 := Set.indicator_of_notMem hx _
  refine ⟨hz, ?_⟩
  change (probeModel v).sensitivityFlux (fun _ ↦ 1)
    (Ω.indicator (fun _ ↦ 1)) ((2 : ℝ) • v) ≠ 0
  rw [Model.sensitivityFlux, hz, zero_smul, zero_add, hw, hd, one_smul]
  exact smul_ne_zero hpos.ne' hvv

/-- Distinct partial derivatives and signs in the two reaction terms, with nonzero directions. -/
theorem sensitivityReaction_and_supply_indices (v : Space 1) :
    (probeModel v).sensitivityReaction 1 2 3 5 = -32 ∧
      (probeModel v).sensitivitySupply 2 3 5 7 = 49 := by
  constructor
  · unfold Model.sensitivityReaction
    simp only [probeModel, deriv_const_add, deriv_add_const, deriv_const_mul_field]
    norm_num
  · unfold Model.sensitivitySupply
    simp only [probeModel]
    have h₁ : HasDerivAt (fun I : ℝ ↦ I * 3 + I ^ 2) 7 2 := by
      have ht := HasDerivAt.add ((hasDerivAt_id' (2 : ℝ)).mul_const 3) (hasDerivAt_pow 2 (2 : ℝ))
      norm_num at ht
      exact ht
    rw [h₁.deriv, deriv_add_const, deriv_const_mul_id]
    norm_num

/-- A zero direction has an actual weak response with both zero initial traces. -/
theorem zeroDirection_initialTraces (M : Model 1) :
    ∃ ξ η : ℝ → Space 1 → ℝ, M.IsSensitivityState 0 0 0 0 ξ η ∧
      ξ 0 =ᵐ[volume] 0 ∧ η 0 =ᵐ[volume] 0 := by
  have h := M.isSensitivityState_zero 0 0 0
  exact ⟨0, 0, h, h.initial_density, h.initial_drug⟩

/-- At the lower edge of the box a constant positive direction is feasible but a constant
negative direction is not. -/
theorem lowerBoundary_feasible_directions (v : Space 1) :
    (probeModel v).FeasibleRightDirection 0 (fun _ ↦ 1) ∧
      ¬ (probeModel v).FeasibleRightDirection 0 (fun _ ↦ -1) := by
  refine ⟨⟨1, one_pos, ?_⟩, (probeModel v).not_feasibleRightDirection_neg_one_at_zero one_pos⟩
  rw [one_smul, zero_add]
  exact ⟨aestronglyMeasurable_const, ae_of_all _ fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

end DomainsTest.Biology.CancerGenomics.NonlocalChemotherapySensitivity
