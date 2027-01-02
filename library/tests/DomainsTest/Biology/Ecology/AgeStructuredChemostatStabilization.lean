/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AgeStructuredChemostatStabilization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the age-structured chemostat

Check the correction on both sides of the target and forward convergence from a
nonequilibrium state with positive mortality and coupling.
-/

namespace DomainsTest.Biology.Ecology.AgeStructuredChemostatStabilization

open Filter Set
open scoped Topology

open WantedExt.Biology.AgeStructuredChemostatStabilizationWanted
  (closedLoopField feedback global_feedback_stabilization stateSpace)

example : feedback id 1 2 2 2 0 ![2, 3, 1] = 3 / 2 := by
  norm_num [feedback, Real.rpow_one]

example : feedback id 1 2 2 2 0 ![2, 3, 4] = 2 := by
  norm_num [feedback, Real.rpow_one]

private noncomputable def growth (s : ℝ) : ℝ := 4 * s / (1 + s)

private noncomputable def birthWeight (a : ℝ) : ℝ := (1 / 2 + a) * Real.exp (-a)

private noncomputable def feedWeight (a : ℝ) : ℝ := Real.exp (-a)

private lemma growth_pos (s : ℝ) (hs : 0 < s) : 0 < growth s := by
  unfold growth
  positivity

private lemma growth_bounded : Bornology.IsBounded (growth '' Ici 0) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 4)).isBounded.subset ?_
  rintro _ ⟨s, hs, rfl⟩
  change 0 ≤ s at hs
  constructor
  · unfold growth
    positivity
  · unfold growth
    exact (div_le_iff₀ (by positivity)).2 (by linarith)

private lemma birth_bounded : Bornology.IsBounded (birthWeight '' Ici 0) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset ?_
  rintro _ ⟨a, ha, rfl⟩
  change 0 ≤ a at ha
  constructor
  · unfold birthWeight
    positivity
  · rw [birthWeight, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith [Real.add_one_le_exp a])

private lemma feed_bounded : Bornology.IsBounded (feedWeight '' Ici 0) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset ?_
  rintro _ ⟨a, ha, rfl⟩
  change 0 ≤ a at ha
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 ha)⟩

set_option maxHeartbeats 800000 in
-- Specialize the stability theorem to saturating growth and exponentially decaying age weights.
example : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![1, 1, 1 / 2] ∧
    IsIntegralCurveOn x
      (fun _ ↦ closedLoopField growth (1 / 2) 1 1 1 2 1 (1 / 2) 1 1 (1 / 2)) (Ici 0) ∧
    (∀ t ∈ Ici 0, x t ∈ stateSpace 2) ∧
    Tendsto x atTop (𝓝 ![1 / 2, 1 / 2, 1]) := by
  have hsm : ContDiffOn ℝ 1 growth (Ici 0) := by
    unfold growth
    apply (contDiffOn_const.mul contDiff_id.contDiffOn).div
      (contDiffOn_const.add contDiff_id.contDiffOn)
    intro s hs
    change 0 ≤ s at hs
    change 1 + s ≠ 0
    exact (add_pos_of_pos_of_nonneg zero_lt_one hs).ne'
  have hfeed : ContDiff ℝ 1 feedWeight := by unfold feedWeight; fun_prop
  have hbirth : ContDiff ℝ 1 birthWeight := by unfold birthWeight; fun_prop
  have hg (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) : growth 1 / growth s = (1 + s) / (2 * s) := by
    have hp : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    have hn : 1 + s ≠ 0 := by positivity
    norm_num [growth]
    field_simp [hp.ne', hn]
    ring
  obtain ⟨_, _, _, _, _, _, hex, _, _, hatt, _, _⟩ :=
    global_feedback_stabilization growth (fun _ ↦ 0) birthWeight feedWeight
      (1 / 2) 1 1 1 2 1 (1 / 2) (1 / 2) 1 (1 / 2) 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      growth_bounded hsm (by norm_num [growth]) growth_pos
      (by
        apply (Bornology.isBounded_singleton (x := (0 : ℝ))).subset
        rintro _ ⟨_, _, rfl⟩
        exact mem_singleton 0)
      contDiffOn_const (fun _ _ ↦ le_rfl)
      birth_bounded hbirth.contDiffOn (by
        intro a ha
        change 0 ≤ a at ha
        unfold birthWeight
        positivity)
      feed_bounded hfeed.contDiffOn (fun _ _ ↦ (Real.exp_pos _).le)
      (fun _ _ ↦ zero_le_one) (by simp [feedWeight]) (by simp [birthWeight])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [growth]) (by norm_num [growth]) (by norm_num [growth])
      (by norm_num [growth]) one_lt_two (by
        intro s hs
        rw [hg s hs]
        let z := (1 + s) / (2 * s) - 1
        have hs₁ : 1 ≤ s := hs.1
        have hden : 0 < 2 * s := by linarith
        have hz₁ : -(1 / 2) ≤ z := by
          have h := (le_div_iff₀ hden).2 (show (1 / 2) * (2 * s) ≤ 1 + s by linarith)
          dsimp only [z]
          linarith
        have hz₂ : z ≤ 0 := by
          have h := (div_le_iff₀ hden).2 (show 1 + s ≤ 1 * (2 * s) by linarith)
          dsimp only [z]
          linarith
        change (1 - 1 / 2 * (1 + 1) / 2) * z +
          (1 + 1 / 2) * (1 / 2)^2 * 2 * (1 + 1)^2 / (4 * 1) * z^2 <
          1 * (1 - 1 / (4 * (1 + 1 / 2) * 2))
        norm_num
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hz₂ (by linarith : 0 ≤ z + 1 / 2)])
      1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hx₀ : ![(1 : ℝ), 1, 1 / 2] ∈ stateSpace 2 := by norm_num [stateSpace]
  obtain ⟨x, hx0, hx, hstay, -⟩ := hex _ hx₀
  refine ⟨x, hx0, hx, hstay, hatt x hx ?_⟩
  rwa [hx0]

end DomainsTest.Biology.Ecology.AgeStructuredChemostatStabilization
