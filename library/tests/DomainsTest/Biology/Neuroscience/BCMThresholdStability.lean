/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.BCMThresholdStability

/-!
# Tests for the dynamic BCM stability boundary

The probabilities are `1/4` and `3/4`, the activity scale and weight time are both `2`, and
the threshold time is below, at or above `1`.
-/

open Biology.Neuroscience.BCM MathlibExt.Analysis.ODE Matrix
open WantedExt.Biology.BCMRuleWanted

local notation "atTime" t:arg => threshold_timescale_stability (1 / 4) (3 / 4) 2 2 t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example :
    let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x =>
      ![1 / 4 * modification (x 0) (x 2) / 2, 3 / 4 * modification (x 1) (x 2) / 2,
        (-x 2 + (1 / 4 * x 0 ^ 2 + 3 / 4 * x 1 ^ 2) / 2) / (1 / 2)]
    let J : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -1; 0, -3, 0; 4, 0, -2]
    F ![8, 0, 8] = 0 ∧ HasFDerivAt F J.toLin'.toContinuousLinearMap ![8, 0, 8] ∧
      J.IsHurwitz ∧ IsLyapunovStable F ![8, 0, 8] := by
  intro F J
  obtain ⟨_, _, he, hd, _, _, _, _, _, hcrit, _, hlocal, _⟩ := atTime (1 / 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold F
    norm_num at he ⊢
    exact he
  · unfold F J
    norm_num at hd ⊢
    exact hd
  · have h := hcrit.mpr (by norm_num)
    unfold J
    norm_num at h ⊢
    exact h
  · have h := (hlocal (by norm_num)).1
    unfold F
    norm_num at h ⊢
    exact h

example (z : ℂ) :
    let J : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -1; 0, -3, 0; 2, 0, -1]
    ¬ J.IsHurwitz ∧ (z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
      z = -3 ∨ z = Complex.I ∨ z = -Complex.I) := by
  intro J
  obtain ⟨_, _, _, _, _, _, _, _, hspec, hcrit, _, _, heq, _⟩ := atTime 1
  have h := (hspec z).trans (or_congr_right (heq (by norm_num) z))
  unfold J
  norm_num at h hcrit ⊢
  exact ⟨hcrit, h⟩

example :
    let J : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -1; 0, -3, 0; 1, 0, -(1 / 2)]
    ∃ z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), 0 < z.re := by
  intro J
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := atTime 2
  have h := hpos (by norm_num)
  unfold J
  norm_num at h ⊢
  exact h

#print axioms Biology.Neuroscience.BCM.threshold_timescale_stability
