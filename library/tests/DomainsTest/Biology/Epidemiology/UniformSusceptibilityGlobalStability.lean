/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.UniformSusceptibilityGlobalStability
import Mathlib.Tactic.NormNum

/-! # Tests for the global threshold with uniform susceptibility -/

open Filter Set Topology
open WantedExt.Biology.UniformSusceptibilityGlobalStabilityWanted

private noncomputable def model (b : ℝ) : Params Unit where
  recruit := 1
  deathS := 1
  death := fun _ => 1
  beta := fun _ => b
  p := fun _ => 1
  M := 1

private theorem model_admissible {b : ℝ} (hb : 0 < b) : (model b).Admissible where
  recruit_pos := one_pos
  deathS_pos := one_pos
  death_pos := fun _ => one_pos
  beta_nonneg := fun _ => hb.le
  beta_pos := ⟨(), hb⟩
  p_nonneg := fun _ => zero_le_one
  p_sum := by simp [model]
  column_sum := by intro j; cases j; simp [model]
  nonsingularMMatrix := by
    change (1 : Matrix Unit Unit ℝ).IsNonsingularMMatrix
    simpa using Matrix.isNonsingularMMatrix_smul_one (ι := Unit) (c := 1) one_pos
  reachable := fun j => ⟨j, one_pos, Relation.ReflTransGen.refl⟩

private theorem model_R0 (b : ℝ) : (model b).R0 = b := by
  simp [model, Params.R0, dotProduct]

private def boundary : ℝ × (Unit → ℝ) := (0, fun _ => 1)

private theorem boundary_nonnegative : Nonnegative boundary := ⟨le_rfl, fun _ => zero_le_one⟩

example : 0 < (model (1 / 2)).R0 :=
  (sharp_global_threshold (model (1 / 2)) (model_admissible (by norm_num))).1

example : ∃ z : ℝ → ℝ × (Unit → ℝ), z 0 = boundary ∧
    IsIntegralCurveOn z (fun _ => (model 1).field) (Ici 0) ∧ ∀ t ≥ 0, Nonnegative (z t) :=
  (sharp_global_threshold (model 1) (model_admissible one_pos)).2.1 boundary boundary_nonnegative

example {z : ℝ → ℝ × (Unit → ℝ)} (hz : IsIntegralCurveOn z
    (fun _ => (model (1 / 2)).field) (Ici 0)) (hn : Nonnegative (z 0)) :
    Tendsto z atTop (𝓝 ((1 : ℝ), (0 : Unit → ℝ))) := by
  have hR : (model (1 / 2)).R0 ≤ 1 := by rw [model_R0]; norm_num
  have hs := (sharp_global_threshold (model (1 / 2)) (model_admissible (by norm_num))).2.2.1 hR
  simpa [Params.diseaseFree, model] using hs.2.2 z hz hn hn

private theorem critical :
    (model 1).field (model 1).diseaseFree = 0 ∧
      GloballyStable (model 1) {z | Nonnegative z} (model 1).diseaseFree :=
  (sharp_global_threshold (model 1) (model_admissible one_pos)).2.2.1
    (by rw [model_R0])

example : (model 1).field (model 1).diseaseFree = 0 := critical.1

example (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ → ℝ × (Unit → ℝ),
      IsIntegralCurveOn z (fun _ => (model 1).field) (Ici 0) → Nonnegative (z 0) →
      dist (z 0) (model 1).diseaseFree < δ → ∀ t ≥ 0, dist (z t) (model 1).diseaseFree < ε :=
  critical.2.1 ε hε

example {z : ℝ → ℝ × (Unit → ℝ)} (h₀ : z 0 = boundary)
    (hz : IsIntegralCurveOn z (fun _ => (model 1).field) (Ici 0)) :
    Tendsto z atTop (𝓝 ((1 : ℝ), (0 : Unit → ℝ))) := by
  have hn : Nonnegative (z 0) := h₀ ▸ boundary_nonnegative
  simpa [Params.diseaseFree, model] using critical.2.2 z hz hn hn

private noncomputable def endemicState : ℝ × (Unit → ℝ) := (1 / 2, fun _ => 1 / 2)

private theorem endemicState_field : (model 2).field endemicState = 0 := by
  apply Prod.ext
  · norm_num [Params.field, Params.force, model, endemicState, dotProduct]
  · funext i
    cases i
    norm_num [Params.field, Params.force, model, endemicState, dotProduct]

private theorem supercritical :
    (0 < endemicState.1 ∧ ∀ i, 0 < endemicState.2 i) ∧ (model 2).field endemicState = 0 ∧
      (∀ e' : ℝ × (Unit → ℝ), Nonnegative e' → (∃ i, 0 < e'.2 i) →
        (model 2).field e' = 0 → e' = endemicState) ∧
      GloballyStable (model 2) {z | Nonnegative z ∧ (model 2).CanTransmit z} endemicState := by
  obtain ⟨e, hpos, heq, hu, hs⟩ :=
    (sharp_global_threshold (model 2) (model_admissible (by norm_num))).2.2.2
      (by rw [model_R0]; norm_num)
  have he : endemicState = e := hu endemicState
    ⟨by norm_num [endemicState], fun _ => by norm_num [endemicState]⟩
    ⟨(), by norm_num [endemicState]⟩ endemicState_field
  rw [he]
  exact ⟨hpos, heq, hu, hs⟩

example {e' : ℝ × (Unit → ℝ)} (hn : Nonnegative e') (hi : 0 < e'.2 ())
    (he : (model 2).field e' = 0) : e' = endemicState :=
  supercritical.2.2.1 e' hn ⟨(), hi⟩ he

example (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ → ℝ × (Unit → ℝ),
      IsIntegralCurveOn z (fun _ => (model 2).field) (Ici 0) → Nonnegative (z 0) →
      dist (z 0) endemicState < δ → ∀ t ≥ 0, dist (z t) endemicState < ε :=
  supercritical.2.2.2.1 ε hε

example {z : ℝ → ℝ × (Unit → ℝ)} (h₀ : z 0 = boundary)
    (hz : IsIntegralCurveOn z (fun _ => (model 2).field) (Ici 0)) :
    Tendsto z atTop (𝓝 endemicState) := by
  have hn : Nonnegative (z 0) := h₀ ▸ boundary_nonnegative
  have ht : (model 2).CanTransmit (z 0) := by
    rw [h₀]
    exact ⟨(), (), one_pos, Relation.ReflTransGen.refl, by norm_num [model]⟩
  exact supercritical.2.2.2.2 z hz hn ⟨hn, ht⟩

-- A populated latent class with zero transmission may enter the basin through a transfer.
example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (P : Params ι)
    (hP : P.Admissible) (hR : 1 < P.R0) :
    ∃ e, P.field e = 0 ∧ ∀ (j k : ι), P.M k j < 0 → j ≠ k → 0 < P.beta k →
      ∀ z : ℝ → ℝ × (ι → ℝ), IsIntegralCurveOn z (fun _ => P.field) (Ici 0) →
        Nonnegative (z 0) → P.force (z 0).2 = 0 → 0 < (z 0).2 j → Tendsto z atTop (𝓝 e) := by
  obtain ⟨e, _, he, _, hs⟩ := (sharp_global_threshold P hP).2.2.2 hR
  refine ⟨e, he, ?_⟩
  intro j k hm hjk hb z hz hn _ hj
  exact hs.2 z hz hn ⟨hn, j, k, hj, Relation.ReflTransGen.single ⟨hjk, hm⟩, hb⟩
