/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RosenzweigMacArthurLimitCycle
import Mathlib.Tactic.NormNum

/-!
# Tests for the enriched Rosenzweig–MacArthur model

For `m = 2` and `a = D₀ = γ = y = 1`, the enrichment threshold is `K = 3`.
-/

namespace DomainsTest.Biology.Ecology.RosenzweigMacArthurLimitCycle

open Domains.Biology.Ecology.RosenzweigMacArthur (Params)
open WantedExt.Biology.Ecology.RosenzweigMacArthurWanted.Params (unique_limit_cycle)
open Filter Topology Metric Set

private noncomputable def model (K : ℝ) (hK : 0 < K) : Params where
  γ := 1
  K := K
  m := 2
  a := 1
  y := 1
  D₀ := 1
  γ_pos := one_pos
  K_pos := hK
  m_pos := two_pos
  a_pos := one_pos
  y_pos := one_pos
  D₀_pos := one_pos

private noncomputable def enriched := model 5 (by norm_num)

private theorem supercritical : enriched.a + 2 * enriched.lam < enriched.K := by
  norm_num [enriched, model, Domains.Biology.Ecology.RosenzweigMacArthur.Params.lam]

example : let p := model 3 (by norm_num); ¬ p.a + 2 * p.lam < p.K := by
  norm_num [model, Domains.Biology.Ecology.RosenzweigMacArthur.Params.lam]

-- Perturbations arbitrarily close to the concrete positive equilibrium escape a fixed ball.
example : ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℝ → ℝ × ℝ, enriched.IsSolution z ∧
    0 < (z 0).1 ∧ 0 < (z 0).2 ∧ dist (z 0) (1, 4 / 5) < δ ∧
      ∃ t ≥ (0 : ℝ), ε ≤ dist (z t) (1, 4 / 5) := by
  have he : enriched.coexistenceEq = (1, 4 / 5) := by
    norm_num [enriched, model, Domains.Biology.Ecology.RosenzweigMacArthur.Params.coexistenceEq,
      Domains.Biology.Ecology.RosenzweigMacArthur.Params.lam]
  rw [← he]
  exact (unique_limit_cycle enriched (by norm_num [enriched, model]) supercritical).2.2.1

private def periodicOrbit (O : Set (ℝ × ℝ)) : Prop :=
  ∃ (c : ℝ → ℝ × ℝ) (T : ℝ), O = c '' Ici 0 ∧ 0 < T ∧ enriched.IsSolution c ∧
    0 < (c 0).1 ∧ 0 < (c 0).2 ∧ (∀ t ≥ (0 : ℝ), c (t + T) = c t) ∧
      ∃ t ≥ (0 : ℝ), c t ≠ c 0

-- Uniqueness is of the forward image, not the parametrization or the chosen period.
example : ∃! O, periodicOrbit O := by
  obtain ⟨_, _, _, c, T, hT, hc, hs, hx, hp, hn, hu, _⟩ :=
    unique_limit_cycle enriched (by norm_num [enriched, model]) supercritical
  refine ⟨c '' Ici 0, ⟨c, T, rfl, hT, hc, hs, hx, hp, hn⟩, ?_⟩
  rintro O ⟨w, U, rfl, hU, hw, hS, hX, hper, hne⟩
  exact hu w U hU hw hS hX hper hne

-- The attraction conclusion refers to the same periodic orbit used for existence.
example : ∃ O, periodicOrbit O ∧ ∃ δ > (0 : ℝ), ∀ z : ℝ → ℝ × ℝ, enriched.IsSolution z →
    0 < (z 0).1 → 0 < (z 0).2 → infDist (z 0) O < δ →
      Tendsto (fun t => infDist (z t) O) atTop (𝓝 0) := by
  obtain ⟨_, _, _, c, T, hT, hc, hs, hx, hp, hn, _, hδ⟩ :=
    unique_limit_cycle enriched (by norm_num [enriched, model]) supercritical
  exact ⟨_, ⟨c, T, rfl, hT, hc, hs, hx, hp, hn⟩, hδ⟩

end DomainsTest.Biology.Ecology.RosenzweigMacArthurLimitCycle
