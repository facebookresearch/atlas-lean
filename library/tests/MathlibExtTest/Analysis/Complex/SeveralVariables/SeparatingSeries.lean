/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.SeparatingSeries
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.OrderClosed

open Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.SeveralComplexVariablesShared MathlibExt.SeveralComplexVariables

variable {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsPseudoconvexDomain n U) (hU_ne : U ≠ Set.univ)
  (K : ℕ → Set (Fin n → ℂ)) (hne : ∀ j ≥ 1, (K j).Nonempty) (hc : ∀ j ≥ 1, IsCompact (K j))
  (hsub : ∀ j ≥ 1, K j ⊆ U)
  (hhull : ∀ j ≥ 1, {z ∈ U | ∀ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h U →
    ‖h z‖ ≤ sSup ((fun w ↦ ‖h w‖) '' K j)} = K j)
  (hnest : ∀ j ≥ 1, K j ⊂ K (j + 1)) (hex : ∀ L ⊆ U, IsCompact L → ∃ j ≥ 1, L ⊆ K j)
  (p : ℕ → Fin n → ℂ) (hp₁ : p 1 ∈ K 1) (hp : ∀ j ≥ 2, p j ∈ K j \ K (j - 1))
  (q : Fin n → ℂ) (hq : q ∈ frontier U) (hpq : Tendsto p atTop (𝓝 q))

include hU hU_ne hne hc hsub hhull hnest hex hp₁ hp hq hpq

-- The first separator is small on K₁, but its norm at p₂ must be at least 2 + ‖1‖.
example : ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧
    supNormOn g (K 1) ≤ (2⁻¹ : ℝ≥0∞) ^ 2 ∧ 3 ≤ ‖g (p 2)‖ := by
  obtain ⟨f, hf, h₁, hs, -⟩ := exists_separating_series_of_hull_exhaustion hU hU_ne K hne hc
    hsub hhull hnest hex p hp₁ hp q hq hpq
  obtain ⟨hsmall, hlarge⟩ := hs 2 le_rfl
  refine ⟨f 2, hf 2 (by decide), hsmall, ?_⟩
  norm_num [show Finset.Ico 1 2 = {1} from Nat.Ico_succ_singleton 1, h₁] at hlarge
  exact hlarge

-- The holomorphic limit has no continuous boundary value along U at q.
example : ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F U ∧ ¬ ContinuousWithinAt F U q := by
  obtain ⟨_, _, _, _, F, hF, _, _, hdiv⟩ := exists_separating_series_of_hull_exhaustion
    hU hU_ne K hne hc hsub hhull hnest hex p hp₁ hp q hq hpq
  refine ⟨F, hF, fun hcont ↦ ?_⟩
  have hw : Tendsto p atTop (𝓝[U] q) := tendsto_nhdsWithin_iff.mpr ⟨hpq, ?_⟩
  · exact not_tendsto_nhds_of_tendsto_atTop hdiv _ (hcont.tendsto.comp hw).norm
  · filter_upwards [eventually_ge_atTop 2] with j hj
    exact hsub j (by omega) (hp j hj).1
