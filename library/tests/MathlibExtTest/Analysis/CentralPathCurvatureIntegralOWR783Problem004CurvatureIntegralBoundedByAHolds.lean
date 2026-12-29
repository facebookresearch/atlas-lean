/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004CurvatureIntegralBoundedByAHolds

open MathlibExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004Wanted
open MathlibExt.Analysis.LPBarrier
open Matrix MeasureTheory Set

-- A common bound for every strictly feasible instance with a fixed matrix, including
-- paths presented without separate feasibility certificates.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hr : A.rank = m) :
    ∃ K : ℝ, ∀ (b : Fin m → ℝ) (c : Fin n → ℝ) (x s : ℝ → Fin n → ℝ)
      (y : ℝ → Fin m → ℝ),
      (∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t)) →
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (curvature x s t / t)) ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK⟩ := curvatureIntegralBoundedByA_holds m n A hr
  refine ⟨K, fun b c x s y hp ↦ ?_⟩
  obtain ⟨_, hx, hs, hxp, hsp⟩ := hp 1 one_pos
  exact hK b c ⟨hr, ⟨x 1, hxp, hx⟩, y 1, s 1, hsp, hs⟩ x s y hp

-- A strictly feasible program admits a central path with finite curvature integral.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (h : StandingAssumptions A b c) :
    ∃ (x s : ℝ → Fin n → ℝ) (y : ℝ → Fin m → ℝ),
      (∀ t, 0 < t → IsCentralPathPoint A b c t (x t) (y t) (s t)) ∧
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (curvature x s t / t)) < ⊤ := by
  have hp (t : ℝ) : ∃ x y s, 0 < t → IsCentralPathPoint A b c t x y s := by
    by_cases ht : 0 < t
    · obtain ⟨x, y, s, _, _, _, hc, _⟩ := existsUnique_centralPath A b c h t ht
      exact ⟨x, y, s, fun _ ↦ hc⟩
    · exact ⟨0, 0, 0, fun ht' ↦ (ht ht').elim⟩
  choose x y s hc using hp
  obtain ⟨K, hK⟩ := curvatureIntegralBoundedByA_holds m n A h.1
  exact ⟨x, s, y, hc, (hK b c h x s y hc).trans_lt ENNReal.ofReal_lt_top⟩
