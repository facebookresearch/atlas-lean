/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.StemCellInvasionSpeed
import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Crossing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

open Set Filter Topology
open Domains.Biology.CancerGenomics.StemCellSlowManifold
open Domains.Biology.CancerGenomics.StemCellInvasionSpeed
open WantedExt.Biology.CancerGenomics.StemCellInvasionSpeedWanted

-- At the transition α = 1, the linear volume limitation is smooth on the closed interval
-- even though the slow manifold has a vertical tangent at zero.
private theorem linear_smooth : ContDiffOn ℝ 1 VolumeLimitation.linear (Icc 0 1) := by
  refine (show ContDiff ℝ 1 (fun x : ℝ => 1 - x) by fun_prop).contDiffOn.congr ?_
  intro x hx
  exact max_eq_left (sub_nonneg.mpr hx.2)

example (c : ℝ) : (∃ φ, IsTravellingFront VolumeLimitation.linear 1 1 c φ) ↔ 2 ≤ c := by
  simpa [invasionSpeed] using
    (invasion_converges_to_minimal_front _ linear_smooth zero_lt_one zero_lt_one).1 c

-- The recentering is common to all spatial points and all tolerances.
example {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (h₀ : IsInvasionData u₀)
    (hu : IsReducedSolution VolumeLimitation.linear 1 1 u₀ u) :
    ∃ φ, IsTravellingFront VolumeLimitation.linear 1 1 2 φ ∧ ∃ m : ℝ → ℝ,
      Tendsto (fun t => m t / t) atTop (𝓝 2) ∧
      ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, |u (x + m t) t - φ x| < ε := by
  simpa [invasionSpeed] using
    (invasion_converges_to_minimal_front _ linear_smooth zero_lt_one zero_lt_one).2 u₀ u h₀ hu

-- A translating half-line needs only the finite boundary, also with the signs reversed.
example {a c s l d L : ℝ} {w : ℝ → ℝ → ℝ}
    (h : LinearOn (movingStrip a c s (Ici l)) d L w) (hd : 0 < d) (hL : 0 ≤ L)
    (h₀ : OrderedAt (movingStrip a c s (Ici l)) (fun x t => -w x t) a)
    (hl : ∀ x t, a < t → x - (s + c * t) = l → 0 ≤ w x t) (t : ℝ) :
    OrderedAt (movingStrip a c s (Ici l)) (fun x t => -w x t) t := by
  refine h.neg.moving hd hL isClosed_Ici ordConnected_Ici h₀ ?_ ?_ t
  · intro x u hu hx
    exact neg_nonpos.mpr (hl _ _ hu (hx.unique isLeast_Ici))
  · intro y u _ hy
    obtain ⟨z, hz⟩ := exists_gt (y - (s + c * u))
    exact (hz.not_ge (hy.2 (show z ∈ Ici l from (show l ≤ _ from hy.1).trans hz.le))).elim
