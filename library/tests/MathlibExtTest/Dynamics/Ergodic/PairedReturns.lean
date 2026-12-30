/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.PairedReturns

open MeasureTheory Filter Topology Set MathlibExt.Dynamics.Ergodic

-- On a discrete space we can ask for exact hits of the chosen point.
example {μ : Measure Bool} [IsProbabilityMeasure μ] {T : Bool ≃ₜ Bool} (h : Ergodic T μ)
    (hs : ∀ᵐ x ∂μ, MapClusterPt x atTop (fun n => T^[n] false))
    (hp : 0 < μ.real {true}) :
    ∃ t : ℕ, ∃ᶠ n in atTop, T^[n] false = true ∧ T^[n + t] true = true := by
  obtain ⟨x, hx, t, ht⟩ := exists_paired_returns h hs (measurableSet_singleton _) hp
  rw [mem_singleton_iff] at hx
  subst x
  exact ⟨t, ht {true} (isOpen_discrete _ |>.mem_nhds (mem_singleton _))⟩
