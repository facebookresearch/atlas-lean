/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.LaiSangYoung

/-! # Young's formula for an invariant point mass -/

open MeasureTheory Filter
open MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics

-- The identity on a singleton gives equal exponents. This also checks that a compact
-- invariant set need not have interior and that the formula applies to an atomic measure.
example (x : EucPlane) : kolmogorovSinaiEntropy (Measure.dirac x) id = 0 := by
  have he : Ergodic id (Measure.dirac x) := by
    refine ⟨MeasurePreserving.id _, ⟨?_⟩⟩
    intro s _ _
    exact eventuallyConst_iff_exists_eventuallyEq.mpr ⟨x ∈ s, ae_eq_dirac (fun z => z ∈ s)⟩
  have hs : Measure.dirac x ({x} : Set EucPlane)ᶜ = 0 := by simp
  have hd : dimMeasure (Measure.dirac x) = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨{x}, measurableSet_singleton _, hs, dimH_singleton x⟩
  rw [entropy_dimension_lyapunov id id contDiff_id contDiff_id (fun _ => rfl) (fun _ => rfl)
    {x} isCompact_singleton (by simp) _ hs he.toMeasurePreserving he, hd]
  simp

example (a : ℝ) : harmonicMeanLyapunov a a = 0 := by
  simp [harmonicMeanLyapunov]

example : harmonicMeanLyapunov 2 (-3) / 2 = 6 / 5 := by
  norm_num [harmonicMeanLyapunov]
