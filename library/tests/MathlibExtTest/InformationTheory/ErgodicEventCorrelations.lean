/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErgodicEventCorrelations

open InformationTheory MeasureTheory Filter Set Finset
open scoped Topology

-- The identity on a probability space with an event of mass one half is not ergodic:
-- the event's self-correlation equals one half for every n ≥ 1 instead of converging to one quarter.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (ha : MeasurableSet A) (hp : P.real A = 1/2) : ¬Ergodic id P := by
  intro e
  have cv := (ergodic_event_correlations (MeasurePreserving.id P)).1.mp e A A ha ha
  have h : (fun n : ℕ => (∑ k ∈ range n, P.real (A ∩ id^[k] ⁻¹' A))/(n:ℝ))
      =ᶠ[atTop] fun _ => (1/2:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [hp,nsmul_eq_mul,show (n:ℝ)≠0 by positivity]
  have eq := tendsto_nhds_unique cv (tendsto_const_nhds.congr' h.symm)
  norm_num [hp] at eq
