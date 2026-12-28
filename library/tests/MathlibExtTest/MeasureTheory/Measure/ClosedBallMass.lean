/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.ClosedBallMass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Semicontinuity.Basic

/-! # Center limits and boundary atoms for ball masses -/

open MeasureTheory Metric
open scoped Topology

-- Recover the center limit for a regular measure on ordinary Euclidean space.
example (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [Measure.Regular μ]
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Filter.limsup (fun y => μ (closedBall y r)) (𝓝 x) ≤ μ (closedBall x r) :=
  upperSemicontinuous_iff_limsup_le.mp (upperSemicontinuous_measure_closedBall μ r) x

-- The unit atom lies on the boundary at center 1. Closed-ball mass can jump up there.
example : ¬ LowerSemicontinuous (fun x : ℝ => Measure.dirac (0 : ℝ) (closedBall x 1)) := by
  intro h
  have hsub : (fun x : ℝ => Measure.dirac (0 : ℝ) (closedBall x 1)) ⁻¹' Set.Ioi 0 ⊆
      closedBall (0 : ℝ) 1 := by
    intro x hx
    change 0 < Measure.dirac (0 : ℝ) (closedBall x 1) at hx
    rw [mem_closedBall_comm]
    by_contra hzero
    rw [Measure.dirac_apply, Set.indicator_of_notMem hzero] at hx
    exact lt_irrefl _ hx
  have hi := interior_maximal hsub (h.isOpen_preimage 0)
  rw [interior_closedBall _ one_ne_zero] at hi
  have hboundary : (1 : ℝ) ∈ ball 0 1 := by
    apply hi
    change 0 < Measure.dirac (0 : ℝ) (closedBall 1 1)
    have hz : (0 : ℝ) ∈ closedBall 1 1 := by
      rw [mem_closedBall_comm]
      simp
    rw [Measure.dirac_apply_of_mem hz]
    exact zero_lt_one
  simp at hboundary

-- With open balls the same boundary atom makes upper semicontinuity fail.
example : ¬ UpperSemicontinuous (fun x : ℝ => Measure.dirac (0 : ℝ) (ball x 1)) := by
  intro h
  have hsub : ball (0 : ℝ) 1 ⊆
      (fun x : ℝ => Measure.dirac (0 : ℝ) (ball x 1)) ⁻¹' Set.Ici 1 := by
    intro x hx
    change 1 ≤ Measure.dirac (0 : ℝ) (ball x 1)
    exact (Measure.dirac_apply_of_mem (mem_ball_comm.mp hx)).ge
  have hc := closure_minimal hsub (h.isClosed_preimage 1)
  rw [closure_ball _ one_ne_zero] at hc
  have hboundary := hc (show (1 : ℝ) ∈ closedBall 0 1 by simp)
  change 1 ≤ Measure.dirac (0 : ℝ) (ball 1 1) at hboundary
  have hz : (0 : ℝ) ∉ ball 1 1 := by
    rw [mem_ball_comm]
    simp
  rw [Measure.dirac_apply, Set.indicator_of_notMem hz] at hboundary
  exact (not_le.mpr zero_lt_one) hboundary
