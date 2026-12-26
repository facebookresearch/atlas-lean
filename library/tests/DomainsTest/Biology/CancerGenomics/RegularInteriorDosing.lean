/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.RegularInteriorDosing
import Mathlib.Tactic.NormNum

/-! # Tests for regular interior dosing arcs

With weight `1`, potential `-4` and bound `3`, the dose `1 = -1 + √4` minimizes the channel
objective inside `(0, 3)`, so on the time interval `(0, 1)` the constant dose `1` is a regular
interior arc. With potential `1` no dose in `(0, 3)` minimizes, as the potential of an interior
arc is negative.
-/

open Domains.Biology.CancerGenomics.ThreeRegimeDosing
open WantedExt.Biology.RegularInteriorDosingWanted

-- `-1 + √(-(-4) / 1) = 1`, the interior dose for weight `1` and potential `-4`.
private theorem dose_eq : -1 + Real.sqrt (-(-4) / 1) = (1 : ℝ) := by
  rw [show -(-4) / 1 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

-- The dose `1` minimizes `w ↦ w - 4 w / (1 + w)` on `[0, 3]`.
private theorem isMinOn_one : IsMinOn (channelObjective 1 (-4)) (Set.Icc 0 3) 1 := by
  have h : Real.saturatingArgmin 1 (-4) 3 = 1 := by
    rw [Real.saturatingArgmin_of_lt_of_lt (by norm_num) (by norm_num), dose_eq]
  have hmin := (Real.isMinOn_saturating_iff (b := -4) one_pos (by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 3 by norm_num)).2 h.symm
  convert hmin using 2 with w
  rw [channelObjective, mul_div_assoc]

-- On `(0, 1)` the constant dose `1` is a regular interior arc: the channel objective is
-- stationary there with positive second derivative, and the dose is `-1 + √(-(-4) / 1)`.
example : HasDerivAt (channelObjective 1 (-4)) 0 1 ∧
    0 < deriv (deriv (channelObjective 1 (-4))) 1 ∧ (1 : ℝ) = -1 + Real.sqrt (-(-4) / 1) := by
  obtain ⟨hU, -, -, -⟩ := regular_interior_dosing_arcs 1 1 3 3 one_pos one_pos (by norm_num)
    (by norm_num) (fun _ ↦ -4) (fun _ ↦ -4) (fun _ ↦ 1) (fun _ ↦ 1) 0 1 0 1
    (fun _ _ ↦ ⟨isMinOn_one, by norm_num, by norm_num⟩)
    (fun _ _ ↦ ⟨isMinOn_one, by norm_num, by norm_num⟩) continuousOn_const continuousOn_const
  obtain ⟨-, hdose, hderiv, hpos⟩ := hU (1 / 2) (by norm_num)
  exact ⟨hderiv, hpos, hdose⟩

-- With potential `1` no dose strictly inside `(0, 3)` minimizes: an interior arc would make the
-- potential negative.
example (w : ℝ) (hw : w ∈ Set.Ioo 0 3) : ¬ IsMinOn (channelObjective 1 1) (Set.Icc 0 3) w := by
  intro hmin
  obtain ⟨hU, -, -, -⟩ := regular_interior_dosing_arcs 1 1 3 3 one_pos one_pos (by norm_num)
    (by norm_num) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ w) (fun _ ↦ w) 0 1 0 1
    (fun _ _ ↦ ⟨hmin, hw⟩) (fun _ _ ↦ ⟨hmin, hw⟩) continuousOn_const continuousOn_const
  have hneg : (1 : ℝ) < 0 := (hU (1 / 2) (by norm_num)).1
  norm_num at hneg
