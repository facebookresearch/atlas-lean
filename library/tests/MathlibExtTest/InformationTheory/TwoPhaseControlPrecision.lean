/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoPhaseControlPrecision
import Mathlib.Tactic

open InformationTheory

-- A label cost of four and predictor cost one, with predictable scale three,
-- residual scale one and predictor scale two, force six readings per label.
example (q w : ℝ) (hq : 1≤q)
    (fit : (4+q)*(1+(3-2*w*(1-1/q))^2+(q-1)*(2*w/q)^2)=25) : q=6 ∧ w=3/2 := by
  have h := ((two_phase_control_precision 2 1 1 3 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1 q w hq).2
  simp only [mul_comm w (2:ℝ)] at h
  norm_num at h
  obtain ⟨e,z⟩ := h.mp (by convert fit using 1; ring)
  exact ⟨e,z.resolve_left (by linarith only [e])⟩
