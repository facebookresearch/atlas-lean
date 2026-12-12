/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedProbeDerivativeBandwidth
import Mathlib.Tactic

open InformationTheory

-- With slope drift bound one and mean-zero additive difference noise of standard deviation
-- four, the unique minimax pair has distances two and two, and squared risk two.
example (l r : ℝ) (lp : 0<l) (rp : 0<r) :
    let B := (l^2+r^2)/(2*(l+r)); let risk := (4/(l+r))^2+B^2
    2≤risk ∧ (2=risk ↔ l=2 ∧ r=2) := by
  intro B risk
  have h := paired_probe_derivative_bandwidth 1 4 (by norm_num) (by norm_num)
  have e := h.2.2 l lp r rp; rw [h.2.1] at e
  norm_num at e
  simpa [risk,B] using e
