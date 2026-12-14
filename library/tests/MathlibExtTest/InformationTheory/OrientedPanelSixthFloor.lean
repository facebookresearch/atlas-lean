/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OrientedPanelSixthFloor
import Mathlib.Tactic

open InformationTheory

-- A mixture with weights 64:1 at means 1/4 and 1 supplies all three observations.
-- Any other finite fit to these observations also lies strictly above the unoriented floor.
example {I : Type} [Fintype I] (w t : I → ℝ) (p : ∀ i, 0≤w i ∧ |t i|≤1)
    (s : (∑ i,w i)=1) (d : (∑ i,w i*t i)=17/65) (a : (∑ i,w i*(t i)^2)=1/13)
    (b : (∑ i,w i*(t i)^4)=1/52) : (1:ℝ)/208 < ∑ i,w i*(t i)^6 := by
  have h := oriented_panel_sixth_floor (1/13) (1/2) (17/65) (by norm_num) (by norm_num)
    (by norm_num)
  have q := h.1 w t p s d a (by convert b using 1; norm_num)
  norm_num at q; linarith
