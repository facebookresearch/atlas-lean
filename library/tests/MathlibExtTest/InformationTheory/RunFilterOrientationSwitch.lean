/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RunFilterOrientationSwitch
import Mathlib.Tactic

open InformationTheory

-- Increasing the chance that the stronger source starts is invisible to all three audits at h=0.
example : let read:=fun d h k : ℝ=>let p:=(1+h+d)/2; let q:=(1+h-d)/2; let w:=(1+k)/2
      let X:=p*(1-q); let Y:=q*(1-p)
      (X+Y,w*(p*X+(1-p)*Y)+(1-w)*(q*Y+(1-q)*X),X^2+Y^2)
    read (1/3) 0 (1/2)=read (1/3) 0 (-1/2) ∧
      (0+(1/2:ℝ)*(1/3))≠0+(-1/2)*(1/3) := by
  intro read; have m:=(run_filter_orientation_switch.1 (1/3) 0 (1/2) (1/3) 0 (-1/2)
    (by norm_num) (by norm_num)).1
  exact ⟨m.mpr ⟨rfl,rfl,by ring⟩,by norm_num⟩
