/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoOddsVarianceModes
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let V := fun t : ℝ => (4*t)/(1+4*t)^2+(t/4)/(1+t/4)^2
    V (1/4)=V 4 ∧ V 4<V 1 ∧ ∃ z>1,V z=V (1/z) ∧ V 1<V z := by
  intro V
  have h := two_odds_variance_modes 4 (by norm_num) (by norm_num)
  obtain ⟨lz,peak,inv,ext,_⟩ := h
  refine ⟨by norm_num [V],by norm_num [V],_,lz,peak.trans inv.symm,?_⟩
  have z := ext 1 one_pos
  apply lt_of_le_of_ne (z.1.trans_eq peak.symm) (fun eq => ?_)
  rcases z.2.mp (eq.trans peak) with v|v
  · linarith only [lz,v]
  · have den := zero_lt_one.trans lz; have p := (eq_div_iff den.ne').mp v
    linarith only [p,lz]
