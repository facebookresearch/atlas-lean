/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnscaledPoissonOverlapCalibration
import Mathlib.Tactic

open InformationTheory Set

-- A cross-total frequency of one fixes the scale not fixed by the three within-row ratios.
example (a b r w : ℝ) (h : 0<a ∧ a<b ∧ 0<r ∧ w∈Ioo (0:ℝ) 1) :
    let t:=fun j : ℕ=>(1-w)*a^j+w*b^j
    ((t 1+r)/(t 1/2),(t 2/2+r*t 1)/(t 2/6),(t 3/6+r*t 2/2)/(t 3/24))=
        (4,39/5,88/7) → t 1/2=1 → a=1 ∧ b=3 ∧ r=2 ∧ w=1/2 := by
  intro t row scale
  have g:=unscaled_poisson_overlap_calibration a b r w 1 3 2 (1/2) h (by norm_num)
  apply g.2.mp; constructor
  · convert row using 1; norm_num
  · convert scale using 1; norm_num
