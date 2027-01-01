/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OuterStencilReentry
import Mathlib.Tactic

open InformationTheory Set

-- The inner-only interpolator is optimal at squared scale 1/2 but strictly loses at scale 2.
example : let B:=fun t s : ℝ => |1+t|+(|t-s|+|t+s|)/4
    let R:=fun q t s : ℝ => ((1-t)^2+t^2+5*s^2)/2+q*(B t s)^2
    (∀ t s : ℝ,R (1/2) 0 0≤R (1/2) t s) ∧ R 2 (-1/3) 0<R 2 0 0 := by
  intro B R; constructor
  · intro t s; have h:=(outer_stencil_reentry (1/2) (by norm_num) t s).1
    convert h using 1; norm_num [R,B]
  · have h:=outer_stencil_reentry 2 (by norm_num) 0 0
    norm_num at h; norm_num [R,B]
