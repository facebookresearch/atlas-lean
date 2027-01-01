/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BetaTwoDrawExplorationSwitch
import Mathlib.Tactic

open InformationTheory Set

-- At prior mean 1/24 the source with the lower immediate gain should nevertheless be tried first.
example : let g:=fun m s : ℝ => m*(1-m)/(s+1)^2
    let f:=fun m s v : ℝ => g m s+m*max v (g ((s*m+1)/(s+1)) (s+1))+
      (1-m)*max v (g (s*m/(s+1)) (s+1))
    g (1/24) 1<g (1/2) 3 ∧ f (1/2) 3 (g (1/24) 1)<f (1/24) 1 (g (1/2) 3) := by
  intro g f; obtain ⟨z,hz,_,law⟩:=beta_two_draw_exploration_switch
  have h:=law (1/24) (by constructor <;> norm_num); exact ⟨h.1,h.2.2.1.mpr hz.2⟩
