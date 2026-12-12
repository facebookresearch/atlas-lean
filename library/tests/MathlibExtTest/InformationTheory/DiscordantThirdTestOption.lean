/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DiscordantThirdTestOption
import Mathlib.Tactic

open InformationTheory

-- At accuracy three quarters, price 1/25 exceeds the single-test gain after one
-- result, but is profitable when the disagreement-contingent follow-up is allowed.
example :
    let p := fun x : ℝ => (1+x/2)/2
    let hi := fun x : ℝ => (x+1/2)/(1+x/2); let lo := fun x : ℝ => (x-1/2)/(1-x/2)
    let G := fun x : ℝ => p x*((hi x-x)/2)^2+(1-p x)*((lo x-x)/2)^2
    G (1/2)<1/25 ∧
      0<G (1/2)-1/25+p (1/2)*max 0 (G (hi (1/2))-1/25)+
        (1-p (1/2))*max 0 (G (lo (1/2))-1/25) := by
  intro p hi lo G
  have h := discordant_third_test_option (1/2) (by constructor <;> norm_num)
  have gain := (h.2.2.2.2.2.2 (1/25) (by norm_num)).1.mpr (by norm_num)
  exact ⟨by norm_num [G,p,hi,lo],by convert gain using 1; norm_num [G,p,hi,lo]⟩
