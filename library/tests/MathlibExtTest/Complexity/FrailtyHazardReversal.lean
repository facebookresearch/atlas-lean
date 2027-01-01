/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FrailtyHazardReversal
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example : ∃ k>0,∃ p∈Set.Ioo (0:ℝ) 1,∃ u>0,
    let S := fun z : ℝ => (1-p)*exp (-z)+p*exp (-(1+k)*z)
    let h := fun z => -deriv S z/S z
    3*h (3*u)/h u<1/100 ∧ S (3*u)<S u ∧ ∃ z∈Set.Ioo u (3*u),3*h (3*z)/h z=1 := by
  obtain ⟨k,pk,p,pp,u,pu,_,dip,_,surv,_,cross⟩ := frailty_hazard_reversal 3 (1/100)
    (by norm_num) (by norm_num)
  exact ⟨k,pk,p,pp,u,pu,dip.trans_le (min_le_right ..),surv u pu,cross⟩
