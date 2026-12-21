/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharpQuarticSignSymmetrization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (tooLarge : 3*(1-c^2)*(1-c^4)<2) :
    ∃ (w X : Bool → ℝ), (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∑ i,w i*X i)=0 ∧ ∃ a : ℝ,
      (∑ i,w i*((a+X i)^4-((a+c*X i)^4+(a-c*X i)^4)/2))<0 := by
  by_contra! all
  exact tooLarge.not_ge ((sharp_quartic_sign_symmetrization c hc).2.1.mp all)
