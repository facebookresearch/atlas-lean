/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrPoolInformationDesign
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (p : ℝ) (hp : 0<p) (h1 : p<1) :
    let z := fun k : ℕ => fun t : ℝ => (1-t)^k
    let info := fun k => (deriv (z k) p)^2/(z k p*(1-z k p))
    info 2 < 2*info 1 := by
  intro z info; obtain ⟨_,_,_,_,fish,_,_,per,_⟩ := or_pool_information_design p hp h1
  have lt := per (show (1:ℝ)∈Set.Ioi 0 by norm_num) (show (2:ℝ)∈Set.Ioi 0 by norm_num)
    (by norm_num : (1:ℝ)<2)
  have e1 := fish 1 (by decide); have e2 := fish 2 (by decide)
  norm_num only [Nat.cast_one,Nat.cast_ofNat,div_one] at lt e1 e2
  change _<2*_ ; linarith only [lt,e1,e2]
