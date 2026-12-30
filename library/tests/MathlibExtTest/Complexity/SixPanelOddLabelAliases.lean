/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SixPanelOddLabelAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The ambiguity is genuinely caused by omitting the majority label. When
-- the odd label is one specified light label, a majority from the two heavy
-- sites has probability 2*z^5/(2*z^5+4), which strictly orders the two fits.
example (x y : ℝ) (px : 1<x) (lt : x<y) :
    2*x^5/(2*x^5+4)<2*y^5/(2*y^5+4) := by
  have a := zero_lt_one.trans px; have b := a.trans lt
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [pow_lt_pow_left₀ lt a.le (by decide : 5≠0)]

-- Normalize the two-height patterns to produce actual laws on the same
-- two specified heavy labels. Every root above one makes the minority law flat.
example (z : ℝ) (large : 1<z) (root : z^5-z^4-z^3-z^2-z+4=0) :
    let w : Fin 7 → ℝ := fun i => if i.val<2 then z/(2*z+5) else 1/(2*z+5)
    (∑ i,w i)=1 ∧ ∀ i j,w i*((∑ k,(w k)^5)-(w i)^5)=w j*((∑ k,(w k)^5)-(w j)^5) := by
  intro w; have pos : 0<2*z+5 := by linarith only [large]
  have unit : (∑ i,w i)=1 := by norm_num [w,Fin.sum_univ_succ]; field_simp; ring
  refine ⟨unit,?_⟩; apply ((six_panel_odd_label_aliases.1 w (by
    intro i; dsimp only [w]; split_ifs <;> positivity) unit).mpr (Or.inr ?_))
  refine ⟨{0,1},1/(2*z+5),z,one_div_pos.mpr pos,large,by simp,by decide,?_,?_⟩
  · norm_num; linarith only [root]
  · intro i; fin_cases i <;> norm_num [w] <;> ring
