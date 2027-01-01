/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExpectileBalanceGridInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (n : ℕ) (p q : Fin (n + 2) → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i)
    (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) (ne : p ≠ q)
    (mu : (∑ i,p i*i.val) = ∑ i,q i*i.val) :
    let U := fun (w : Fin (n+2) → ℝ) t => ∑ i,w i*max ((i.val:ℝ)-t) 0
    let L := fun (w : Fin (n+2) → ℝ) t => ∑ i,w i*max (t-(i.val:ℝ)) 0
    let T := fun w t => L w t/(U w t+L w t)
    ∃ t,t≠(∑ i,p i*i.val) ∧ T p t≠T q t := by
  intro U L T
  obtain ⟨half,_,same⟩ := expectile_balance_grid_inverse n p q pp pq sp sq
  have hq := (expectile_balance_grid_inverse n q p pq pp sq sp).1
  obtain ⟨t,diff⟩ := Function.ne_iff.mp (same.not.mpr ne)
  refine ⟨t,fun e => diff (((half t).mpr e).trans ((hq t).mpr (e.trans mu)).symm),diff⟩
