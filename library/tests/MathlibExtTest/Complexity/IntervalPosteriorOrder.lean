/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IntervalPosteriorOrder
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let l : Fin 3 → ℝ := ![0,1,2]; let h : Fin 3 → ℝ := ![3,5,4]
    let v := fun i (z : ℝ) => if z∈Set.Icc (l i) (h i) then (1:ℝ) else 0
    let D := fun (w : Fin 3 → ℝ) z => ∑ i,w i*v i z
    ¬∀ w : Fin 3 → ℝ,(∀ i,0≤w i) → MonotoneOn
      (fun z => (∑ i,w i*v i z*(i:ℕ))/D w z) {z | 0<D w z} := by
  intro l h v D good
  have z := (interval_posterior_order l h (fun i : Fin 3 => (i.val:ℝ))
    (by intro i; fin_cases i <;> norm_num [l,h]) (by
      intro i j lt; change (i.val:ℝ)<(j.val:ℝ); exact_mod_cast (show i.val<j.val from lt))).mp good
  have fail := z.2 (show (1:Fin 3)≤2 by decide); norm_num [h] at fail
