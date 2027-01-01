/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SecondChoiceFourfoldFiber
import Mathlib.Tactic

open Finset
open scoped BigOperators
-- Compute full ordered sampling probabilities from the remaining ticket
-- counts. Every runner-up probability agrees, but the probability of an
-- ordered pair whose first draw is the distinguished label separates them.
example :
    let prob := fun (w : Fin 3 → ℚ) (i j : Fin 3) => if i=j then 0 else
      w i/(∑ k,w k)*w j/((∑ k,w k)-w i)
    let p : Fin 3 → ℚ := ![14,13,13]; let q : Fin 3 → ℚ := ![13,7,7]
    (∀ j,(∑ i,prob p i j)=∑ i,prob q i j) ∧ (∑ i,prob p i 0)=91/270 ∧
      prob p 0 1≠prob q 0 1 := by
  intro prob p q; refine ⟨?_,by norm_num [prob,p,Fin.sum_univ_succ],
    by norm_num [prob,p,q,Fin.sum_univ_succ]⟩
  intro j; fin_cases j <;> norm_num [prob,p,q,Fin.sum_univ_succ]
