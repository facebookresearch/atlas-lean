/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AlternatingNewcomerDoubleChallenge
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- With uniform marking, swapping and reordering the challenger sources
-- preserves the entire alternating record for either starting order.
example :
    let x : Fin 3 → ℚ := ![1/6,1/3,1/2]; let y : Fin 3 → ℚ := ![6/11,3/11,2/11]
    let X : Fin 3 → ℚ := ![2/11,3/11,6/11]; let Y : Fin 3 → ℚ := ![1/2,1/3,1/6]
    let even := fun (p q : Fin 3 → ℚ) (n : ℕ) => (∑ i,(p i*q i)^n)/3
    let odd := fun (p q : Fin 3 → ℚ) (n : ℕ) => (∑ i,p i*(p i*q i)^n)/3
    (∀ n,even x y n=even X Y n ∧ odd x y n=odd X Y n ∧ odd y x n=odd Y X n) ∧
      (∑ i,(x i)^2)≠∑ i,(X i)^2 := by
  intro x y X Y even odd; constructor
  · intro n; refine ⟨?_,?_,?_⟩ <;> norm_num [even,odd,x,y,X,Y,Fin.sum_univ_succ] <;> ring
  · norm_num [x,X,Fin.sum_univ_succ]
