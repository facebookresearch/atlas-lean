/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CyclicSubsetSumUniformity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open ZMod AddChar

example {n : ℕ} (w : Fin n → ZMod 3) :
    ¬ ∀ r : ZMod 3, ((univ.filter fun x : BoolCube n =>
      (∑ i, if x i then w i else 0) = r).card : ℂ) = (2 : ℂ)^n/3 := by
  intro flat
  obtain ⟨i,hi⟩ := (cyclic_subset_sum_uniformity w).2.mp (by simpa using flat) 1 one_ne_zero
  let z : ZMod 3 := -(w i*1)
  have eq := stdAddChar.map_nsmul_eq_pow 3 z
  have kill : ∀ j : ZMod 3, (3 : ℕ) • j = 0 := by decide
  change stdAddChar z = -1 at hi
  rw [kill,map_zero_eq_one,hi] at eq; norm_num at eq
