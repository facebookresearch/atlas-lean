/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Fin
import MathlibExt.Combinatorics.ThreeWaySimilarity
public meta import Mathlib.Data.Finset.Empty
public meta import Mathlib.Data.Finset.Insert
public meta import Mathlib.Data.Fintype.Fin
public meta import MathlibExt.Combinatorics.ThreeWaySimilarity

/-! # Tests for three-way similarity -/

open scoped BigOperators
open ThreeWaySimilarity

-- Zero total, both on a nonempty feature universe and on the empty universe.
#guard czekanowski (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) = 0
#guard czekanowski (fun _ : Fin 0 => 0) (fun _ => 0) (fun _ => 0) = 0
#guard sorensen (∅ : Finset ℕ) ∅ ∅ = 0

-- An unbalanced count overlap, an equality case, and a shared feature above the bound.
#guard czekanowski (fun _ : Fin 1 => 3) (fun _ => 1) (fun _ => 0) = 3 / 8
#guard czekanowski (fun _ : Fin 1 => 2) (fun _ => 2) (fun _ => 0) = 3 / 4
#guard czekanowski (fun _ : Fin 1 => 2) (fun _ => 2) (fun _ => 2) = 1

-- Three separate pairs attain equality; adding a unique feature makes the bound strict.
#guard sorensen ({0, 1} : Finset ℕ) {0, 2} {1, 2} = 3 / 4
#guard sorensen ({0, 1, 3} : Finset ℕ) {0, 2} {1, 2} = 9 / 14
#guard sorensen ({0} : Finset ℕ) {0} {0} = 1

example : min (-2 : ℤ) 1 + min (-2 : ℤ) (-4) - min (min (-2 : ℤ) 1) (-4) ≤ -2 :=
  min_add_min_sub_min_le (-2) 1 (-4)

example (x y z : Fin 2 → ℕ) (h : 3 / 4 < czekanowski x y z) :
    ∑ i, min (min (x i) (y i)) (z i) ≠ 0 :=
  fun hzero => (not_le_of_gt h) (czekanowski_le_three_quarters x y z hzero)

example : sorensen ({0, 1} : Finset ℕ) {0, 2} {1, 2} ≤ 3 / 4 :=
  sorensen_le_three_quarters _ _ _ (by decide)

example {α : Type*} [DecidableEq α] (a b c : Finset α) (h : (a ∩ b) ∩ c = ∅)
    (heq : sorensen a b c = 3 / 4) : (a ∪ b ∪ c).Nonempty :=
  ((sorensen_eq_three_quarters_iff a b c h).mp heq).1

example (a b c : Finset (Fin 3)) :
    sorensen a b c = czekanowski (fun i => if i ∈ a then 1 else 0)
      (fun i => if i ∈ b then 1 else 0) (fun i => if i ∈ c then 1 else 0) :=
  sorensen_eq_czekanowski a b c
