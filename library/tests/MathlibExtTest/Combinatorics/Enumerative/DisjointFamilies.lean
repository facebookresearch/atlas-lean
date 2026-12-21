/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DisjointFamilies
import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

/-!
# Examples for families of disjoint blocks

The number of families of disjoint blocks of a given type on small sets: the empty family, the
pairs and the perfect matchings of a four-element set, and a pair with a triple in a five-element
set; and the families of one block.
-/

open Finset
open scoped Nat

/-- Only the empty family has no blocks. -/
example : #(disjointFamiliesOfType (range 3) {2} fun _ => 0) = 1 := by
  rw [card_disjointFamiliesOfType_eq (by decide) _ _ (by decide)]
  decide

/-- A four-element set has `4! / (2! · 1! · 2!) = 6` pairs. -/
example : #(disjointFamiliesOfType (range 4) {2} fun _ => 1) = 6 := by
  rw [card_disjointFamiliesOfType_eq (by decide) _ _ (by decide)]
  decide

/-- A four-element set has `4! / ((2!)² · 2! · 0!) = 3` perfect matchings. -/
example : #(disjointFamiliesOfType (range 4) {2} fun _ => 2) = 3 := by
  rw [card_disjointFamiliesOfType_eq (by decide) _ _ (by decide)]
  decide

/-- A five-element set splits into a pair and a triple in `5! / (2! · 3!) = 10` ways. -/
example : #(disjointFamiliesOfType (range 5) (Icc 2 3) fun _ => 1) = 10 := by
  rw [card_disjointFamiliesOfType_eq (by decide) _ _ (by decide)]
  decide

/-- The product form: the perfect matchings `D` of any four-element set satisfy
`D · ((2!)² · 2!) · 0! = 4!`. -/
example (X : Finset ℕ) (hX : #X = 4) :
    #(disjointFamiliesOfType X {2} fun _ => 2) * (2 ! ^ 2 * 2 !) * 0 ! = 4 ! := by
  have hsum : ∑ j : ({2} : Finset ℕ), (j : ℕ) * 2 = 4 := by decide
  have hprod : ∏ j : ({2} : Finset ℕ), ((j : ℕ)! ^ 2 * 2 !) = 2 ! ^ 2 * 2 ! := by decide
  have h := card_disjointFamiliesOfType_mul (I := {2}) (by decide) X (fun _ => 2)
    (by rw [hsum, hX])
  rw [hprod, hsum, hX] at h
  exact h

/-- The one-block families of a four-element set with a block of size two are its six pairs. -/
example : ∑ F ∈ disjointFamilies (range 4) {2}, (if #F = 1 then 1 else 0) = 6 := by
  rw [sum_disjointFamilies_card_eq_one (range 4) fun _ => 1, card_range,
    show (range (4 + 1)).filter (· ∈ ({2} : Finset ℕ)) = {2} by decide, sum_singleton,
    smul_eq_mul, mul_one]
  rfl
