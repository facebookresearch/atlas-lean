/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.AssignmentRectangleMass
import Mathlib.Tactic

open MathlibExt.GameTheory.AssignmentRectangleMass

-- Two of three rows and columns have one common unit on the diagonal.
example : (∑ i ∈ ({0, 1} : Finset (Fin 3)), ∑ j ∈ ({1, 2} : Finset (Fin 3)),
    if i=j then (1 : ℝ) else 0) = 1 := by norm_num; decide

-- The 3 × 3 identity assignment with the 2 × 2 selected rectangle: `bounds` gives [1, 2].
example : (∑ i ∈ ({0, 1} : Finset (Fin 3)), ∑ j ∈ ({1, 2} : Finset (Fin 3)),
    if i=j then (1 : ℝ) else 0) ∈ Set.Icc (1 : ℝ) 2 := by
  have h := bounds (fun i j : Fin 3 => if i = j then (1 : ℝ) else 0)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp) (fun j => by simp)
    ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
  norm_num at h ⊢
  exact h

-- Unequal groups: two selected rows and one other, likewise for the columns.
private abbrev Grp : Bool → Type
  | true => Fin 2
  | false => Fin 1

private instance instFintypeGrp : ∀ a, Fintype (Grp a)
  | true => inferInstanceAs (Fintype (Fin 2))
  | false => inferInstanceAs (Fintype (Fin 1))

private noncomputable def wt : (a : Bool) → Grp a → ℝ
  | true => fun _ => 1 / 2
  | false => fun _ => 1

private lemma wt_nonneg : ∀ a i, 0 ≤ wt a i
  | true, _ => by norm_num [wt]
  | false, _ => by norm_num [wt]

private lemma wt_sum : ∀ a, (∑ i, wt a i) = 1
  | true => by simp [wt, Grp]
  | false => by simp [wt, Grp]

-- Unit marginals on every row and column (2 · 1/2 in the selected groups, 1 · 1 in the
-- others) and the lower endpoint z = 1 of [1, 2].
example : ∃ A : (a : Bool) → Grp a → (b : Bool) → Grp b → ℝ, (∀ a i b j, 0 ≤ A a i b j) ∧
    (∀ a i, (∑ j, A a i true j) + (∑ j, A a i false j) = (if a then 2 else 3 - 2) * wt a i) ∧
    (∀ b j, (∑ i, A true i b j) + (∑ i, A false i b j) = (if b then 2 else 3 - 2) * wt b j) ∧
    (∑ i, ∑ j, A true i true j) = 1 :=
  realize 3 2 2 1 ⟨by norm_num, by norm_num⟩ wt wt wt_nonneg wt_nonneg wt_sum wt_sum
