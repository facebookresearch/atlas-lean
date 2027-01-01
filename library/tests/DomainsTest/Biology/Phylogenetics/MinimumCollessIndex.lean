/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MinimumCollessIndex

/-! # Tests for the minimum Colless index -/

open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.MinimumCollessIndexWanted

private noncomputable def minimumIndex (n : ℕ) : ℕ :=
  sInf (Set.range (RootedBinaryTree.collessIndex (X := Finset.range n)))

example : minimumIndex 1 = 0 :=
  (minimum_collessIndex minimumIndex (fun _ => rfl)).1

example :
    IsLeast {x | ∃ a b, b ≤ a ∧ 1 ≤ b ∧ a + b = 5 ∧
      x = minimumIndex a + minimumIndex b + (a - b)} (minimumIndex 5) ∧
      minimumIndex 5 = minimumIndex 3 + minimumIndex 2 + 1 :=
  (minimum_collessIndex minimumIndex (fun _ => rfl)).2.1 5 (by decide)

example : minimumIndex 6 = 2 * minimumIndex 3 ∧
    minimumIndex 7 = minimumIndex 4 + minimumIndex 3 + 1 :=
  (minimum_collessIndex minimumIndex (fun _ => rfl)).2.2.1 3 (by decide)

private theorem five_leaves :
    (maximallyBalanced 0 5).leaves = (Finset.range 5).val ∧ minimumIndex 5 = 2 := by
  obtain ⟨hleaves, hindex⟩ :=
    (minimum_collessIndex minimumIndex (fun _ => rfl)).2.2.2.1 5 (by decide)
  exact ⟨hleaves, hindex.symm.trans (by simp [maximallyBalanced]; decide)⟩

example : (minimumIndex 5 : ℤ) = 2 := by
  let m (j : ℕ) := if j = 1 then 2 else 0
  have h (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 2) : m j < m i := by
    have hi' : i = 1 := by omega
    have hj' : j = 2 := by omega
    subst i
    subst j
    decide
  have he := (minimum_collessIndex minimumIndex (fun _ => rfl)).2.2.2.2.1
    5 2 m (by decide) h (by decide)
  convert he using 1
  decide

example :
    (minimumIndex 5 : ℝ) = ∑ j ∈ Finset.Icc 1 (Nat.clog 2 5 - 1),
      (2 : ℝ) ^ j * |(5 : ℝ) / 2 ^ j - round ((5 : ℝ) / 2 ^ j)| ∧
    (minimumIndex 5 : ℝ) = (2 : ℝ) ^ ((Nat.clog 2 5 : ℤ) - 1) *
      ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i *
        |2 ^ i * ((5 : ℝ) / 2 ^ ((Nat.clog 2 5 : ℤ) - 1) - 1) -
          round (2 ^ i * ((5 : ℝ) / 2 ^ ((Nat.clog 2 5 : ℤ) - 1) - 1))| :=
  (minimum_collessIndex minimumIndex (fun _ => rfl)).2.2.2.2.2.1 5 (by decide)

example : minimumIndex 9 = 3 ∧ (minimumIndex 9 : ℝ) < (2 : ℝ) ^ Nat.clog 2 9 / 3 ∧
    (minimumIndex 9 : ℝ) < 9 / 2 ∧ minimumIndex 9 = minimumIndex 15 := by
  obtain ⟨hpow, hbound, hhalf, hsym, _⟩ :=
    (minimum_collessIndex minimumIndex (fun _ => rfl)).2.2.2.2.2.2
  exact ⟨hpow 3, hbound 9 (by decide), hhalf 9 (by decide), hsym 3 1 (by decide)
    (by decide) (by decide)⟩

example :
    Real.logb 2 (Nat.card {σ : Equiv.Perm ℕ //
      (∀ k, 5 ≤ k → σ k = k) ∧
      Relation.EqvGen PlaneTree.Swap ((maximallyBalanced 0 5).relabel σ)
        (maximallyBalanced 0 5)}) = 2 := by
  have h := (minimum_collessIndex minimumIndex (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2 5
    (by decide)
  rw [five_leaves.2] at h
  norm_num at h
  linarith only [h]
