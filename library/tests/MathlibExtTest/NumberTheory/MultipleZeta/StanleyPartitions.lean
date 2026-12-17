/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.MultipleZeta.StanleyPartitions

open MetaMathlibExt

private def rectangle (m n : ℕ) : (Fin 1 → ℕ) × (Fin 1 → ℕ) :=
  (fun _ => m, fun _ => n)

private theorem partitionsTwo : stanleyPartitions 1 2 = {rectangle 1 2, rectangle 2 1} := by
  classical
  ext p
  rw [mem_stanleyPartitions]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hm, hn, hw⟩
    rw [Fin.sum_univ_one] at hw
    have hm₂ : p.1 0 ≤ 2 := hw ▸ Nat.le_mul_of_pos_right _ (hn 0)
    have hn₂ : p.2 0 ≤ 2 := hw ▸ Nat.le_mul_of_pos_left _ (hm 0)
    have hp : p = rectangle (p.1 0) (p.2 0) := by
      apply Prod.ext <;> funext i <;> rw [Subsingleton.elim i 0] <;> rfl
    obtain hm₁ | hm₁ : p.1 0 = 1 ∨ p.1 0 = 2 := by have := hm 0; omega
    · left
      have hn₁ : p.2 0 = 2 := by simpa [hm₁] using hw
      rwa [hm₁, hn₁] at hp
    · right
      have hn₁ : p.2 0 = 1 := by rw [hm₁] at hw; omega
      rwa [hm₁, hn₁] at hp
  · rintro (rfl | rfl) <;> refine ⟨?_, by decide, by decide, by decide⟩ <;>
      intro i j hij <;> exact (lt_irrefl _ (Subsingleton.elim j i ▸ hij)).elim

-- The partitions with one distinct part of weight two are 2 and 1 + 1.
-- Squaring the part size distinguishes them, and transposition exchanges their contributions.
example : (∑ p ∈ stanleyPartitions 1 2, (p.1 0 : ℚ) ^ 2) = 5 ∧
    (∑ p ∈ stanleyPartitions 1 2, ((stanleyTranspose p).1 0 : ℚ) ^ 2) = 5 := by
  classical
  have hne : rectangle 1 2 ≠ rectangle 2 1 := by
    intro h
    have h' := congrArg (fun p : (Fin 1 → ℕ) × (Fin 1 → ℕ) => p.1 0) h
    norm_num [rectangle] at h'
  have hmem : rectangle 1 2 ∉ ({rectangle 2 1} : Finset _) := by simpa using hne
  simp only [partitionsTwo, Finset.sum_insert hmem, Finset.sum_singleton]
  norm_num [rectangle, stanleyTranspose_fin_one]

example : (∑ p ∈ stanleyPartitions 1 2, (p.1 0 : ℚ) ^ 2) =
    ∑ p ∈ stanleyPartitions 1 2, ((stanleyTranspose p).1 0 : ℚ) ^ 2 :=
  sum_stanleyPartitions_comp_stanleyTranspose 1 2 (fun p => (p.1 0 : ℚ) ^ 2)
