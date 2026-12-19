/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BlockingWythoff

namespace MetaMathlibExt.BlockingWythoffTest

-- The first three positions on the vertical axis have zero, one, and two targets.
example : {q | wythoffTerminalMove 0 (0, 0) q ∧ q ∈ larssonSetTwo} = ∅ := by
  ext q
  simp [wythoffTerminalMove]

example : {q | wythoffTerminalMove 0 (0, 1) q ∧ q ∈ larssonSetTwo} = {(0, 0)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, wythoffTerminalMove]
  constructor
  · rintro ⟨⟨_, h | h | ⟨k, hk, hu, hv⟩⟩, _⟩ <;> omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by decide, Or.inr (Or.inl ⟨rfl, by decide⟩)⟩, larssonSetTwo_examples.1⟩

example : {q | wythoffTerminalMove 0 (0, 2) q ∧ q ∈ larssonSetTwo} = {(0, 0), (0, 1)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    wythoffTerminalMove]
  constructor
  · rintro ⟨⟨_, h | h | ⟨k, hk, hu, hv⟩⟩, _⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨by decide, Or.inr (Or.inl ⟨rfl, by decide⟩)⟩, larssonSetTwo_examples.1⟩
    · exact ⟨⟨by decide, Or.inr (Or.inl ⟨rfl, by decide⟩)⟩, larssonSetTwo_examples.2.1⟩

-- The first unequal Beatty pair also satisfies the stability bound with its piles reversed.
example : {q | wythoffTerminalMove 0 (6, 4) q ∧ q ∈ larssonSetTwo}.ncard ≤ 1 := by
  apply blockingWythoff_two_pPositions.1
  have hf : ⌊Real.goldenRatio⌋₊ = 1 :=
    (Nat.floor_eq_iff Real.goldenRatio_pos.le).mpr
      ⟨by exact_mod_cast Real.one_lt_goldenRatio.le, by norm_num [Real.goldenRatio_lt_two]⟩
  exact Or.inr ⟨1, Or.inr (by simp [Real.goldenRatio_sq, Nat.floor_add_one Real.goldenRatio_pos.le,
    hf])⟩

-- In the game with two blocks, the first position outside the set on this axis
-- can reach precisely the three smaller positions, so the lower bound is sharp.
example : {q | wythoffTerminalMove 0 (0, 3) q ∧ q ∈ larssonSetThree}.ncard = 3 := by
  have hout : (0, 3) ∉ larssonSetThree := by
    rintro (h | ⟨n, h | h | h | h⟩) <;> simp [Prod.ext_iff] at h
    omega
  apply le_antisymm _ (blockingWythoff_three_pPositions.2 _ hout)
  have sub : {q | wythoffTerminalMove 0 (0, 3) q ∧ q ∈ larssonSetThree} ⊆
      ({(0, 0), (0, 1), (0, 2)} : Set (ℕ × ℕ)) := by
    rintro ⟨u, v⟩ ⟨⟨_, h | h | ⟨k, hk, hu, hv⟩⟩, _⟩ <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] <;> omega
  have bound := Set.ncard_insert_le ((0, 0) : ℕ × ℕ) ({(0, 1), (0, 2)} : Set (ℕ × ℕ))
  rw [Set.ncard_pair (by decide)] at bound
  exact (Set.ncard_le_ncard sub).trans bound

end MetaMathlibExt.BlockingWythoffTest
