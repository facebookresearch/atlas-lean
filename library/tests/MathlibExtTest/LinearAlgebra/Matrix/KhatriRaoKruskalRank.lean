/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KhatriRaoKruskalRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.ZMod

open Matrix Finset

namespace KhatriRaoKruskalRankTest

-- These are all three nonzero vectors of the binary plane. Every pair is independent,
-- but the sum of the three columns is zero.
private def A : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 1]

private lemma pairs : ∀ S : Finset (Fin 3), S.card = 2 → ∀ c : S → ZMod 2,
    ∑ j : S, c j • A.col j.val = 0 → ∀ j, c j = 0 := by decide

private lemma triple : ∑ j : (univ : Finset (Fin 3)), (1 : ZMod 2) • A.col j.val = 0 := by decide

private lemma rank_two : A.kruskalRank = 2 := by
  classical
  let q (k : ℕ) := ∀ S : Finset (Fin 3), S.card = k →
    LinearIndependent (ZMod 2) (fun i : S ↦ A.col i.val)
  have small : 2 ≤ A.kruskalRank := Nat.le_findGreatest (by decide)
    (fun S hS ↦ Fintype.linearIndependent_iff.mpr (pairs S hS))
  have big : A.kruskalRank ≤ 3 := Nat.findGreatest_le _
  by_contra! h
  have h3 : A.kruskalRank = 3 := by omega
  have h0 : q 0 := by
    intro S hs; obtain rfl : S = ∅ := card_eq_zero.mp hs; exact linearIndependent_empty_type
  have htop : q A.kruskalRank := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hall := htop univ (by simp [h3])
  have hone := Fintype.linearIndependent_iff.mp hall (fun _ ↦ 1) triple ⟨0, mem_univ _⟩
  exact one_ne_zero hone

-- The gain is strict for both factors: the three columnwise squares are independent.
example : (A.khatriRao A).kruskalRank = 3 ∧
    LinearIndependent (ZMod 2) (fun j : (univ : Finset (Fin 3)) ↦ (A.khatriRao A).col j.val) := by
  classical
  have h := kruskalRank_khatriRao A A (by rw [rank_two]; decide) (by rw [rank_two]; decide)
  have hc : (A.khatriRao A).kruskalRank ≤ 3 := Nat.findGreatest_le _
  have h3 : min (Fintype.card (Fin 3)) (A.kruskalRank + A.kruskalRank - 1) = 3 := by
    simp [rank_two]
  have hlow := h.1
  rw [h3] at hlow
  exact ⟨le_antisymm hc hlow, h.2 univ (by simp [rank_two])⟩

-- A zero second factor destroys all column information. With the same rank-two A, the
-- claimed lower bound would be one rather than zero if positivity of k_B were dropped.
example : (A.khatriRao (0 : Matrix (Fin 1) (Fin 3) (ZMod 2))).kruskalRank = 0 ∧
    A.kruskalRank = 2 := by
  classical
  refine ⟨Nat.findGreatest_eq_zero_iff.mpr ?_, rank_two⟩
  intro k hk hle hall
  obtain ⟨S, _, hcard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 3))) (by simpa using hle)
  obtain ⟨j, hj⟩ := card_pos.mp (hcard ▸ hk : 0 < S.card)
  have hne := (hall S hcard).ne_zero (⟨j, hj⟩ : S)
  apply hne
  funext ij; simp [khatriRao, Matrix.col]

-- The cap in the definition rules out vacuous independence claims above the column count.
example {I K : Type*} [Field K] (B : Matrix I (Fin 0) K) : B.kruskalRank = 0 := by
  classical
  exact Nat.le_zero.mp (show B.kruskalRank ≤ 0 from Nat.findGreatest_le _)

end KhatriRaoKruskalRankTest
