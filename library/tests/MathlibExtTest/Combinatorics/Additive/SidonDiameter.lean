/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SidonDiameter

private theorem isSidon_negTwo_one_five : (({-2, 1, 5} : Finset ℤ) : Set ℤ).IsSidon := by
  intro a ha b hb c hc d hd heq
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  omega

-- The integer set {-2, 1, 5} has cardinality 3 and diameter 7.
private theorem concrete_bound :
    ∃ C : ℝ, 0 ≤ C ∧ 3 ^ 2 - (199058 / 100000 : ℝ) * (3 * Real.sqrt 3) - C * 3 ≤ 7 := by
  obtain ⟨C, hC, hbound⟩ := Set.IsSidon.exists_card_sq_sub_le_max'_sub_min'
  have hne : ({-2, 1, 5} : Finset ℤ).Nonempty := ⟨-2, by simp⟩
  have hcard : ({-2, 1, 5} : Finset ℤ).card = 3 := by decide
  have hdiam : ({-2, 1, 5} : Finset ℤ).max' hne - ({-2, 1, 5} : Finset ℤ).min' hne = 7 := by
    decide +revert
  exact ⟨C, hC, by
    simpa only [hcard, hdiam, Nat.cast_ofNat, Int.cast_ofNat] using hbound _ hne isSidon_negTwo_one_five⟩

-- A repeated summand is allowed in a Sidon test. Here 0 + 2 = 1 + 1 is a collision.
private theorem arithmetic_progression_not_sidon : ¬ (({0, 1, 2} : Finset ℤ) : Set ℤ).IsSidon := by
  intro hs
  have h := hs 0 (by simp) 2 (by simp) 1 (by simp) 1 (by simp) (by decide)
  omega
