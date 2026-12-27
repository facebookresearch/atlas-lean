/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeDensityHurwitzNormValuationsIn

/-!
# Density formulas for specific exponent sets
-/

open MetaMathlibExt

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
/-- `S(N)`: nonzero Hurwitz quaternions of norm at most `N`. -/
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)
set_option quotPrecheck false in
/-- `S(G)`: Hurwitz quaternions whose norm lies in `G ⊆ ℕ`. -/
local notation "𝐒ᴳ" G:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ ∃ n ∈ G, Quaternion.normSq q = ((n : ℕ) : ℚ)
set_option quotPrecheck false in
/-- The density ratio `|A ∩ S(N)| / |S(N)|`. -/
local notation "ρ" A:max N:max =>
  ((Set.ncard (A ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))

private theorem pair_sum {a : ℕ} (ha : a ≠ 0) (f : ({0, a} : Set ℕ) → ℝ) :
    ∑' k, f k = f ⟨0, by simp⟩ + f ⟨a, by simp⟩ := by
  let i : ({0, a} : Set ℕ) := ⟨0, by simp⟩
  let j : ({0, a} : Set ℕ) := ⟨a, by simp⟩
  have hij : i ≠ j := fun h => ha (congrArg Subtype.val h.symm)
  rw [tsum_eq_sum (s := {i, j}), Finset.sum_pair hij]
  intro k hk
  rcases Set.mem_insert_iff.mp k.property with h | h
  · exact (hk (Finset.mem_insert.mpr (.inl (Subtype.ext h)))).elim
  · exact (hk (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
      (Subtype.ext (Set.mem_singleton_iff.mp h)))))).elim

-- Squarefree norms.
example : Filter.Tendsto
    (fun N : ℕ => ρ (𝐒ᴳ {n : ℕ | 0 < n ∧ ∀ p : ℕ, p.Prime → n.factorization p ≤ 1}) N)
    Filter.atTop (nhds (6 / Real.pi ^ 2 * (1 + 1 / 4) *
      ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
        (1 + 1 / (p : ℝ) - 1 / (p : ℝ) * (1 + 1 / (p : ℝ) ^ 2)))) := by
  have he (k : ℕ) : k = 0 ∨ k = 1 ↔ k ≤ 1 := by omega
  have ht := density_hurwitz_norm_valuations_in {0, 1}
  simp only [pair_sum (show 1 ≠ (0 : ℕ) by decide)] at ht
  norm_num only [mul_zero, mul_one, pow_zero, pow_one, div_one,
    Set.mem_insert_iff, Set.mem_singleton_iff, he] at ht ⊢
  exact ht

-- Squares of squarefree norms.
example : Filter.Tendsto
    (fun N : ℕ => ρ (𝐒ᴳ {n : ℕ | 0 < n ∧ ∀ p : ℕ, p.Prime →
      n.factorization p = 0 ∨ n.factorization p = 2}) N)
    Filter.atTop (nhds (6 / Real.pi ^ 2 * (1 + 1 / 16) *
      ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
        (1 + 1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) * (1 + 1 / (p : ℝ) ^ 4)))) := by
  have ht := density_hurwitz_norm_valuations_in {0, 2}
  simp only [pair_sum (show 2 ≠ (0 : ℕ) by decide)] at ht
  norm_num only [mul_zero, mul_one, pow_zero, pow_one, div_one,
    Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
  exact ht

-- No integer has exponent one at every prime, so this product vanishes.
example : (∏' p : {p : ℕ // p.Prime ∧ 2 < p},
    (1 / (p : ℝ) - 1 / (p : ℝ) * (1 / (p : ℝ) ^ 2))) = 0 := by
  have ht := density_hurwitz_norm_valuations_in {1}
  have he (n : ℕ) : ¬∀ p : ℕ, p.Prime → n.factorization p ∈ ({1} : Set ℕ) := by
    intro hn
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + 1)
    have hh := hn p hprime
    rw [Nat.factorization_eq_zero_of_lt (show n < p from hp)] at hh
    simp at hh
  have hs (f : ({1} : Set ℕ) → ℝ) : ∑' k, f k = f ⟨1, rfl⟩ := by simp
  simp only [he, and_false, Set.mem_empty_iff_false, false_and, exists_false,
    Set.ofPred_false, Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_div, hs,
    pow_one, mul_one] at ht
  have hz := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0 : ℝ)))
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)
