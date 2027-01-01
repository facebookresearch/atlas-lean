/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Uniform recurrence of Thue–Morse factors

Equal letters start equal aligned substitution blocks of every order. Arbitrarily far along
the word, a pair of consecutive aligned blocks corresponding to complementary letters
therefore contains a copy of any prescribed prefix.
-/

namespace MathlibExt.GroupTheory.JuschenkoMonod

open MetaMathlibExt

private theorem block_agree (k a b : ℕ) (hab : thueMorse a = thueMorse b) :
    ∀ i < 2 ^ k, thueMorse (a * 2 ^ k + i) = thueMorse (b * 2 ^ k + i) := by
  induction k with
  | zero =>
    intro i hi
    have hz : i = 0 := by simpa using hi
    simpa [hz] using hab
  | succ k ih =>
    intro i hi
    rw [pow_succ] at hi ⊢
    have h := ih (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · have hj (c : ℕ) : c * (2 ^ k * 2) + i = 2 * (c * 2 ^ k + i / 2) := by
        rw [← Nat.mul_assoc]; omega
      simpa only [hj, thueMorse_double] using h
    · have hj (c : ℕ) : c * (2 ^ k * 2) + i = 2 * (c * 2 ^ k + i / 2) + 1 := by
        rw [← Nat.mul_assoc]; omega
      simp only [hj, thueMorse_double_add_one, h]

/-- For every length `l` factor of the one-sided Thue–Morse word starting at `s`,
there is a single window length `M` such that every `M`-letter window contains that factor. -/
public theorem thueMorse_boundedGaps (s l : ℕ) : ∃ M : ℕ, ∀ j : ℕ,
    ∃ r : ℕ, r + l ≤ M ∧ ∀ i < l, thueMorse (j + r + i) = thueMorse (s + i) := by
  let k := s + l
  let d := 2 ^ k
  have hsize : s + l < d := Nat.lt_two_pow_self
  have hd : 0 < 2 * d := by omega
  refine ⟨4 * d, fun j => ?_⟩
  let q := j / (2 * d) + 1
  obtain ⟨b, hb, ht⟩ : ∃ b : ℕ, (b = 2 * q ∨ b = 2 * q + 1) ∧ thueMorse b = thueMorse 0 := by
    by_cases h : thueMorse (2 * q) = thueMorse 0
    · exact ⟨_, Or.inl rfl, h⟩
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [thueMorse_double] at h
      rw [thueMorse_double_add_one]
      cases hqbit : thueMorse q <;> cases hzbit : thueMorse 0 <;> simp_all
  have hm := Nat.div_add_mod j (2 * d)
  have hr := Nat.mod_lt j hd
  have hq : 2 * q * d = 2 * d * (j / (2 * d)) + 2 * d := by dsimp [q]; ring
  have hq' : (2 * q + 1) * d = 2 * q * d + d := Nat.succ_mul _ _
  have hbounds : j ≤ b * d ∧ b * d ≤ j + 3 * d := by rcases hb with rfl | rfl <;> omega
  refine ⟨b * d + s - j, by omega, fun i hi => ?_⟩
  rw [show j + (b * d + s - j) + i = b * d + (s + i) by omega]
  simpa only [Nat.zero_mul, Nat.zero_add] using block_agree k b 0 ht (s + i) (by omega)

end MathlibExt.GroupTheory.JuschenkoMonod
