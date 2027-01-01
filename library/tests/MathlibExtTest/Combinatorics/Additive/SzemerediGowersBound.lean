/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SzemerediGowersBound

import Mathlib.Tactic

/-!
# Tests for Gowers's bound for Szemerédi's theorem

The theorem applies to a sufficiently long full interval and, at density `1 / 2`, to one of the two
classes of every two-colouring of `{1, …, N}`.
-/

open Finset MathlibExt.Combinatorics.Additive.GowersUniformityWanted

namespace MathlibExtTest.Combinatorics.Additive.SzemerediGowersBound

-- Apply the theorem to a sufficiently long full interval.
example (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (k : ℕ) (hk : 0 < k) :
    ∃ N a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Icc 1 N := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ ((2 : ℝ) ^ (δ⁻¹ ^ (2 ^ (2 ^ (k + 9)) : ℕ))))
  refine ⟨N, szemeredi_gowers_bound δ hδ hδ' k hk N hN (Icc 1 N) Subset.rfl ?_⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact mul_le_of_le_one_left (Nat.cast_nonneg N) (by linarith)

-- For `N` as large as the theorem asks at density `1 / 2`, every two-colouring of `{1, …, N}` has
-- a monochromatic progression of length `k`.
example (k : ℕ) (hk : 0 < k) (N : ℕ)
    (hN : (2 : ℝ) ^ ((2 : ℝ) ^ ((1 / 2 : ℝ)⁻¹ ^ (2 ^ (2 ^ (k + 9)) : ℕ))) ≤ N) (c : ℕ → Bool) :
    ∃ b : Bool, ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Icc 1 N ∧ c (a + i * d) = b := by
  have key (b : Bool) (hb : (1 / 2 : ℝ) * N ≤ ((Icc 1 N).filter fun n => c n = b).card) :
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Icc 1 N ∧ c (a + i * d) = b := by
    obtain ⟨a, d, hd, h⟩ := szemeredi_gowers_bound (1 / 2) (by norm_num) le_rfl k hk N hN _
      (filter_subset _ _) hb
    exact ⟨a, d, hd, fun i hi => mem_filter.mp (h i hi)⟩
  have hsum : (((Icc 1 N).filter fun n => c n = true).card : ℝ) +
      ((Icc 1 N).filter fun n => c n = false).card = N := by
    have h := card_filter_add_card_filter_not (s := Icc 1 N) (fun n => c n = true)
    simp only [Bool.not_eq_true, Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  rcases le_total ((1 / 2 : ℝ) * N) ((Icc 1 N).filter fun n => c n = true).card with h | h
  · exact ⟨true, key _ h⟩
  · exact ⟨false, key _ (by linarith)⟩

end MathlibExtTest.Combinatorics.Additive.SzemerediGowersBound
