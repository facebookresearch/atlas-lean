/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.OddDescent
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.Positivity

/-!
# Binary expansion with a lower bound on the denominators

For a natural numerator below `2^(b+1)`, reversing the binary positions supplies
divisors of `2^b`. A bound on the numerator times the prescribed start gives the
strict lower bound on the selected denominators.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

/-- If `a < 2^(b+1)` and `t*a < 2^b`, reversing the indices in
`Nat.sum_map_two_pow_bitIndices` gives distinct dyadic divisors of `2^b` above `t`
whose complementary divisors sum to `a`. -/
theorem binary_divisors {a b t : ℕ} (ha : a < 2 ^ (b + 1)) (ht : t * a < 2 ^ b) :
    ∃ s : Finset ℕ, (∀ n ∈ s, t < n ∧ n ∣ 2 ^ b ∧ ∃ j : ℕ, n = 2 ^ j) ∧
      ∑ n ∈ s, 2 ^ b / n = a := by
  let f (i : ℕ) := 2 ^ (b - i)
  have hi (i : ℕ) (h : i ∈ a.bitIndices.toFinset) : 2 ^ i ≤ a ∧ i ≤ b := by
    have hle := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h)
    exact ⟨hle, Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hle.trans_lt ha))⟩
  have he (i : ℕ) (h : i ∈ a.bitIndices.toFinset) : 2 ^ b = 2 ^ i * f i := by
    rw [show f i = 2 ^ (b - i) from rfl, ← pow_add, Nat.add_sub_of_le (hi i h).2]
  refine ⟨a.bitIndices.toFinset.image f, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, h, rfl⟩ := mem_image.mp hn
    refine ⟨?_, dvd_of_mul_left_eq _ (he i h).symm, b - i, rfl⟩
    have hlt := (Nat.mul_le_mul_left t (hi i h).1).trans_lt ht
    rw [he i h, mul_comm] at hlt
    exact lt_of_mul_lt_mul_left' hlt
  · have hinj : Set.InjOn f ↑a.bitIndices.toFinset := by
      intro i h j k e
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) e
      have := (hi i h).2
      have := (hi j k).2
      omega
    rw [sum_image hinj]
    calc
      _ = ∑ i ∈ a.bitIndices.toFinset, 2 ^ i := by
        refine sum_congr rfl fun i h => Nat.div_eq_of_eq_mul_left ?_ (he i h)
        unfold f
        positivity
      _ = a := by rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]

/-- If `t` is positive and a positive rational `r` satisfies `t*r < 1` and is cleared
by `2^b`, it is a sum of distinct reciprocals of powers of two in `(t,2^b]`. -/
theorem dyadic_finish {r : ℚ} {t b : ℕ} (ht : 0 < t) (hr : 0 < r)
    (hsmall : (t : ℚ) * r < 1) (hz : ∃ z : ℤ, (↑(2 ^ b : ℕ) : ℚ) * r = z) :
    ∃ s : Finset ℕ, (∀ n ∈ s, t < n ∧ n ≤ 2 ^ b ∧ ∃ j : ℕ, n = 2 ^ j) ∧
      ∑ n ∈ s, (1 : ℚ) / n = r := by
  obtain ⟨z, hz⟩ := hz
  have hz' : (0 : ℚ) < z := hz ▸ by positivity
  have he : (↑(2 ^ b : ℕ) : ℚ) * r = z.toNat := by
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hz'.le)]
  have h : t * z.toNat < 2 ^ b := by
    have hp : (0 : ℚ) < ↑(2 ^ b : ℕ) := by positivity
    have hl := mul_lt_mul_of_pos_left hsmall hp
    rw [mul_left_comm, he, mul_one] at hl
    exact_mod_cast hl
  have ha : z.toNat < 2 ^ (b + 1) :=
    ((Nat.le_mul_of_pos_left _ ht).trans_lt h).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))
  obtain ⟨s, hs, hsum⟩ := binary_divisors ha h
  refine ⟨s, fun n hn => ?_, ?_⟩
  · obtain ⟨hl, hd, hj⟩ := hs n hn
    exact ⟨hl, Nat.le_of_dvd (by positivity) hd, hj⟩
  · apply mul_left_cancel₀ (by positivity : (↑(2 ^ b : ℕ) : ℚ) ≠ 0)
    rw [clear_sum (fun n hn => (hs n hn).2.1), ← Nat.cast_sum, hsum, Int.cast_natCast, he]

end MathlibExt.NumberTheory.EgyptianLeastStart
