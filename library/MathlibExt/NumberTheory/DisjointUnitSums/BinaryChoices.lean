/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.SignedReciprocals
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Replacing multiplicities by powers of two

Work modulo an odd prime. For coefficients from zero through `2^J` on
inverses of odd natural numbers, use binary digits to replace multiplicities
with distinct denominators. Scaling the target first absorbs the common
power of two.
-/

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset

variable {p J : ℕ} [Fact p.Prime]

/-- A set bit of a natural `a ≤ 2^J` has index at most `J` by
`Nat.two_pow_le_of_mem_bitIndices`. -/
private theorem bit_le {a i : ℕ} (ha : a ≤ 2 ^ J) (hi : i ∈ a.bitIndices.toFinset) : i ≤ J := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)).trans ha

private def digits (J m a : ℕ) :=
  a.bitIndices.toFinset.image fun i => m * 2 ^ (J - i)

private theorem digits_sum (hp : (2 : ZMod p) ≠ 0) {m a : ℕ} (hm : ¬2 ∣ m) (ha : a ≤ 2 ^ J) :
    (2 : ZMod p) ^ J * ∑ n ∈ digits J m a, (n : ZMod p)⁻¹ = a * (m : ZMod p)⁻¹ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm (h ▸ dvd_zero _))
  have hi : Set.InjOn (fun i => m * 2 ^ (J - i)) (↑a.bitIndices.toFinset) := by
    intro i hi j hj e
    have h := Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_left hm0 e)
    have := bit_le ha hi
    have := bit_le ha hj
    omega
  have he : (a : ZMod p) = ∑ i ∈ a.bitIndices.toFinset, (2 : ZMod p) ^ i := by
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ZMod p) (sum_toFinset_bitIndices_two_pow a).symm
  rw [digits, sum_image hi, mul_sum, he, sum_mul]
  refine sum_congr rfl fun i h => ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel (bit_le ha h), pow_add]
  field_simp

private theorem odd_part {m n i j : ℕ} (hm : ¬2 ∣ m) (hn : ¬2 ∣ n)
    (e : m * 2 ^ i = n * 2 ^ j) : m = n := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have h := congrArg (fun a : ℕ => a.factorization 2) e
  simp only [Nat.factorization_mul hm0 (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0)),
    Nat.factorization_mul hn0 (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0)), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm,
    Nat.factorization_eq_zero_of_not_dvd hn, Finsupp.single_eq_same, zero_add] at h
  subst j
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) e

/-- For an odd prime `p`, suppose a finite set `M` of odd natural numbers gives
all residues as sums of inverses modulo `p` with coefficients between zero and
`2^J`. Then each residue is a sum of inverses of distinct numbers `m * 2^j`,
where `m ∈ M` and `0 ≤ j ≤ J`. Inversion is taken in the field, with `0⁻¹ = 0`. -/
public theorem binary_cover (hp : (2 : ZMod p) ≠ 0) (M : Finset ℕ) (hm : ∀ m ∈ M, ¬2 ∣ m)
    (hc : ∀ x : ZMod p, ∃ f : ℕ → ℕ, (∀ m, f m ≤ 2 ^ J) ∧
      ∑ m ∈ M, (f m : ZMod p) * (m : ZMod p)⁻¹ = x) (x : ZMod p) :
    ∃ S : Finset ℕ, (∀ n ∈ S, ∃ m ∈ M, ∃ j ≤ J, n = m * 2 ^ j) ∧
      ∑ n ∈ S, (n : ZMod p)⁻¹ = x := by
  obtain ⟨f, hf, he⟩ := hc (2 ^ J * x)
  let D (m : ℕ) := digits J m (f m)
  have hd : (↑M : Set ℕ).PairwiseDisjoint D := by
    intro m h₁ n h₂ hmn
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, hj⟩ := mem_image.mp hb
    exact hmn (odd_part (hm m h₁) (hm n h₂) hj.symm)
  refine ⟨M.biUnion D, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, h, h'⟩ := mem_biUnion.mp hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp h'
    exact ⟨m, h, _, Nat.sub_le _ _, rfl⟩
  · apply mul_left_cancel₀ (pow_ne_zero J hp)
    rw [sum_biUnion hd, mul_sum, ← he]
    exact sum_congr rfl fun m h => digits_sum hp (hm m h) (hf m)

end MathlibExt.NumberTheory.DisjointUnitSums
