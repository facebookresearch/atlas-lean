/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Egyptian fractions by binary remainders

Assume $0 < a < b$ are integers. Let $P$ be the largest power of two at most $b$.
Divide $aP$ by $b$. Both the quotient and
the remainder are less than $2P$, so their binary expansions give sums of distinct reciprocal
powers of two after division by $P$. The remainder terms are then scaled by $1/b$.

## References

* D. Eppstein, *Algorithms for Egyptian Fractions*, Methods Based on the Binary Number System,
  [The Binary Remainder Method](https://ics.uci.edu/~eppstein/numth/egypt/binary.html).
-/

namespace MathlibExt.NumberTheory

open Finset

private lemma dyadic (k n : ℕ) (hn : n < 2 * 2 ^ k) : ∃ S : Finset ℕ,
    (∀ d ∈ S, ∃ i ≤ k, d = 2 ^ i) ∧ ∑ d ∈ S, (1 : ℚ) / d = n / (2 : ℚ) ^ k := by
  induction k generalizing n with
  | zero =>
    have h : n = 0 ∨ n = 1 := by simp only [pow_zero, mul_one] at hn; omega
    rcases h with rfl | rfl
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ _
    obtain ⟨S, hs, he⟩ := ih (n / 2) (by rw [hpow] at hn; omega)
    have hsub (d : ℕ) (hd : d ∈ S) : ∃ i ≤ k + 1, d = 2 ^ i := by
      obtain ⟨i, hi, h⟩ := hs d hd; exact ⟨i, by omega, h⟩
    have hfrac : (n : ℚ) / 2 ^ (k + 1) =
        (n / 2 : ℕ) / (2 : ℚ) ^ k + (n % 2 : ℕ) / (2 : ℚ) ^ (k + 1) := by
      have hnat : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod ..).symm
      have hq : (n:ℚ) = 2 * (n / 2 : ℕ) + (n % 2 : ℕ) := by exact_mod_cast hnat
      rw [pow_succ]; field_simp; linarith
    by_cases h : n % 2 = 0
    · exact ⟨S, hsub, by rw [hfrac, h]; simpa using he⟩
    · have hodd : n % 2 = 1 := by omega
      have hnot : 2 ^ (k + 1) ∉ S := by
        intro H; obtain ⟨i, hi, he⟩ := hs _ H
        have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : i < k + 1); omega
      refine ⟨insert (2 ^ (k + 1)) S, ?_, ?_⟩
      · intro d hd; rcases mem_insert.mp hd with rfl | hd
        · exact ⟨_, le_rfl, rfl⟩
        · exact hsub d hd
      · rw [sum_insert hnot, he, hfrac, hodd]; push_cast; ring

/-- **Binary-remainder Egyptian expansion.** For $0<a<b$, the fraction $a/b$ is the sum of
reciprocals of distinct positive integers at most $b^2$. Every denominator in the expansion
is either a power of two or $b$ times a power of two.

Source: D. Eppstein, *Algorithms for Egyptian Fractions*, Methods Based on the Binary Number
System, The Binary Remainder Method, quotient-remainder construction and denominator bound,
<https://ics.uci.edu/~eppstein/numth/egypt/binary.html>. -/
public theorem exists_egyptian_binary_remainder (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ≤ b ^ 2 ∧ ∃ i : ℕ, d = 2 ^ i ∨ d = b * 2 ^ i) ∧
      ∑ d ∈ S, (1 : ℚ) / d = a / (b : ℚ) := by
  classical
  have hb := ha.trans hab
  let k := Nat.log 2 b
  let P := 2 ^ k
  have hP : P ≤ b := Nat.pow_log_le_self 2 hb.ne'
  have hPl : 0 < P := pow_pos (by decide) _
  have hnext : b < 2 * P := by
    simpa [P, k, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  let s := (a * P) / b
  let r := (a * P) % b
  have hdecomp : b * s + r = a * P := Nat.div_add_mod ..
  have hrem : r < b := Nat.mod_lt _ hb
  have hquo : s < P := (Nat.div_lt_iff_lt_mul hb).mpr
    (by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right hab hPl)
  obtain ⟨A, hA, hsumA⟩ := dyadic k s (by change s < 2 * P; omega)
  have propA d (hd : d ∈ A) : 0 < d ∧ d ≤ b ^ 2 ∧ ∃ i : ℕ, d = 2 ^ i ∨ d = b * 2 ^ i := by
    obtain ⟨i, hi, rfl⟩ := hA d hd
    exact ⟨by positivity, (Nat.pow_le_pow_right (by decide) hi).trans
      (hP.trans (Nat.le_self_pow (by decide) b)), ⟨i, Or.inl rfl⟩⟩
  have hsums : ∑ d ∈ A, (1:ℚ) / d = s / (P:ℚ) := by simpa [P] using hsumA
  by_cases h : P = b
  · have hsb : s = a := by dsimp [s]; rw [h, Nat.mul_div_cancel _ hb]
    exact ⟨A, propA, by rw [hsums, hsb, h]⟩
  obtain ⟨B, hB, hsumB⟩ := dyadic k r (hrem.trans hnext)
  let C := B.image (b * ·)
  have hdis : Disjoint A C := by
    apply disjoint_left.mpr
    intro d hd hc
    obtain ⟨i, hi, rfl⟩ := hA d hd
    obtain ⟨e, he, heq⟩ := mem_image.mp hc
    obtain ⟨j, _, rfl⟩ := hB e he
    have hu : 2 ^ i ≤ P := Nat.pow_le_pow_right (by decide) hi
    have hl := Nat.le_mul_of_pos_right b (pow_pos (by decide : 0 < 2) j)
    omega
  refine ⟨A ∪ C, ?_, ?_⟩
  · intro d hd; rcases mem_union.mp hd with h | h
    · exact propA _ h
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h; obtain ⟨i, hi, rfl⟩ := hB e he
      exact ⟨by positivity, (show b * 2 ^ i ≤ b * b from Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (by decide) hi).trans hP)).trans_eq (pow_two b).symm, i, Or.inr rfl⟩
  · rw [sum_union hdis, hsums, sum_image (fun i _ j _ hij ↦ Nat.eq_of_mul_eq_mul_left hb hij)]
    have hsum : ∑ i ∈ B, (1:ℚ) / (b * i:ℕ) = (∑ i ∈ B, (1:ℚ) / i) / b := by
      simp only [div_eq_mul_inv, sum_mul, Nat.cast_mul, mul_inv_rev, one_mul]
    rw [hsum, hsumB]
    change (s:ℚ) / P + (r / (2:ℚ) ^ k) / b = _
    have he : (b:ℚ) * s + r=a * (P:ℚ) := by exact_mod_cast hdecomp
    have hpr : (P:ℚ) = 2 ^ k := by simp [P]
    rw [← hpr]; field_simp; nlinarith

end MathlibExt.NumberTheory
