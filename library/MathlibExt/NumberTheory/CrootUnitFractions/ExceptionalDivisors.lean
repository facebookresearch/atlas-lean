/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
import MathlibExt.NumberTheory.ErdosKacTruncation

/-!
# Exceptional squarefree divisors in a short window

The number of squarefree divisors of a positive integer is subpolynomial. For three
distinct integers `x,w,z`, a divisor of both `x` and `w*z` divides `(x-w)*(x-z)`.
The latter integer is nonzero and bounded in terms of the window diameter alone.
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem squarefree_divisor_card_le {m : ℕ} {F : Finset ℕ} (hm : 0 < m)
    (hF : ∀ d ∈ F, Squarefree d ∧ d ∣ m) : F.card ≤ 2 ^ m.primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn Nat.primeFactors
  · exact fun d hd ↦ mem_powerset.mpr (Nat.primeFactors_mono (hF d hd).2 hm.ne')
  · intro a ha b hb he
    simpa only [Nat.prod_primeFactors_of_squarefree (hF a ha).1,
      Nat.prod_primeFactors_of_squarefree (hF b hb).1] using
      congrArg (fun s : Finset ℕ ↦ ∏ p ∈ s, p) he

/-- For every positive integer `k` there exists `C` such that a family of distinct squarefree
divisors of any positive `m ≤ X^k` has cardinality at most `C * X`. -/
public theorem exists_squarefree_divisor_card_bound {k : ℕ} (hk : 0 < k) : ∃ C : ℕ,
    ∀ {X m : ℕ} {F : Finset ℕ}, 0 < m → m ≤ X ^ k →
      (∀ d ∈ F, Squarefree d ∧ d ∣ m) → F.card ≤ C * X := by
  let t := 2 ^ k
  refine ⟨2 ^ t, ?_⟩
  intro X m F hm hmX hF
  let G := m.primeFactors.filter (t ≤ ·)
  let S := m.primeFactors.filter (fun p ↦ ¬t ≤ p)
  have hG : t ^ G.card ≤ m := by
    have h := Nat.threshold_pow_card_large_primeFactors hm (Nat.cast_nonneg (α := ℝ) t)
    simpa only [G, Nat.cast_le, ← Nat.cast_pow] using h
  have hGX : 2 ^ G.card ≤ X := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    rw [← pow_mul, Nat.mul_comm]
    exact (pow_mul 2 k G.card).le.trans (hG.trans hmX)
  have hS : S.card ≤ t := by
    rw [← card_range t]
    exact card_le_card fun p hp ↦ mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have hsplit : G.card + S.card = m.primeFactors.card := card_filter_add_card_filter_not _
  refine (squarefree_divisor_card_le hm hF).trans ?_
  rw [← hsplit, Nat.add_comm, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hS) hGX

/-- At scale `B`, the number of distinct squarefree common divisors of `x` and `w*z` is
at most `C * B^5` with absolute `C`, if `x` differs from both `w` and `z` and each distance
is at most `B^105`. -/
public theorem exists_exceptional_divisor_bound : ∃ C : ℕ, ∀ (B : ℕ) (x w z : ℤ) (F : Finset ℕ),
    x ≠ w → x ≠ z → (x-w).natAbs ≤ B ^ 105 → (x-z).natAbs ≤ B ^ 105 →
    (∀ n ∈ F, Squarefree n ∧ (n : ℤ) ∣ x ∧ (n : ℤ) ∣ w*z) → F.card ≤ C * B ^ 5 := by
  obtain ⟨C, hC⟩ := exists_squarefree_divisor_card_bound (k := 42) (by decide)
  refine ⟨C, ?_⟩
  intro B x w z F hxw hxz hw hz hF
  let m := ((x - w) * (x - z)).natAbs
  have hm : 0 < m := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
    (mul_ne_zero (sub_ne_zero.mpr hxw) (sub_ne_zero.mpr hxz)))
  have hmB : m ≤ (B ^ 5) ^ 42 := by
    calc
      m = (x - w).natAbs * (x - z).natAbs := Int.natAbs_mul ..
      _ ≤ B ^ 105 * B ^ 105 := Nat.mul_le_mul hw hz
      _ = _ := by rw [← pow_add, ← pow_mul]
  apply hC hm hmB
  intro n hn
  obtain ⟨hsq, hnx, hnp⟩ := hF n hn
  have hd : (n : ℤ) ∣ (x - w) * (x - z) := by
    rw [show (x-w)*(x-z) = x*(x-w-z) + w*z by ring]
    exact dvd_add (hnx.mul_right _) hnp
  exact ⟨hsq, by simpa [m] using Int.natAbs_dvd_natAbs.mpr hd⟩

end MathlibExt.NumberTheory.CrootUnitFractions
