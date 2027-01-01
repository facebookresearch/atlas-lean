/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.AuditBlocks
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Conditions
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two reciprocal estimates in the middle range

For an allowed prime between 1024 inclusive and 262144 exclusive,
the order of two divides the odd exponent used in the test. One of
the two factors in this division is below 512. The search over odd
divisors up to 511 therefore tests the order itself in one of the two
positions. The sum of nonnegative weights can include extra terms.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset

/-- For positive integers `a` and `b`, rounding `a / b` upward and
dividing by `a` bounds `1 / b` from above, by `Nat.lt_div_mul_add`. -/
theorem round_inverse {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 / (b : ℝ) ≤ (↑((a - 1) / b + 1 : ℕ) : ℝ) / a := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h := Nat.lt_div_mul_add (a := a - 1) hb
  have le : a ≤ ((a - 1) / b + 1) * b := by rw [Nat.add_mul, one_mul]; omega
  exact_mod_cast le

namespace Mid

variable {p m d r e : ℕ}

private theorem test_pair (hd : d ∣ m) (ho : Odd d) (hlt : d < 2 * r) :
    max (hit p d) (hit p (m / d)) ≤ check p m r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [check]
    by_cases h : d < 2 * r
    · split
      · exact (ih h).trans (le_max_right _ _)
      exact ih h
    have e : d = 2 * r + 1 := by obtain ⟨i, hi⟩ := ho; omega
    subst d
    rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hd)]
    exact le_max_left _ _

private theorem test_divisor (hm : Odd m) (hl : m < 262144) (hd : e ∣ m) :
    hit p e ≤ check p m 256 := by
  by_cases h : e < 512
  · exact (le_max_left _ _).trans (test_pair hd (hm.of_dvd_nat hd) h)
  have hq : m / e < 512 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < e)]
    omega
  have h' := Nat.div_dvd_of_dvd hd
  have le := test_pair (p := p) (r := 256) h' (hm.of_dvd_nat h') hq
  rw [Nat.div_div_self hd (by obtain ⟨i, hi⟩ := hm; omega)] at le
  exact (le_max_right _ _).trans le

private theorem wheel (hp : p.Prime) (hlo : 1024 ≤ p) : Nat.gcd p 100280245065 = 1 := by
  change Nat.Coprime p (3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31)
  repeat' apply Nat.Coprime.mul_right
  all_goals exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

private theorem term_bounds (hp : Allowed p) (hlo : 1024 ≤ p) (hi : p < 262144) :
    1 / ((p : ℝ) * orderOf (2 : ZMod p)) ≤ (term p).1 / (10 ^ 12 : ℝ) ∧
      1 / ((p : ℝ) - 1) ≤ (term p).2 / (10 ^ 8 : ℝ) := by
  let e := orderOf (2 : ZMod p)
  let m := (p - 1) / Nat.gcd (p - 1) 262144
  have he : 0 < e := by
    obtain ⟨i, hi⟩ := hp.odd
    unfold e
    omega
  have crit : e ∣ m ∧ Odd m ∧ 2 ^ m % p = 1 := powCriterion (B := 18) hp hi
  have ht : term p = (check p m 256, (10 ^ 8 - 1) / (p - 1) + 1) := by
    have test : (p % 8 == 1 || p % 8 == 7) = true := by simpa using hp.residue
    simp [term, hlo, test, wheel hp.prime hlo,
      ← show m = (p - 1) / Nat.gcd (p - 1) 262144 from rfl, crit.2.2]
  rw [ht]
  constructor
  · have hm : m < 262144 := (Nat.div_le_self _ _).trans_lt (by omega)
    have h := test_divisor (p := p) crit.2.1 hm crit.1
    rw [hit, ite_eq_left ((order_dvd_iff hp.prime.one_lt).mp (dvd_refl e))] at h
    have hr := round_inverse (a := 10 ^ 12) (by decide) (Nat.mul_pos hp.prime.pos he)
    have le : (1 : ℝ) / ↑(p * e) ≤ (check p m 256 : ℝ) / ↑(10 ^ 12 : ℕ) :=
      hr.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using le
  have hr := round_inverse (a := 10 ^ 8) (by decide) (show 0 < p - 1 by omega)
  simpa only [Nat.cast_sub hp.prime.one_lt.le, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hr

private theorem sum_audit (p n : ℕ) : ∑ i ∈ Ico p (p + 2 ^ n), term i = audit p n := by
  induction n generalizing p with
  | zero => rw [pow_zero, Nat.Ico_succ_singleton, sum_singleton, audit]
  | succ n ih =>
    rw [audit, ← ih, ← ih, sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      pow_succ]
    congr 2
    omega

end Mid

/-- For any set of allowed primes in `[1024, 262144)`, the sum of
`1 / (p * l)` with `l` the order of two at `p` is below `271 / 1000000`.
The sum of `1 / (p - 1)` is below `1701 / 10000`. -/
theorem middle_bounds (s : Finset ℕ)
    (hs : ∀ p ∈ s, Allowed p ∧ 1024 ≤ p ∧ p < 262144) :
    (∑ p ∈ s, 1 / ((p : ℝ) * orderOf (2 : ZMod p))) < 271 / 1000000 ∧
    (∑ p ∈ s, 1 / ((p : ℝ) - 1)) < 1701 / 10000 := by
  have hsub : s ⊆ Ico 0 (0 + 2 ^ 18) := fun p hp =>
    mem_Ico.mpr ⟨Nat.zero_le _, (hs p hp).2.2⟩
  have hsum := (Mid.sum_audit 0 18).trans Mid.midTotal
  have h (p : ℕ) (hp : p ∈ s) :=
    Mid.term_bounds (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2
  constructor
  · refine lt_of_le_of_lt (sum_le_sum fun p hp => (h p hp).1) ?_
    rw [← sum_div, ← Nat.cast_sum]
    have hle : (∑ p ∈ s, (Mid.term p).1) ≤ 270656145 := by
      refine (sum_le_sum_of_subset hsub).trans ?_
      rw [← Prod.fst_sum, hsum]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hle) (by positivity)) ?_
    norm_num
  refine lt_of_le_of_lt (sum_le_sum fun p hp => (h p hp).2) ?_
  rw [← sum_div, ← Nat.cast_sum]
  have hle : (∑ p ∈ s, (Mid.term p).2) ≤ 17007463 := by
    refine (sum_le_sum_of_subset hsub).trans ?_
    rw [← Prod.snd_sum, hsum]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hle) (by positivity)) ?_
  norm_num

end MathlibExt.NumberTheory.EvenPseudoprimeSum
