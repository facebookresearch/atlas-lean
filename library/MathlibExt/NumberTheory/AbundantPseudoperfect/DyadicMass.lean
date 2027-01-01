/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbundantPseudoperfect.DenseBlock
import Mathlib.Tactic

/-!
# The reciprocal cost of one block

For `u ≥ 2 ^ 20` and primes in `[u ^ 20, (2 * u) ^ 20)`, a sparse block can
be omitted or a dense block supports an interval of its own. In the latter
case the next interval is discarded only if its relative width is small.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

variable {P : Finset ℕ} {u b l w : ℕ}

private lemma sparse_cost (hu : 0 < u) (hp : ∀ p ∈ P, u ^ 20 ≤ p)
    (hc : P.card ≤ u ^ 19) : (∑ p ∈ P, (1 : ℝ) / p) ≤ 1 / u := by
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℝ) / u ^ 20 := Finset.sum_le_sum fun p h ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp p h)
    _ = P.card * ((1 : ℝ) / u ^ 20) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (u : ℝ) ^ 19 * (1 / u ^ 20) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = 1 / u := by field_simp

private lemma restart_cost (hu : 0 < u) (hb : 0 < b) (hw : w * u ^ 20 < b) :
    (w : ℝ) / b ≤ 1 / u := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_left w (Nat.le_self_pow (by decide : 20 ≠ 0) u)).trans hw.le

/-- Suppose `u ≥ 2 ^ 20` and `P` consists of primes in `[u ^ 20, (2*u) ^ 20)`
coprime to `b > 0`. Given an interval of proper-divisor sums of `b`
starting at most at `b / (2*u) ^ 20`, assume its width is zero or
`b ≥ ((2*u) ^ 20) ^ 2`. Some positive divisor `a` of the combined product
has an interval of proper-divisor sums starting at most at `a / u ^ 20`.
Its width is zero or `a ≥ (u ^ 20) ^ 2`. Its relative width is at least
the old relative width plus the reciprocal sum over `P` minus `1/u`. -/
public theorem prepend (hu : 2 ^ 20 ≤ u)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p.Coprime b ∧ u ^ 20 ≤ p ∧ p < (2 * u) ^ 20)
    (hb : 0 < b) (ht : Cover b.properDivisors l w)
    (hl : l * (2 * u) ^ 20 ≤ b) (hs : w = 0 ∨ ((2 * u) ^ 20) ^ 2 ≤ b) :
    ∃ a L W : ℕ, a ∣ (∏ p ∈ P, p) * b ∧ 0 < a ∧ Cover a.properDivisors L W ∧
      L * u ^ 20 ≤ a ∧ (W = 0 ∨ (u ^ 20) ^ 2 ≤ a) ∧
      (w : ℝ) / b + (∑ p ∈ P, (1 : ℝ) / p) ≤ (W : ℝ) / a + 1 / u := by
  have hu' : 16 ≤ u := by omega
  have hu0 : 0 < u := by omega
  have hstep : 2 * u ^ 20 ≤ (2 * u) ^ 20 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have hstep' : u ^ 20 ≤ (2 * u) ^ 20 := by omega
  by_cases hc : u ^ 19 ≤ P.card
  · have hprime : ∀ p ∈ P, Nat.Prime p := fun p h ↦ (hp p h).1
    have ha : (u ^ 20) ^ 2 ≤ ∏ p ∈ P, p := by
      have := Nat.le_self_pow (by decide : 19 ≠ 0) u
      refine (Nat.pow_le_pow_right (by positivity) (show 2 ≤ P.card by omega)).trans ?_
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun p h ↦ (hp p h).2.2.1)
    have ha0 : 0 < ∏ p ∈ P, p := lt_of_lt_of_le (by positivity) ha
    by_cases hw : b ≤ w * u ^ 20
    · have hwide : (2 * u) ^ 20 ≤ w := by
        have hbig := hs.resolve_left (by intro h; rw [h, zero_mul] at hw; omega)
        apply Nat.le_of_mul_le_mul_right _ (show 0 < u ^ 20 by positivity)
        exact (Nat.mul_le_mul_left _ hstep').trans (by rw [← sq]; exact hbig.trans hw)
      have hl' : 2 * u ^ 20 * l ≤ b := by
        rw [mul_comm _ l]
        exact (Nat.mul_le_mul_left l hstep).trans hl
      obtain ⟨L, W, hcov, hL, hW⟩ := merge (P := P) hb ht hl' hw (by
        intro p h
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hp p h
        exact ⟨h₁, h₂, h₃, h₄.le.trans hwide⟩)
      exact ⟨_, L, W, dvd_refl _, Nat.mul_pos ha0 hb, hcov, hL,
        Or.inr (ha.trans (Nat.le_mul_of_pos_right _ hb)), hW.trans (le_add_of_nonneg_right
          (by positivity))⟩
    · have hub : (2 * u) ^ 20 ≤ u ^ 21 := by
        rw [mul_pow, pow_succ' u 20]
        exact Nat.mul_le_mul_right _ hu
      obtain ⟨L, W, hcov, hL, hW⟩ := dense_interval hu' hprime (by
        intro p h
        exact ⟨(hp p h).2.2.1, (hp p h).2.2.2.le.trans hub⟩) hc
      refine ⟨_, L, W, dvd_mul_right _ _, ha0, hcov, hL, Or.inr ha, ?_⟩
      rw [add_comm]
      exact add_le_add hW (restart_cost hu0 hb (lt_of_not_ge hw))
  · refine ⟨b, l, w, dvd_mul_left _ _, hb, ht, (Nat.mul_le_mul_left l hstep').trans hl,
      hs.imp_right (fun h ↦ (Nat.pow_le_pow_left hstep' _).trans h), ?_⟩
    exact add_le_add le_rfl (sparse_cost hu0 (fun p h ↦ (hp p h).2.2.1) (le_of_not_ge hc))

end MathlibExt.NumberTheory.AbundantPseudoperfect
