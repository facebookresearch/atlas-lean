/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.PrimeObstruction
import Mathlib.NumberTheory.Bertrand

/-!
# A forbidden prime start near the logarithmic scale

For `N > 1`, a representation of one with distinct denominators of prime minimum
`p` and height at most `N` would give `log N ≤ 10⌊N/p⌋`. Use Bertrand's postulate
to find a prime violating this bound.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Real

/-- A representation of one with distinct denominators of prime minimum `p` and height
at most `N` satisfies `p log N ≤ 10 N`, by `prime_obstruction` and
`Chebyshev.psi_le_const_mul_self`. -/
theorem prime_start_le {p N : ℕ} {s : Finset ℕ} (hp : p.Prime) (hps : p ∈ s)
    (hs : ∀ n ∈ s, p ≤ n ∧ n ≤ N) (he : ∑ n ∈ s, (1 : ℚ) / n = 1) :
    (p : ℝ) * log N ≤ 10 * N := by
  let h := N / p
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.pos.trans_le (hs p hps).2
  have hh : (0 : ℝ) < h := by exact_mod_cast Nat.div_pos (hs p hps).2 hp.pos
  have hD : (0 : ℝ) < Nat.lcmUpto h := by exact_mod_cast Nat.lcmUpto_pos h
  have hb : (p : ℝ) ≤ h * (Nat.lcmUpto h : ℝ) := by
    exact_mod_cast prime_obstruction hp hps hs he
  have hψ := Chebyshev.psi_le_const_mul_self hh.le
  rw [Chebyshev.psi_eq_log_lcmUpto] at hψ
  have hmul : (N : ℝ) < p * ((h : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ N hp.pos
  have hlp := log_le_log hp' hb
  rw [log_mul hh.ne' hD.ne'] at hlp
  have hlN := log_le_log hN hmul.le
  rw [log_mul hp'.ne' (by positivity)] at hlN
  have hlog : log (N : ℝ) ≤ 10 * h := by
    linarith only [hlN, hlp, hψ, log_le_self hh.le, log_le_sub_one_of_pos (add_pos hh zero_lt_one),
      mul_le_mul_of_nonneg_right (log_le_self (by norm_num : (0 : ℝ) ≤ 4)) hh.le]
  have hprod : (p : ℝ) * h ≤ N := by exact_mod_cast Nat.mul_div_le N p
  calc
    _ ≤ (p : ℝ) * (10 * h) := mul_le_mul_of_nonneg_left hlog hp'.le
    _ = 10 * (p * (h : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by norm_num)

/-- For `N > 1`, `Nat.exists_prime_lt_and_le_two_mul` yields a prime at most
`22 N / log N` which cannot be the first denominator of a representation of one
by distinct reciprocals through `N`. -/
theorem forbidden_prime {N : ℕ} (hN : 1 < N) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ 22 * ((N : ℝ) / log N) ∧
      ∀ s : Finset ℕ, p ∈ s → (∀ n ∈ s, p ≤ n ∧ n ≤ N) → ∑ n ∈ s, (1 : ℚ) / n ≠ 1 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hl := log_pos hn
  let x := (N : ℝ) / log N
  have hx : 1 ≤ x := (one_le_div hl).mpr (log_le_self (Nat.cast_nonneg _))
  have hpos : 0 < 10 * x := by linarith only [hx]
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _
    (Nat.ceil_pos.mpr hpos).ne'
  have hlp : 10 * x < p := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hlt)
  refine ⟨p, hp, ?_, ?_⟩
  · have hle' : (p : ℝ) ≤ 2 * ↑⌈10 * x⌉₊ := by exact_mod_cast hle
    change (p : ℝ) ≤ 22 * x
    linarith only [hle', Nat.ceil_lt_add_one hpos.le, hx]
  · intro s hps hs he
    unfold x at hlp
    rw [← mul_div_assoc, div_lt_iff₀ hl] at hlp
    exact hlp.not_ge (prime_start_le hp hps hs he)

end MathlibExt.NumberTheory.EgyptianLeastStart
