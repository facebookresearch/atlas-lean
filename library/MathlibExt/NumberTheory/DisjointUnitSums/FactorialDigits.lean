/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.ResidueCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A final correction using divisors of a factorial

Write a natural numerator below `T!` in factorial digits. A nonzero digit
at level `t ≤ T` contributes one denominator strictly above `(t-1)!` and
at most `t!`, dividing `T!`. If `T!` clears `s ≤ 1` with a nonnegative
numerator and `τ` is a positive integer with `τ(1-s) < 1`, apply this to
the scaled gap and multiply the denominators by `τ`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset

/-- For natural numbers `t` and `v < t!`, the fraction `v / t!` is a sum of
reciprocals of distinct positive divisors of `t!`. -/
theorem factorial_digits (t v : ℕ) (h : v < t.factorial) :
    ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ≤ t.factorial ∧ d ∣ t.factorial) ∧
      mass S = v / (t.factorial : ℚ) := by
  unfold mass
  induction t generalizing v with
  | zero =>
    have h : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    exact ⟨∅, by simp, by simp [h]⟩
  | succ t ih =>
    have tp : 0 < t.factorial := Nat.factorial_pos _
    rw [Nat.factorial_succ] at h ⊢
    obtain ⟨S, hS, hs⟩ := ih (v / (t + 1)) (Nat.div_lt_of_lt_mul h)
    have hm := Nat.mod_lt v (show 0 < t + 1 by omega)
    have e : (v : ℚ) / ((↑(t + 1) : ℚ) * ↑t.factorial) =
        (v % (t + 1) : ℕ) / ((↑(t + 1) : ℚ) * ↑t.factorial) +
          (v / (t + 1) : ℕ) / (t.factorial : ℚ) := by
      have m := congrArg (Nat.cast : ℕ → ℚ) (Nat.mod_add_div v (t + 1))
      push_cast only [Nat.cast_add, Nat.cast_mul] at m ⊢
      field_simp
      linarith
    have hs' : ∀ d ∈ S, 0 < d ∧ d ≤ (t + 1) * t.factorial ∧ d ∣ (t + 1) * t.factorial := by
      intro d hd
      exact ⟨(hS d hd).1, (hS d hd).2.1.trans (Nat.le_mul_of_pos_left _ (by omega)),
        dvd_mul_of_dvd_right (hS d hd).2.2 _⟩
    by_cases hz : v % (t + 1) = 0
    · exact ⟨S, hs', by rw [hs, Nat.cast_mul, e, hz]; simp⟩
    have dv : v % (t + 1) ∣ (t + 1) * t.factorial := by
      rw [← Nat.factorial_succ]
      exact Nat.dvd_factorial (by omega) hm.le
    let d := (t + 1) * t.factorial / (v % (t + 1))
    have hd : d * (v % (t + 1)) = (t + 1) * t.factorial := Nat.div_mul_cancel dv
    have ht : t.factorial < d := by
      by_contra! he
      nlinarith [Nat.mul_le_mul_right (v % (t + 1)) he]
    have hnot : d ∉ S := fun h => (not_le.mpr ht (hS d h).2.1)
    refine ⟨insert d S, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h'
      · exact ⟨by omega, Nat.div_le_self _ _, ⟨_, hd.symm⟩⟩
      exact hs' _ h'
    rw [sum_insert hnot, hs, Nat.cast_mul, e]
    congr 1
    have hdp : 0 < d := by omega
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, mul_comm _ (d : ℚ)]
    exact_mod_cast hd.symm

/-- The number `n` is `τ` times a positive divisor of `T!`. -/
def Final (T τ n : ℕ) : Prop := ∃ d : ℕ, 0 < d ∧ d ∣ T.factorial ∧ n = τ * d

/-- Suppose `τ` is a positive integer, `s ≤ 1` is rational, `T! · s` is a nonnegative integer, and
`τ(1 - s) < 1`. Then `1 - s` is a sum of reciprocals of distinct numbers of the form `τd` with `d`
a positive divisor of `T!`. -/
theorem fill_gap {T τ : ℕ} {s : ℚ} (ht : 0 < τ) (hu : Clears T.factorial s)
    (hs : s ≤ 1) (hg : τ * (1 - s) < 1) :
    ∃ F : Finset ℕ, (∀ n ∈ F, Final T τ n) ∧ s + mass F = 1 := by
  obtain ⟨u, hu⟩ := hu
  have hp : (0 : ℚ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  have hle : u ≤ T.factorial := by
    have h : (u : ℚ) ≤ T.factorial := hu ▸ mul_le_of_le_one_right hp.le hs
    exact_mod_cast h
  let v := τ * (T.factorial - u)
  have hv : (v : ℚ) = T.factorial * (τ * (1 - s)) := by
    unfold v
    rw [Nat.cast_mul, Nat.cast_sub hle, ← hu]
    ring
  have hv' : v < T.factorial := by
    exact_mod_cast hv.trans_lt (mul_lt_of_lt_one_right hp hg)
  obtain ⟨S, hS, he⟩ := factorial_digits T v hv'
  refine ⟨S.image (τ * ·), ?_, ?_⟩
  · intro n hn
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
    exact ⟨d, (hS d hd).1, (hS d hd).2.2, rfl⟩
  have e : mass (S.image (τ * ·)) = (τ : ℚ)⁻¹ * mass S := by
    rw [mass, sum_image (mul_right_injective₀ ht.ne').injOn, mass, mul_sum]
    simp only [Nat.cast_mul, one_div, mul_inv]
  rw [e, he, hv, mul_div_cancel_left₀ _ hp.ne', inv_mul_cancel_left₀ (by positivity)]
  ring

end MathlibExt.NumberTheory.DisjointUnitSums
