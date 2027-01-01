/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decreasing denominators of harmonic blocks (Erdős Problem 290)

For every `a ≥ 1` there is `b > a` such that the reduced denominator of `∑_{a ≤ n ≤ b} 1/n`
becomes smaller when the term `1/(b + 1)` is added.

Let `q = 3 ^ (k + 1)` be the least power of three above `a`, and `b + 1 = 2 * q`. The rationals
whose denominator is not divisible by a fixed prime power form a subgroup of `ℚ`. Since `q` is the
only multiple of `q` in `[a, b]`, it divides the denominator `D` of the block. In the same way `2`
divides `D`, so `b + 1` divides `D`, and the next denominator divides `D`. It is not `D`, because
`1 / q + 1 / (2 * q) = 1 / (2 * 3 ^ k)` cancels a factor three.

The theorem is due to W. van Doorn, who also bounds the least such `b`. That bound is not proved
here.

## References

* W. van Doorn, *On the non-monotonicity of the denominator of generalized harmonic sums*
  (abstract), [arXiv:2411.03073v2](https://arxiv.org/abs/2411.03073v2).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HarmonicBlockDenominatorDropErdosProblem290Wanted

open Finset

/-- `∑_{a ≤ n ≤ b} 1/n` as a rational number. -/
def harmonicBlock (a b : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc a b, (1 : ℚ) / n

/-- Erdős Problem 290: for every `a ≥ 1` there is `b > a` such that the reduced denominator of
`∑_{a ≤ n ≤ b + 1} 1/n` is smaller than that of `∑_{a ≤ n ≤ b} 1/n`. -/
def harmonicBlockDenominatorDrops : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ b : ℕ, a < b ∧ (harmonicBlock a (b + 1)).den < (harmonicBlock a b).den

/-- The rational numbers whose denominator is not divisible by `p ^ e`. -/
private def denSubgroup {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) : AddSubgroup ℚ where
  carrier := {x | ¬ p ^ e ∣ x.den}
  zero_mem' := by simp [he, hp.ne_one]
  neg_mem' := by simp
  add_mem' {x y} hx hy h := by
    have := h.trans (Rat.add_den_dvd_lcm x y)
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero x.den_ne_zero y.den_ne_zero),
      Nat.factorization_lcm x.den_ne_zero y.den_ne_zero, Finsupp.sup_apply, le_sup_iff,
      ← hp.pow_dvd_iff_le_factorization x.den_ne_zero,
      ← hp.pow_dvd_iff_le_factorization y.den_ne_zero] at this
    exact this.elim hx hy

private lemma inv_mem_denSubgroup {p e n : ℕ} (hp : p.Prime) (he : e ≠ 0) (hn : 0 < n) :
    (n : ℚ)⁻¹ ∈ denSubgroup hp he ↔ ¬ p ^ e ∣ n := by
  simp [denSubgroup, Rat.inv_natCast_den_of_pos hn]

/-- If `p ^ e` is the only multiple of `p ^ e` in `[a, b]`, then it divides the denominator. -/
private lemma pow_dvd_den {p e a b : ℕ} (hp : p.Prime) (he : e ≠ 0) (ha : 0 < a) (h1 : a ≤ p ^ e)
    (h2 : p ^ e ≤ b) (h3 : b < 2 * p ^ e) :
    ∑ n ∈ Icc a b, (n : ℚ)⁻¹ - ((p ^ e : ℕ) : ℚ)⁻¹ ∈ denSubgroup hp he ∧
      p ^ e ∣ (∑ n ∈ Icc a b, (n : ℚ)⁻¹).den := by
  have h : ∑ n ∈ Icc a b, (n : ℚ)⁻¹ - ((p ^ e : ℕ) : ℚ)⁻¹ ∈ denSubgroup hp he := by
    rw [← sum_erase_eq_sub (mem_Icc.2 ⟨h1, h2⟩)]
    refine sum_mem fun n hn ↦ (inv_mem_denSubgroup hp he (by grind)).2 ?_
    rintro ⟨_ | _ | k, rfl⟩ <;> grind
  refine ⟨h, by_contra fun h' ↦ (inv_mem_denSubgroup hp he (by omega)).1 ?_ dvd_rfl⟩
  simpa using sub_mem (show _ ∈ denSubgroup hp he from h') h

/--
Resolved true: van Doorn proved that `b(a)` exists for every `a` (indeed `b(a) ≪ a`).
erdosproblems.com/290 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#290, https://www.erdosproblems.com/290 (status PROVED (LEAN)); resolution: W. van Doorn, On the
non-monotonicity of the denominator of generalized harmonic sums, arXiv:2411.03073 (2024); formal
proof github.com/Woett/Lean-files, ErdosProblem290.lean, abstract: answers the first question in the
affirmative (for every a there is b with v_{a,b} < v_{a,b-1}) and proves a + 0.54 log(a) < b(a) ≤
4.374(a - 1) for large a, https://arxiv.org/abs/2411.03073.
-/
theorem harmonicBlockDenominatorDrops_holds : harmonicBlockDenominatorDrops := by
  intro a ha
  simp only [harmonicBlock, one_div]
  set k := Nat.log 3 a
  have h1 : a < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : 3 ^ k ≤ a := Nat.pow_log_le_self 3 (by omega)
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hk : k + 1 ≠ 0 := by omega
  obtain ⟨b, hb⟩ : ∃ b, b + 1 = 2 * 3 ^ (k + 1) := ⟨2 * 3 ^ (k + 1) - 1, by omega⟩
  refine ⟨b, by omega, ?_⟩
  obtain ⟨h4, h5⟩ := pow_dvd_den Nat.prime_three hk ha h1.le (b := b) (by omega) (by omega)
  have h6 : 2 ∣ (∑ n ∈ Icc a b, (n : ℚ)⁻¹).den := by
    have h7 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
    have h8 : Nat.log 2 b ≠ 0 := (Nat.log_pos (by norm_num) (by omega)).ne'
    rw [pow_succ] at h7
    exact (dvd_pow_self 2 h8).trans (pow_dvd_den Nat.prime_two h8 ha (by omega)
      (Nat.pow_log_le_self 2 (by omega)) (by omega)).2
  rw [sum_Icc_succ_top (by omega), hb]
  refine lt_of_le_of_ne (Nat.le_of_dvd (Rat.den_pos _) ?_) fun h ↦ ?_
  · refine (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd dvd_rfl ?_)
    rw [Rat.inv_natCast_den_of_pos (by positivity)]
    exact (Nat.Coprime.pow_right _ (by norm_num)).mul_dvd_of_dvd_of_dvd h6 h5
  · have h8 : ((2 * 3 ^ k : ℕ) : ℚ)⁻¹ ∈ denSubgroup Nat.prime_three hk :=
      (inv_mem_denSubgroup _ _ (by positivity)).2 fun h ↦ by
        have := Nat.le_of_dvd (by positivity) h
        omega
    refine add_mem h4 h8 ?_
    rw [← h] at h5
    convert h5 using 2
    push_cast
    field_simp
    ring

end MathlibExt.NumberTheory.HarmonicBlockDenominatorDropErdosProblem290Wanted
