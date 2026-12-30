/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.FoldedEnergy
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisor grouping of integer frequencies

For each index difference `h`, Poisson summation produces the multiples of `h`.
Keep a finite band of nonzero frequencies, estimate the discarded terms before summing
over `h`, then replace all the representations of one frequency by its divisor weight.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset

/-- Contribution of nonzero multiples of `h` up to absolute frequency `M`. -/
@[expose] public def multiples (M h : ℕ) (f : ℤ → ℂ) : ℂ :=
  ∑ m ∈ modes M with h ∣ m.natAbs, f m

private lemma mode_of_mul {M h : ℕ} {k : ℤ} (hm : (h : ℤ) * k ∈ modes M) : k ∈ modes M := by
  obtain ⟨hn, hM⟩ := mem_modes.mp hm
  have hpos := Int.natAbs_pos.mpr hn
  rw [Int.natAbs_mul] at hpos hM
  apply mem_modes.mpr
  exact ⟨right_ne_zero_of_mul hn, (Nat.le_of_dvd hpos (dvd_mul_left _ _)).trans hM⟩

private lemma multiple_sum (M : ℕ) {h : ℕ} (hp : 0 < h) (f : ℤ → ℂ) :
    (∑' k : ℤ, if (h : ℤ) * k ∈ modes M then f (h * k) else 0) = multiples M h f := by
  have hn : (h : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [tsum_eq_sum (s := modes M) (fun k hk ↦ ite_eq_right (mt mode_of_mul hk)),
    ← sum_filter, multiples]
  refine sum_bij (fun k _ ↦ (h : ℤ) * k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    refine mem_filter.mpr ⟨(mem_filter.mp hk).2, ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right _ _
  · exact fun _ _ _ _ he ↦ mul_left_cancel₀ hn he
  · intro m hm
    obtain ⟨hm, hd⟩ := mem_filter.mp hm
    have hd' : (h : ℤ) ∣ m := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    obtain ⟨k, rfl⟩ := hd'
    exact ⟨k, mem_filter.mpr ⟨mode_of_mul hm, hm⟩, rfl⟩

/-- **Grouping by divisors.** If `H ≥ M`, summing the contributions from the multiples of
`h` with sign `(-1)^h` for `1 ≤ h ≤ H` weights each frequency by its signed divisor sum. -/
public lemma group_multiples {M H : ℕ} (hM : M ≤ H) (f : ℤ → ℂ) :
    ∑ h ∈ Icc 1 H, (-1 : ℂ) ^ h * multiples M h f =
      ∑ m ∈ modes M, divisorSign m * f m := by
  simp only [multiples, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [← sum_filter, divisorSign, sum_mul]
  have h : (Icc 1 H).filter (fun h ↦ h ∣ m.natAbs) = m.natAbs.divisors := by
    ext d
    obtain ⟨hm0, hmM⟩ := mem_modes.mp hm
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, (Int.natAbs_pos.mpr hm0).ne'⟩,
      fun h ↦ ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h),
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) h.1).trans (hmM.trans hM)⟩, h.1⟩⟩
  rw [h]

/-- **Truncation on a sublattice.** Let `h` be positive. Suppose `f` and `g` agree at each
nonzero multiple of `h` of absolute value at most `M`. If `b ≥ 0`, `‖f 0‖ ≤ a` and
`‖f (hk)‖ ≤ b/k²` for `|hk| > M`, then the sum of `f` on this
sublattice differs from the retained sum of `g` by at most `a + b ∑ₖ 1/k²`.
The zero term of the reciprocal square sum is zero. -/
public lemma truncate_multiples {M h : ℕ} (hp : 0 < h) {f g : ℤ → ℂ} {a b : ℝ}
    (hb : 0 ≤ b) (h0 : ‖f 0‖ ≤ a)
    (he : ∀ k : ℤ, (h : ℤ) * k ∈ modes M → f (h * k) = g (h * k))
    (ht : ∀ k : ℤ, k ≠ 0 → (h : ℤ) * k ∉ modes M → ‖f (h * k)‖ ≤ b * (1 / (k : ℝ) ^ 2)) :
    ‖(∑' k : ℤ, f (h * k)) - multiples M h g‖ ≤ a + b * ∑' k : ℤ, 1 / (k : ℝ) ^ 2 := by
  let kept (k : ℤ) := if (h : ℤ) * k ∈ modes M then g (h * k) else 0
  let err (k : ℤ) := f (h * k) - kept k
  let z (k : ℤ) := if k = 0 then a else 0
  have hz : Summable z := summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
    simp only [mem_singleton] at hk
    simp [z, hk]
  have hr : Summable (fun k : ℤ ↦ 1 / (k : ℝ) ^ 2) := by
    simpa only [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, one_div] using
      Real.summable_abs_int_rpow one_lt_two
  have hs := hz.add (hr.mul_left b)
  have hle (k : ℤ) : ‖err k‖ ≤ z k + b * (1 / (k : ℝ) ^ 2) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simpa [err, kept, z, mem_modes] using h0
    by_cases h : (h : ℤ) * k ∈ modes M
    · simp only [err, kept, z, ite_eq_left h, he k h, sub_self, norm_zero, ite_eq_right hk,
        zero_add]
      positivity
    · simpa [err, kept, z, hk, h] using ht k hk h
  have hk : Summable kept := summable_of_ne_finset_zero (s := modes M)
    fun k h ↦ ite_eq_right (mt mode_of_mul h)
  have herr := hs.of_norm_bounded hle
  have hsum : (∑' k : ℤ, f (h * k)) = (∑' k, err k) + ∑' k, kept k := by
    rw [← herr.tsum_add hk]
    exact tsum_congr fun k ↦ (sub_add_cancel _ _).symm
  rw [hsum, ← multiple_sum M hp g, add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm herr.norm).trans ((herr.norm.tsum_le_tsum hle hs).trans_eq ?_)
  rw [hz.tsum_add (hr.mul_left b), tsum_mul_left]
  simp [z]

end MetaMathlibExt.ZetaTwelfthMoment
