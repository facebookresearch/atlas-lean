/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.ThreeLifts
public import MathlibExt.NumberTheory.EgyptianLeastStart.OddSelection

/-!
# Completing the expansion from the prescribed first denominator

For `t ≥ 10000`, take the selection from `odd_selection` and use a bound adequate
through `100t` to complete the sum. Only odd denominators occur above the start
in the first part. In their interval the completion uses only powers of two.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Filter Finset Real

/-- For `t ≥ 10000`, any positive bound `U` covering the odd primes through `100t`
gives a representation of one with distinct denominators from `t` through
`height t U`, including `t`. -/
theorem from_adequate {t U : ℕ} (ht : 10000 ≤ t) (hU : Adequate (100 * t) U) :
    ∃ s : Finset ℕ, t ∈ s ∧ (∀ n ∈ s, t ≤ n ∧ n ≤ height t U) ∧
      ∑ n ∈ s, (1 : ℚ) / n = 1 := by
  obtain ⟨a, ha, hb, hl, hh⟩ := odd_selection ht
  let M := modulus (height t U) (100 * t)
  have hsize (n : ℕ) (hn : n ∈ a) : t ≤ n ∧ n ≤ 100 * t := by
    rcases hb n hn with rfl | ⟨h, h', _⟩ <;> omega
  have hd (n : ℕ) (hn : n ∈ a) : n ∣ M := by
    have h := hsize n hn
    exact (dvd_lcmUpto (by omega) h.2).trans (Nat.dvd_lcm_right _ _)
  have hclear : ∃ z : ℤ, (M : ℚ) * (1 - ∑ n ∈ a, (1 : ℚ) / n) = z := by
    refine ⟨(M : ℤ) - ∑ n ∈ a, (↑(M / n) : ℤ), ?_⟩
    rw [mul_sub, mul_one, clear_sum hd, Int.cast_sub, Int.cast_natCast]
  obtain ⟨b, hs, he⟩ := small_targets ht hU hl hh hclear
  have hdis : Disjoint a b := by
    refine disjoint_left.mpr fun n hn h => ?_
    obtain ⟨htn, _, hor⟩ := hs n h
    obtain ⟨h4, h100, ho⟩ := (hb n hn).resolve_left htn.ne'
    obtain ⟨j, hj⟩ := (hor.resolve_left h4.not_ge).resolve_left h100.not_gt
    have h1 := ((Nat.coprime_two_right.mpr ho).pow_right j).eq_one_of_dvd (dvd_of_eq hj)
    omega
  refine ⟨a ∪ b, mem_union_left _ ha, ?_, ?_⟩
  · intro n hn
    rcases mem_union.mp hn with h | h
    · exact ⟨(hsize n h).1, (hsize n h).2.trans (le_height _ hU.1)⟩
    · exact ⟨(hs n h).1.le, (hs n h).2.1⟩
  · rw [sum_union hdis, he, add_sub_cancel]

/-- For all sufficiently large natural `t`, there is a finite set of denominators
with least element `t`, reciprocal sum one, and every element at most
`440000000 t log t (log log t)^3`. -/
theorem prescribed_first : ∀ᶠ t : ℕ in atTop,
    ∃ s : Finset ℕ, t ∈ s ∧
      (∀ n ∈ s, t ≤ n ∧ (n : ℝ) ≤ 440000000 * t * log t * log (log t) ^ 3) ∧
      ∑ n ∈ s, (1 : ℚ) / n = 1 := by
  filter_upwards [three_lifts, eventually_ge_atTop 10000] with t h ht
  obtain ⟨U, hU, hN⟩ := h
  obtain ⟨s, hs, hb, he⟩ := from_adequate ht hU
  exact ⟨s, hs, fun n hn => ⟨(hb n hn).1, (Nat.cast_le.mpr (hb n hn).2).trans hN⟩, he⟩

end MathlibExt.NumberTheory.EgyptianLeastStart
