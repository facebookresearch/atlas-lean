/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reciprocal mass and logarithmic weight

Split the square of the reciprocal sum into two triangular sums. For
a divisor-closed set one can also bound the total exponent of each
prime, with reciprocal weights, by dividing through by that prime.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

variable {s : Finset ℕ}

/-- On a finite set of positive integers the square of the reciprocal
sum is at most twice the sum with weights `1 + log n`, by
`harmonic_le_one_add_log` on each row. -/
theorem triangle (hs : ∀ n ∈ s, 1 ≤ n) :
    (∑ n ∈ s, 1 / (n : ℝ)) ^ 2 ≤ 2 * ∑ n ∈ s, (1 + log n) / n := by
  let f (n k : ℕ) := if k ≤ n then 1 / (n : ℝ) * (1 / k) else 0
  have row : (∑ n ∈ s, ∑ k ∈ s, f n k) ≤ ∑ n ∈ s, (1 + log n) / n := by
    refine sum_le_sum fun n _ => ?_
    simp only [f, ← sum_filter, ← mul_sum]
    have sub : s.filter (· ≤ n) ⊆ Icc 1 n := fun k hk =>
      mem_Icc.mpr ⟨hs k (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩
    have h : (∑ k ∈ Icc 1 n, 1 / (k : ℝ)) ≤ 1 + log n := by
      simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log n
    rw [one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans h) (by positivity)
  rw [sq, sum_mul]
  simp_rw [mul_sum]
  calc
    _ ≤ ∑ n ∈ s, ∑ k ∈ s, (f n k + f k n) := by
      refine sum_le_sum fun n _ => sum_le_sum fun k _ => ?_
      unfold f
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      · simp
      · simp [mul_comm]
      · omega
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun i j => f j i), ← mul_sum]
      linarith

/-- On a finite divisor-closed set of positive integers, multiplying
the reciprocal-weighted sum of the exponents of a prime `p` by
`p - 1` gives at most the total reciprocal sum. -/
theorem exponent_mean (hs : ∀ n ∈ s, 1 ≤ n)
    (hd : ∀ n ∈ s, ∀ m, m ∣ n → m ∈ s) {p : ℕ} (hp : p.Prime) :
    ((p : ℝ) - 1) * (∑ n ∈ s, (n.factorization p : ℝ) / n) ≤ ∑ n ∈ s, 1 / (n : ℝ) := by
  let F (n : ℕ) := (n.factorization p : ℝ) / n
  let G (n : ℕ) := F n + 1 / (n : ℝ)
  let t := s.filter (p ∣ ·)
  have sub : t.image (· / p) ⊆ s := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact hd _ (mem_filter.mp hn).1 _ (Nat.div_dvd_of_dvd (mem_filter.mp hn).2)
  have inj : Set.InjOn (· / p) (t : Set ℕ) := by
    intro m hm n hn he
    exact (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hn).2))
  have h : (p : ℝ) * (∑ n ∈ s, F n) ≤ ∑ n ∈ s, G n := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := G) sub
      (fun n _ _ => by unfold G F; positivity))
    rw [sum_image inj, ← sum_subset (filter_subset (p ∣ ·) s) ?_, mul_sum]
    · apply sum_le_sum
      intro n hn
      obtain ⟨ha, hb⟩ := mem_filter.mp hn
      have hn' : 0 < n := hs n ha
      obtain ⟨m, rfl⟩ := hb
      have hm := Nat.pos_of_mul_pos_left hn'
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
      simp only [F, G, Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply,
        hp.factorization_self, Nat.mul_div_cancel_left m hp.pos, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul]
      rw [← mul_div_assoc, mul_div_mul_left _ _ hp'.ne', add_comm (1 : ℝ), add_div]
    intro n _ hn
    have hn' : ¬p ∣ n := fun h => hn (mem_filter.mpr ⟨by assumption, h⟩)
    simp [F, Nat.factorization_eq_zero_of_not_dvd hn']
  unfold G at h
  rw [sum_add_distrib] at h
  exact (show ((p : ℝ) - 1) * (∑ n ∈ s, F n) ≤ _ by rw [sub_mul, one_mul]; linarith)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
