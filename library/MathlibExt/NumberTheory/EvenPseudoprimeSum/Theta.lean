/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Envelope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A weighted Chebyshev estimate by finite summation

Consider primes at least 262144. If the largest prime so far has
eighth-root scale `x`, then the sum of prime logarithms so far is
at most `1.39 * 262144 * x^8`. A polynomial
inequality converts the corresponding drop in reciprocal eleventh
powers into a telescoping difference of reciprocal cubes.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

private theorem comparison (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) :
    x ^ 8 * (1 / x ^ 11 - 1 / y ^ 11) ≤ 11 / 3 * (1 / x ^ 3 - 1 / y ^ 3) := by
  have hy' := hx.trans_le hy
  have q (z : ℝ) (hz : 0 ≤ z) : 3 * (1 - z ^ 11) ≤ 11 * (1 - z ^ 3) := by
    have he : 11 * (1 - z ^ 3) - 3 * (1 - z ^ 11) =
        (1 - z) ^ 2 * (8 + 16 * z + 24 * z ^ 2 + 21 * z ^ 3 + 18 * z ^ 4 +
          15 * z ^ 5 + 12 * z ^ 6 + 9 * z ^ 7 + 6 * z ^ 8 + 3 * z ^ 9) := by ring
    rw [← sub_nonneg, he]
    positivity
  have h := q (x / y) (by positivity)
  field_simp at h ⊢
  linarith only [h]

private theorem logs_at_max {s : Finset ℕ} {p : ℕ}
    (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≤ p) :
    (∑ q ∈ s, log q) ≤ (1.39 * 262144) * scale p ^ 8 := by
  have hsub : s ⊆ p.primesLE := fun q h => Nat.mem_primesLE.mpr (hs q h).symm
  have h₄ : log 4 ≤ 1.39 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ ∑ q ∈ p.primesLE, log q :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => log_natCast_nonneg _)
    _ = Chebyshev.theta p := (Chebyshev.theta_eq_sum_primesLE_log p).symm
    _ ≤ log 4 * p := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 1.39 * p := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := by rw [scale_pow]; ring

private theorem partial_sum (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 262144 ≤ p) :
    ∀ y : ℝ, 1 ≤ y → (∀ p ∈ s, scale p ≤ y) →
      (∑ p ∈ s, log p / scale p ^ 11) ≤
        1.39 * 262144 * (11 / 3) * (1 - 1 / y ^ 3) + (∑ p ∈ s, log p) / y ^ 11 := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro y hy _
    simp only [sum_empty, zero_div, add_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 1) (one_le_pow₀ hy) |>.trans (by norm_num)))
  | @insert p s hm ih =>
    intro y hy h
    have hn : p ∉ s := fun e => lt_irrefl p (hm p e)
    have hx := one_le_scale (hs p (mem_insert_self _ _)).2
    have hxy := h p (mem_insert_self _ _)
    have h₁ := ih (fun q hq => hs q (mem_insert_of_mem hq)) _ hx
      (fun q hq => scale_mono (hm q hq).le)
    have hx' : 0 < scale p := by linarith
    have hlog : (∑ q ∈ insert p s, log q) ≤ 1.39 * 262144 * scale p ^ 8 := by
      apply logs_at_max
      intro q hq
      refine ⟨(hs q hq).1, ?_⟩
      rcases mem_insert.mp hq with rfl | e
      · exact le_rfl
      exact (hm q e).le
    have h₂ := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 1 / scale p ^ 11 - 1 / y ^ 11 by
      apply sub_nonneg.mpr
      gcongr)
    have h₃ := mul_le_mul_of_nonneg_left (comparison _ y hx' hxy)
      (show (0 : ℝ) ≤ 1.39 * 262144 by norm_num)
    rw [sum_insert hn] at h₂
    rw [sum_insert hn, sum_insert hn]
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    linarith only [h₁, h₂, h₃]

/-- On any finite set of primes at least 262144 the sum of
`log p / scale p ^ 11` is at most `1.39 * 262144 * (11 / 3)`. -/
theorem theta_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 262144 ≤ p) :
    (∑ p ∈ s, log p / scale p ^ 11) ≤ 1.39 * 262144 * (11 / 3) := by
  rcases s.eq_empty_or_nonempty with he | h
  · norm_num [he]
  let p := s.max' h
  have hp := one_le_scale (hs p (max'_mem s h)).2
  have hp' : 0 < scale p := by linarith
  have hu (q) (hq : q ∈ s) : q ≤ p := le_max' s _ hq
  have h₁ := partial_sum s hs _ hp (fun q hq => scale_mono (hu q hq))
  have h₂ := logs_at_max (s := s) (p := p) fun q hq => ⟨(hs q hq).1, hu q hq⟩
  have h₃ : (∑ q ∈ s, log q) / scale p ^ 11 ≤ 1.39 * 262144 * (1 / scale p ^ 3) := by
    refine (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ scale p ^ 11)).trans_eq ?_
    field_simp
  linarith only [h₁, h₃, show 0 < 1 / scale p ^ 3 by positivity]

end MathlibExt.NumberTheory.EvenPseudoprimeSum
