/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Block
public import MathlibExt.NumberTheory.ShiftedZetaMoments.WeightedBound

/-!
# Prime blocks for the shifted zeta bound

Set the coefficients outside the cutoff to zero, so that primes and their squares can
be grouped even when the square is too large. The total contribution of powers of order
three and higher is bounded in terms of the nonnegative weights, uniformly in shifts,
height and positive cutoff parameter.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset Filter

variable {m : ℕ} {β : Fin m → ℝ} {l L : ℝ} {n : ℕ}

/-- The shifted coefficient at indices from one to `exp l`, set to zero elsewhere. -/
noncomputable def cutCoeff (β α : Fin m → ℝ) (l : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 ⌊Real.exp l⌋₊ then coeff β α l n else 0

/-- For nonnegative weights and `l > 0`, the cutoff coefficients at all indices
have norm at most the sum of the weights over the square root of the index,
by `norm_coeff_le`. -/
theorem norm_cutCoeff_le (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hl : 0 < l) (n : ℕ) :
    ‖cutCoeff β α l n‖ ≤ (∑ k, β k) / Real.sqrt n := by
  unfold cutCoeff
  split_ifs with hn
  · exact norm_coeff_le hβ α hl hn
  · rw [norm_zero]
    exact div_nonneg (sum_nonneg fun k _ => hβ k) (Real.sqrt_nonneg _)

/-- For `0 < l ≤ L`, the squared norm of every cutoff coefficient is bounded by
the variance term at `1 + 1/L`, by `norm_coeff_sq_le`. -/
theorem norm_cutCoeff_sq_le (β α : Fin m → ℝ) (hl : 0 < l) (hL : l ≤ L) (n : ℕ) :
    ‖cutCoeff β α l n‖ ^ 2 ≤ varianceTerm β α (1 + 1 / L) n := by
  unfold cutCoeff
  split_ifs with hn
  · exact norm_coeff_sq_le β α hl hL hn
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    unfold varianceTerm
    positivity

/-- For nonnegative weights and `l > 0`, replacing the full polynomial at cutoff `exp l`
by the block of primes up to that cutoff and their squares costs at most four times the
sum of the weights times the sum of the inverse three-halves powers. -/
theorem norm_poly_sub_block (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hl : 0 < l) (t : ℝ) :
    ‖poly β α l (Icc 1 ⌊Real.exp l⌋₊) t -
      block (cutCoeff β α l) (Nat.primesLE ⌊Real.exp l⌋₊) t‖ ≤
      4 * (∑ k, β k) * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  let N := ⌊Real.exp l⌋₊
  let f := fun n => cutCoeff β α l n * wave n t
  have hf (n) (hn : f n ≠ 0) : n ∈ Icc 1 N ∧ IsPrimePow n := by
    have hc := left_ne_zero_of_mul hn
    unfold cutCoeff at hc
    split_ifs at hc with h
    · exact ⟨h, by_contra fun hn' => hc (coeff_eq_zero_of_not_prime_pow β α l hn')⟩
    · contradiction
  have he : poly β α l (Icc 1 N) t = ∑ n ∈ Icc 1 N, f n := by
    exact sum_congr rfl fun n hn => by
      simp only [f, cutCoeff, ite_eq_left (show n ∈ Icc 1 ⌊Real.exp l⌋₊ from hn)]
  rw [he, sum_prime_powers N f hf, sum_add_distrib]
  change ‖block (cutCoeff β α l) N.primesLE t + _ - block (cutCoeff β α l) N.primesLE t‖ ≤ _
  rw [add_sub_cancel_left]
  refine prime_tail_le N f (sum_nonneg fun k _ => hβ k) fun n _ => ?_
  simpa [f] using norm_cutCoeff_le hβ α hl n

/-- Under RH, for fixed nonnegative weights there is a constant `D ≥ 1` such that for
sufficiently large `T`, shifts of absolute value at most `T/2` and `T ≤ t ≤ 2T`, the
product of zeta powers for every `2 ≤ l ≤ log T / 10` is
at most `exp(D log T / l + 2 Re P)` for the prime and square block at cutoff `exp l`. -/
theorem exists_block_bound (rh : RiemannHypothesis) (hβ : ∀ k, 0 ≤ β k) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ α : Fin m → ℝ, (∀ k, |α k| ≤ T / 2) →
      ∀ t ∈ Set.Icc T (2 * T),
      ∀ l : ℝ, 2 ≤ l → l ≤ Real.log T / 10 →
        weight β α t ≤ Real.exp (D * Real.log T / l +
          2 * (block (cutCoeff β α l) (Nat.primesLE ⌊Real.exp l⌋₊) t).re) := by
  obtain ⟨C, hc, h⟩ := exists_weight_bound rh hβ
  let B := 4 * (∑ k, β k) * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hb : 0 ≤ B := by
    have := sum_nonneg (s := univ) fun k _ => hβ k
    unfold B
    positivity
  refine ⟨C + 2 * B, by linarith, ?_⟩
  filter_upwards [h] with T ht
  intro α hα t ht' l hl hl'
  have hl₀ : 0 < l := by linarith
  refine (ht α hα t ht' l hl hl').trans (Real.exp_le_exp.mpr ?_)
  have he := (Complex.re_le_norm _).trans (norm_poly_sub_block hβ α hl₀ t)
  rw [Complex.sub_re] at he
  have hx : B ≤ B * Real.log T / l := (le_div_iff₀ hl₀).mpr
    (mul_le_mul_of_nonneg_left (by linarith) hb)
  rw [add_mul, add_div, mul_assoc 2 B, mul_div_assoc 2]
  linarith

end MathlibExt.NumberTheory.ShiftedZetaMoments
