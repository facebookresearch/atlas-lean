/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.LayerIntegral

/-!
# Summing the integrated terms of the cover

At layer `j` there is one candidate witness per coefficient level up to `j`. Under
the hypotheses of `integral_layerCover`, their integrated contributions together cost
at most `5 T R exp(B+4) exp(-j)`. Summing over `j` gives a bound independent of the
number of layers.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset intervalIntegral

/-- Let `T > 1`, `D ≥ 1`, `b ≥ 4` and the weights be nonnegative. Suppose
`512 (∑ β)² exp(2 (1024 D + 2)) ≤ b²` and `R` bounds the exponential of every finite
sum of prime costs at `log T`. The cover is continuous and its integral over `[T, 2T]`
is bounded by `5 T R exp(B+4)` times the sum of the initial penalty factor
`exp(64 D b⁴)` and the series of `exp(-j)`, uniformly in the terminal index. -/
theorem integral_layerCover {m : ℕ} {β α : Fin m → ℝ} {b : ℕ} {R T D : ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hb : 4 ≤ b) (hT : 1 < T) (hD : 1 ≤ D)
    (hc : 512 * (∑ k, β k) ^ 2 * Real.exp (2 * (1024 * D + 2)) ≤ (b : ℝ) ^ 2)
    (hR : ∀ S : Finset ℕ, Real.exp (∑ p ∈ S, primeCost β α (Real.log T) p) ≤ R)
    (J : ℕ) (B : ℝ) :
    Continuous (layerCover β α b (Real.log T) J D B) ∧
    (∫ t in T..2 * T, layerCover β α b (Real.log T) J D B t) ≤
      (Real.exp (64 * D * (b : ℝ) ^ 4) + ∑' j : ℕ, Real.exp (-j)) *
        (Real.exp (B + 4) * (5 * T * R)) := by
  let a := layerTerm β α b (Real.log T) J D B 0 (fun _ => 1)
  let f := fun j i => layerTerm β α b (Real.log T) J D B (j + 1)
    (layerPower β α b (Real.log T) i j)
  let g := fun j t => ∑ i ∈ range (j + 1), f j i t
  let V := Real.exp (B + 4) * (5 * T * R)
  have hR' : 0 < R := (Real.exp_pos _).trans_le (hR ∅)
  have ht : 0 < T := by linarith
  have hV : 0 ≤ V := by unfold V; positivity
  have ha : Continuous a ∧ (∫ t in T..2 * T, a t) ≤ Real.exp (64 * D * (b : ℝ) ^ 4) * V := by
    simpa only [blockSize, pow_zero, mul_one, add_zero] using
      integral_layerTerm hβ hb hT hR J 0 D B BlockBound.one
        (div_nonneg (Real.log_pos hT).le (by norm_num)) (by simp)
  have hf (j i) : Continuous (f j i) ∧
      (∫ t in T..2 * T, f j i t) ≤ Real.exp (-2 * (blockSize b j : ℝ) ^ 4) * V :=
    integral_failure hβ hb hT hD hc hR J j i B
  have hg (j) : Continuous (g j) := continuous_finsetSum _ fun i _ => (hf j i).1
  have he (j : ℕ) : (∫ t in T..2 * T, g j t) ≤ Real.exp (-j) * V := by
    unfold g
    rw [integral_finsetSum (fun i _ => (hf j i).1.intervalIntegrable _ _)]
    refine (sum_le_sum fun i _ => (hf j i).2).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (witness_decay (by omega) j) hV
  have hgs : Continuous (fun t => ∑ j ∈ range J, g j t) := continuous_finsetSum _ fun j _ => hg j
  refine ⟨ha.1.add hgs, ?_⟩
  change (∫ t in T..2 * T, a t + ∑ j ∈ range J, g j t) ≤ _
  rw [integral_add (ha.1.intervalIntegrable _ _) (hgs.intervalIntegrable _ _),
    integral_finsetSum (fun j _ => (hg j).intervalIntegrable _ _), add_mul]
  refine add_le_add ha.2 ((sum_le_sum fun j _ => he j).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (Real.summable_exp_neg_nat.sum_le_tsum _
    fun _ _ => (Real.exp_pos _).le) hV

end MathlibExt.NumberTheory.ShiftedZetaMoments
