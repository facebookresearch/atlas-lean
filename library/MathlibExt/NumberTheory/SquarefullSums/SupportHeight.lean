/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.EulerEstimates
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A height cutoff for weighted prime supports

Give a prime q weight 1/(2q) when it belongs to a support. Bounding
the first moment of the logarithm by the prime sum in
`Nat.sum_primesLE_log_div_le` gives a cutoff independent of the field.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset Real

/-- Multiplicative weight of a finite support of natural numbers. -/
def weight (U : Finset ℕ) : ℝ := ∏ q ∈ U, 1 / (2 * (q : ℝ))

/-- Nonnegativity of the support weight by `Finset.prod_nonneg`, including at zero. -/
theorem weight_nonneg (U : Finset ℕ) : 0 ≤ weight U :=
  prod_nonneg fun _ _ => by positivity

/-- Expanding `splitMass` as a sum of weights by `Finset.prod_one_add`. -/
theorem sum_weight (p T : ℕ) :
    ∑ U ∈ (splitPrimes p T).powerset, weight U = splitMass p T :=
  (prod_one_add _).symm

private theorem first_moment (s : Finset ℕ) :
    ∑ U ∈ s.powerset, weight U * ∑ q ∈ U, log q ≤
      (∏ q ∈ s, (1 + 1 / (2 * (q : ℝ)))) * ∑ q ∈ s, log q / q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let r := 1 / (2 * (a : ℝ))
    let W := ∏ q ∈ s, (1 + 1 / (2 * (q : ℝ)))
    have hr : 0 ≤ r := by unfold r; positivity
    have hW : 0 ≤ W := prod_nonneg fun _ _ => by positivity
    have hw : ∑ U ∈ s.powerset, weight U = W := (prod_one_add s).symm
    have hl : 0 ≤ log a / a := div_nonneg (log_natCast_nonneg _) (by positivity)
    have h : r * log a ≤ (1 + r) * (log a / a) := by
      rw [add_mul, one_mul, show r * log a = log a / a / 2 by unfold r; ring]
      linarith [mul_nonneg hr hl]
    rw [sum_powerset_insert ha, prod_insert ha, sum_insert ha]
    have hin (U) (hu : U ∈ s.powerset) : weight (insert a U) * (∑ q ∈ insert a U, log q) =
        r * log a * weight U + r * (weight U * ∑ q ∈ U, log q) := by
      have hn : a ∉ U := fun h => ha (mem_powerset.mp hu h)
      rw [sum_insert hn, weight, prod_insert hn, weight]
      unfold r
      ring
    rw [sum_congr rfl hin, sum_add_distrib, ← mul_sum, ← mul_sum, hw]
    change _ ≤ (1 + r) * W * _
    change _ ≤ W * _ at ih
    linarith only [ih, mul_le_mul_of_nonneg_left ih hr, mul_le_mul_of_nonneg_right h hW]

private theorem log_weight_le (p T : ℕ) :
    ∑ U ∈ (splitPrimes p T).powerset, weight U * log (↑(∏ q ∈ U, q) : ℝ) ≤
      splitMass p T * (8 * log T) := by
  have hs : splitPrimes p T ⊆ T.primesLE := filter_subset _ _
  calc
    _ = ∑ U ∈ (splitPrimes p T).powerset, weight U * ∑ q ∈ U, log q := by
      refine sum_congr rfl fun U hu => ?_
      rw [Nat.cast_prod, Real.log_prod]
      intro q hq
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE (hs (mem_powerset.mp hu hq))).ne_zero
    _ ≤ _ := (first_moment _).trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hs (fun q _ _ =>
        div_nonneg (log_natCast_nonneg q) (Nat.cast_nonneg _))).trans
          (Nat.sum_primesLE_log_div_le _)) (prod_nonneg fun _ _ => by positivity))

/-- For any p and T > 1, split supports of product greater than T^32
carry at most a quarter of the total weight. -/
theorem large_supports_le (p T : ℕ) (hT : 1 < T) :
    ∑ U ∈ (splitPrimes p T).powerset with T ^ 32 < ∏ q ∈ U, q,
      weight U ≤ splitMass p T / 4 := by
  have hlog : 0 < log T := log_pos (by exact_mod_cast hT)
  apply le_of_mul_le_mul_right _ hlog
  let s := (splitPrimes p T).powerset
  let F := s.filter (fun U => T ^ 32 < ∏ q ∈ U, q)
  have h : (∑ U ∈ F, weight U) * (32 * log T) ≤ splitMass p T * (8 * log T) := by
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg
      (show F ⊆ s from filter_subset _ _) (fun U _ _ =>
        mul_nonneg (weight_nonneg U) (log_natCast_nonneg _))).trans (log_weight_le p T))
    intro U hu
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg U)
    have h' : (T : ℝ) ^ 32 < ↑(∏ q ∈ U, q) := by exact_mod_cast (mem_filter.mp hu).2
    simpa [log_pow] using (log_le_log (by positivity) h'.le)
  change (∑ U ∈ F, weight U) * log T ≤ _
  linarith

end MathlibExt.NumberTheory.SquarefullSums
