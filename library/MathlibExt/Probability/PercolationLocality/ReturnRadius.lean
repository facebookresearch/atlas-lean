/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ReturnProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-time return bounds from the asymptotic spectral radius -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted Filter

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)

/-- **Nonnegativity of walk probabilities.** On a locally finite graph every $n$-step
endpoint mass is nonnegative, including when the starting vertex is isolated.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem walkProb_nonneg (n : ℕ) (y : V) : 0 ≤ walkProb G o n y := by
  induction n generalizing y with
  | zero => simp only [walkProb]; split <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun x _ => div_nonneg (ih x) (Nat.cast_nonneg _)

private theorem return_concat (n k : ℕ) (y : V) :
    walkProb G o n o * walkProb G o k y ≤ walkProb G o (n + k) y := by
  induction k generalizing y with
  | zero => by_cases hy : y = o <;> simp [walkProb, hy, walkProb_nonneg]
  | succ k ih =>
    simp only [walkProb, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ih x) (Nat.cast_nonneg _)

private theorem return_power (n k : ℕ) : walkProb G o n o ^ k ≤ walkProb G o (n * k) o := by
  induction k with
  | zero => simp [walkProb]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right ih (walkProb_nonneg G o n o)).trans
      (return_concat G o (n * k) n o)

private theorem return_le_one (hd : ∀ x, 0 < G.degree x) (n : ℕ) : walkProb G o n o ≤ 1 := by
  rw [← walk_sum_one G o hd n]
  apply Finset.single_le_sum (fun x _ => walkProb_nonneg G o n x)
  exact mem_closedWalkBall.mpr ⟨.nil, Nat.zero_le _⟩

private theorem root_le_radius (hd : ∀ x, 0 < G.degree x) {n : ℕ} (hn : 0 < n) :
    walkProb G o (2 * n) o ^ ((1 : ℝ) / (2 * n)) ≤ spectralRadius G o := by
  unfold spectralRadius
  apply le_limsup_of_frequently_le
  · rw [frequently_atTop]
    intro N
    let k := N + 1
    have hk : 0 < k := Nat.succ_pos _
    refine ⟨n * k, ?_, ?_⟩
    · exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_left k hn)
    · have hpow := return_power G o (2 * n) k
      rw [Nat.mul_assoc] at hpow
      simp only [Nat.cast_mul]
      calc _ = (walkProb G o (2 * n) o ^ k) ^ ((1 : ℝ) / (2 * (n * k))) := by
             rw [← Real.rpow_natCast_mul (walkProb_nonneg G o _ _)]
             congr 1
             field_simp
           _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (walkProb_nonneg G o _ _) k) hpow (by positivity)
  · refine ⟨1, ?_⟩
    change ∀ᶠ n : ℕ in atTop, walkProb G o (2 * n) o ^ ((1 : ℝ) / (2 * n)) ≤ 1
    exact Eventually.of_forall fun n => Real.rpow_le_one (walkProb_nonneg G o _ _)
      (return_le_one G o hd _) (by positivity)

/-- **Nonnegativity of the return spectral radius.** On a locally finite graph $G$ without
isolated vertices the return spectral radius is nonnegative at every vertex.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem spectralRadius_nonneg (hd : ∀ x, 0 < G.degree x) : 0 ≤ spectralRadius G o :=
  (Real.rpow_nonneg (walkProb_nonneg G o _ _) _).trans (root_le_radius G o hd (n := 1) zero_lt_one)

/-- **Even return bound.** On a locally finite graph without isolated vertices, the probability
of returning to the starting vertex at time $2n$ is at most its return spectral radius raised
to the power $2n$.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem even_return_le_spectralRadius_pow (hd : ∀ x, 0 < G.degree x) (n : ℕ) :
    walkProb G o (2 * n) o ≤ spectralRadius G o ^ (2 * n) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [walkProb]
  have h := root_le_radius G o hd hn
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (walkProb_nonneg G o _ _) _) h (2 * n)
  simpa only [one_div, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
    Real.rpow_inv_natCast_pow (walkProb_nonneg G o _ _) (by omega : 2 * n ≠ 0)] using hp

end MathlibExt.Probability.PercolationLocality
