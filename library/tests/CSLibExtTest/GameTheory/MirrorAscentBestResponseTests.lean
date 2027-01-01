/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GameTheory.MirrorAscentBestResponse
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Tests for mirror ascent against a best-responding opponent

* A game whose rows and columns all sum to zero has value `0`, and the uniform strategy has gap
  `0`.
* Rock–paper–scissors from the uniform strategy: the gap is `0`, so the step size is `0` and the
  constant sequence is a run; the theorem applies to it.
* Matching pennies from `(3/4, 1/4)`: the gap is `1/2`, the step size with `R = 2` is `1/2`, the
  second column is a best response, and the next strategy puts the weight `3 / (3 + e)` on the first
  row.
-/

open Matrix Convexity Real Finset Filter Topology
open MathlibExt.GameTheory.ZeroSumOptimal Cslib.GameTheory.MirrorAscentBestResponse

namespace CSLibExtTest.GameTheory.MirrorAscentBestResponse

/-- The uniform strategy on `Fin k`. -/
noncomputable def unif (k : ℕ) [NeZero k] : StdSimplex ℝ (Fin k) :=
  StdSimplex.ofWeights (fun _ ↦ 1 / (k : ℝ)) (fun _ ↦ by positivity) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_self (Nat.cast_ne_zero.2 (NeZero.ne k))])

theorem unif_weights (k : ℕ) [NeZero k] (i : Fin k) : (unif k).weights i = 1 / (k : ℝ) :=
  StdSimplex.ofWeights_weights _ _ _ i

/-- A game whose rows and columns all sum to zero has value `0`, and the uniform strategy has
gap `0`. -/
theorem value_and_gap_unif {k : ℕ} [NeZero k] (A : Matrix (Fin k) (Fin k) ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0) :
    (∀ q : StdSimplex ℝ (Fin k), (unif k).weights ⬝ᵥ (A *ᵥ q.weights) = 0) ∧
    (⨆ p : StdSimplex ℝ (Fin k), ⨅ q : StdSimplex ℝ (Fin k), p.weights ⬝ᵥ (A *ᵥ q.weights)) = 0 ∧
    gap A (unif k) = 0 := by
  have h1 : ∀ q : StdSimplex ℝ (Fin k), (unif k).weights ⬝ᵥ (A *ᵥ q.weights) = 0 := by
    intro q
    simp only [dotProduct, mulVec, unif_weights, ← mul_sum]
    rw [sum_comm]
    simp only [← sum_mul, hcol, zero_mul, sum_const_zero, mul_zero]
  have h2 : ∀ p : StdSimplex ℝ (Fin k), p.weights ⬝ᵥ (A *ᵥ (unif k).weights) = 0 := by
    intro p
    simp only [dotProduct, mulVec, unif_weights, ← sum_mul, hrow, zero_mul, mul_zero,
      sum_const_zero]
  have hinf : (⨅ q : StdSimplex ℝ (Fin k), (unif k).weights ⬝ᵥ (A *ᵥ q.weights)) = 0 := by
    simp only [h1, ciInf_const]
  have hbdd : BddAbove (Set.range fun p : StdSimplex ℝ (Fin k) ↦
      ⨅ q : StdSimplex ℝ (Fin k), p.weights ⬝ᵥ (A *ᵥ q.weights)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (ciInf_le (bddBelow_payoff_left A p) (unif k)).trans (h2 p).le
  have hv : (⨆ p : StdSimplex ℝ (Fin k), ⨅ q : StdSimplex ℝ (Fin k),
      p.weights ⬝ᵥ (A *ᵥ q.weights)) = 0 :=
    le_antisymm (ciSup_le fun p ↦ (ciInf_le (bddBelow_payoff_left A p) (unif k)).trans (h2 p).le)
      (hinf ▸ le_ciSup hbdd (unif k))
  exact ⟨h1, hv, by rw [gap, hv, hinf, sub_zero]⟩

/-! ### Rock–paper–scissors -/

/-- Rock–paper–scissors, the payoffs of the row player. -/
def rps : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 1; 1, 0, -1; -1, 1, 0]

theorem rps_props : (∀ i, ∑ j, rps i j = 0) ∧ (∀ j, ∑ i, rps i j = 0) ∧
    ∀ i i' j, |rps i j - rps i' j| ≤ 2 := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i i' j ↦ ?_⟩
  · fin_cases i <;> simp [rps, Fin.sum_univ_three]
  · fin_cases j <;> simp [rps, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases i' <;> fin_cases j <;> norm_num [rps]

/-- From the uniform strategy the gap is `0`. -/
theorem gap_rps : gap rps (unif 3) = 0 :=
  (value_and_gap_unif rps rps_props.1 rps_props.2.1).2.2

/-- The constant sequence at the uniform strategy, against the first column, is a run, and the
theorem applies to it. -/
example : ∃ p, IsMaximinStrategy rps p ∧
    ∀ i, Tendsto (fun _ : ℕ ↦ (unif 3).weights i) atTop (𝓝 (p.weights i)) := by
  have h1 := (value_and_gap_unif rps rps_props.1 rps_props.2.1).1
  refine (mirrorAscent_bestResponse rps two_pos rps_props.2.2 (fun _ ↦ unif 3) (fun _ ↦ 0)
    (fun i ↦ by rw [unif_weights]; norm_num) (fun t q ↦ ?_) (fun t i ↦ ?_)).2.2.2.2.2
  · rw [h1]
    simp [unif_weights, rps, Fin.sum_univ_three]
  · simp only [gap_rps, mul_zero, zero_div, zero_mul, exp_zero, mul_one,
      StdSimplex.total_of_fintype, div_one]

/-! ### Matching pennies -/

/-- Matching pennies, the payoffs of the row player. -/
def mp : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

/-- The row strategy `(3/4, 1/4)`. -/
noncomputable def xp : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![3 / 4, 1 / 4] (fun i ↦ by fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

theorem xp_weights (i : Fin 2) : xp.weights i = ![3 / 4, 1 / 4] i :=
  StdSimplex.ofWeights_weights _ _ _ i

/- The payoff of `(3/4, 1/4)` against a column strategy `q`. -/
theorem payoff_xp (q : StdSimplex ℝ (Fin 2)) :
    xp.weights ⬝ᵥ (mp *ᵥ q.weights) = q.weights 0 - 1 / 2 := by
  have h := q.total_fin_two
  simp only [dotProduct, mulVec, Fin.sum_univ_two, xp_weights, mp]
  norm_num
  linarith

/-- The gap of `(3/4, 1/4)` is `1/2`. -/
theorem gap_xp : gap mp xp = 1 / 2 := by
  have hv := (value_and_gap_unif mp (fun i ↦ by fin_cases i <;> simp [mp, Fin.sum_univ_two])
    (fun j ↦ by fin_cases j <;> simp [mp, Fin.sum_univ_two])).2.1
  have hinf : (⨅ q : StdSimplex ℝ (Fin 2), xp.weights ⬝ᵥ (mp *ᵥ q.weights)) = -(1 / 2) := by
    refine le_antisymm ?_ (le_ciInf fun q ↦ ?_)
    · refine (ciInf_le (bddBelow_payoff_left mp xp) (StdSimplex.single 1)).trans_eq ?_
      rw [payoff_xp]
      simp [StdSimplex.single]
    · rw [payoff_xp]
      linarith [q.weights_nonneg 0]
  rw [gap, hv, hinf]
  ring

/-- With `R = 2`, the step size is `1/2`. -/
example : 4 * gap mp xp / 2 ^ 2 = 1 / 2 := by rw [gap_xp]; norm_num

/-- The second column is a best response to `(3/4, 1/4)`. -/
example (q : StdSimplex ℝ (Fin 2)) :
    ∑ i, xp.weights i * mp i 1 ≤ xp.weights ⬝ᵥ (mp *ᵥ q.weights) := by
  rw [payoff_xp]
  simp only [Fin.sum_univ_two, xp_weights, mp]
  norm_num

/-- The next strategy puts the weight `3 / (3 + e)` on the first row. -/
example : xp.weights 0 * exp (1 / 2 * mp 0 1) /
    ∑ k, xp.weights k * exp (1 / 2 * mp k 1) = 3 / (3 + exp 1) := by
  simp only [Fin.sum_univ_two, xp_weights, mp]
  norm_num
  have he : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
  have h1 : exp (-(1 / 2)) = (exp (1 / 2))⁻¹ := exp_neg _
  rw [h1]
  have hpos := exp_pos (1 / 2)
  field_simp
  rw [← he]
  ring

end CSLibExtTest.GameTheory.MirrorAscentBestResponse
