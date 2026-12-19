/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkovJumps
import all MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path

/-!
# Tests for Markov jump counts and Markov rewards

* For every rate matrix, the times that the chain spends in the states sum to $t$. Accordingly
  the reward formulas for all states $a$ sum, by the Chapman–Kolmogorov identity
  $\sum_a P_{ia}(s)\, P_{aj}(t-s) = P_{ij}(t)$, to $t\,P_{ij}(t)$ jointly with the end state
  $X_t = j$, and to $t$ given $X_t = j$ when $P_{ij}(t) > 0$.
* The zero matrix on two states is a rate matrix whose chain never jumps: $P(s) = e^{0} = 1$ for
  every $s$. The expected number of jumps from `0` to `1` up to time $t$ is $0$, jointly with any
  end state, also in the matrix form, and given $X_t = 0$ for the chain started at `0`. Started
  at `0`, the chain stays at `0`: the expected time in `0` up to time $t$, jointly with
  $X_t = 0$ and given $X_t = 0$, is $t$.
* For every rate matrix, no jump is expected by time $0$.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.MarkovJumps

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {Q : Matrix ι ι ℝ}

-- The right-hand sides of the reward formulas for all states `a` sum to `t P_ij(t)`.
omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem sum_intervalIntegral_ctmcTransition (i j : ι) (t : ℝ) :
    ∑ a, ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) a j =
      t * ctmcTransition Q t i j := by
  have hc : ∀ a, Continuous fun s => ctmcTransition Q s i a * ctmcTransition Q (t - s) a j :=
    fun a => (continuous_ctmcTransition_apply Q i a).mul
      ((continuous_ctmcTransition_apply Q a j).comp (continuous_const.sub continuous_id))
  rw [← intervalIntegral.integral_finsetSum
    (f := fun a s => ctmcTransition Q s i a * ctmcTransition Q (t - s) a j)
    fun a _ => (hc a).intervalIntegrable 0 t]
  have h : ∀ s : ℝ, ∑ a, ctmcTransition Q s i a * ctmcTransition Q (t - s) a j =
      ctmcTransition Q t i j := by
    intro s
    rw [← Matrix.mul_apply, ← ctmcTransition_add, show s + (t - s) = t by ring]
  simp_rw [h]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

-- The expected times in the states, jointly with the end state `X_t = j`, sum to `t P_ij(t)`.
example (hQ : IsRateMatrix Q) (i j : ι) (t : ℝ≥0) :
    ∑ a, ∫ ω, ctmcOccupationTime Q i a t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω
        ∂ctmcInputMeasure hQ = t * ctmcTransition Q t i j := by
  simp_rw [fun a => ((hQ.expectation_ctmcJumpCount_ctmcOccupationTime i j t).2 a).1]
  exact sum_intervalIntegral_ctmcTransition i j t

-- Given `X_t = j`, with `P_ij(t) > 0`, the expected times in the states sum to `t`.
example (hQ : IsRateMatrix Q) (i j : ι) (t : ℝ≥0) (hP : 0 < ctmcTransition Q t i j) :
    ∑ a, ∫ ω, ctmcOccupationTime Q i a t ω
        ∂(ctmcInputMeasure hQ)[|{ω | ctmcPath Q i ω t = j}] = t := by
  simp_rw [fun a => ((hQ.expectation_ctmcJumpCount_ctmcOccupationTime i j t).2 a).2 hP]
  rw [← Finset.sum_div, sum_intervalIntegral_ctmcTransition, mul_div_assoc, div_self hP.ne',
    mul_one]

-- For every rate matrix, no jump is expected by time `0`.
example (hQ : IsRateMatrix Q) {a b : ι} (hab : a ≠ b) (i j : ι) :
    ∫⁻ ω, ctmcJumpCount Q i a b 0 ω * {ω | ctmcPath Q i ω 0 = j}.indicator 1 ω
        ∂ctmcInputMeasure hQ = 0 := by
  rw [((hQ.expectation_ctmcJumpCount_ctmcOccupationTime i j 0).1 a b hab).1]
  simp

end General

section Zero

private theorem isRateMatrix_zero : IsRateMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩

private theorem ctmcTransition_zero_matrix (s : ℝ) :
    ctmcTransition (0 : Matrix (Fin 2) (Fin 2) ℝ) s = 1 := by
  simp [ctmcTransition]

-- The chain of the zero matrix makes no jump from `0` to `1` in expectation.
example (i j : Fin 2) (t : ℝ≥0) :
    ∫⁻ ω, ctmcJumpCount 0 i 0 1 t ω * {ω | ctmcPath 0 i ω t = j}.indicator 1 ω
        ∂ctmcInputMeasure isRateMatrix_zero = 0 := by
  rw [((isRateMatrix_zero.expectation_ctmcJumpCount_ctmcOccupationTime i j t).1 0 1
    (by decide)).1]
  simp

-- The same, through the matrix form.
example (i j : Fin 2) (t : ℝ≥0) :
    ∫⁻ ω, ctmcJumpCount 0 i 0 1 t ω * {ω | ctmcPath 0 i ω t = j}.indicator 1 ω
        ∂ctmcInputMeasure isRateMatrix_zero = 0 := by
  rw [((isRateMatrix_zero.expectation_ctmcJumpCount_ctmcOccupationTime i j t).1 0 1
    (by decide)).2.2]
  simp

-- Given `X_t = 0`, the chain of the zero matrix started at `0` makes no jump from `0` to `1`.
example (t : ℝ≥0) :
    ∫⁻ ω, ctmcJumpCount 0 0 0 1 t ω
        ∂(ctmcInputMeasure isRateMatrix_zero)[|{ω | ctmcPath 0 0 ω t = 0}] = 0 := by
  have hP : 0 < ctmcTransition (0 : Matrix (Fin 2) (Fin 2) ℝ) t 0 0 := by
    simp [ctmcTransition_zero_matrix]
  rw [((isRateMatrix_zero.expectation_ctmcJumpCount_ctmcOccupationTime 0 0 t).1 0 1
    (by decide)).2.1 hP]
  simp

-- Started at `0`, the chain of the zero matrix spends all of `[0, t]` in `0`.
example (t : ℝ≥0) :
    ∫ ω, ctmcOccupationTime 0 0 0 t ω * {ω | ctmcPath 0 0 ω t = 0}.indicator 1 ω
        ∂ctmcInputMeasure isRateMatrix_zero = t := by
  rw [((isRateMatrix_zero.expectation_ctmcJumpCount_ctmcOccupationTime 0 0 t).2 0).1]
  simp [ctmcTransition_zero_matrix]

-- The same, given the end state `X_t = 0`, which has probability `1`.
example (t : ℝ≥0) :
    ∫ ω, ctmcOccupationTime 0 0 0 t ω
        ∂(ctmcInputMeasure isRateMatrix_zero)[|{ω | ctmcPath 0 0 ω t = 0}] = t := by
  have hP : 0 < ctmcTransition (0 : Matrix (Fin 2) (Fin 2) ℝ) t 0 0 := by
    simp [ctmcTransition_zero_matrix]
  rw [((isRateMatrix_zero.expectation_ctmcJumpCount_ctmcOccupationTime 0 0 t).2 0).2 hP]
  simp [ctmcTransition_zero_matrix]

end Zero

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.MarkovJumps
