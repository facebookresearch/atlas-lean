/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.ScoreSignificance.MarkovChainImbedding

/-!
# Markov chain imbedding tests

Steps and paths of the local-score chain for thresholds `3` and `4`, the two-step block power for
a `2 × 2` block, the power sequence on `Fin 2` as a solution of the vector recurrence, Lindley's
recursion along a fixed list, a positive `2 × 2` matrix with a spectral gap, the example without a
gap, and the costs of Kadane's algorithm and of the recurrence on small inputs.
-/

namespace Cslib.Bioinformatics.Alignment.ScoreSignificance.MarkovChainImbedding

open Matrix Finset Cslib.Bioinformatics.Alignment.ScoreSignificance.SingleSequence

/-! ## The local-score chain -/

-- with threshold `3`, from state `1`, the scores `1` and `-4` lead to the Lindley values `2` and
-- `0`, both below the threshold
example : lumpedStep 3 1 1 = 2 := by decide
example : lumpedStep 3 1 (-4) = 0 := by decide
-- with threshold `3`, the score `2` from state `1` reaches the threshold and the score `5` from
-- state `2` goes past it; both land in the absorbing state `3`
example : lumpedStep 3 1 2 = Fin.last 3 := by decide
example : lumpedStep 3 2 5 = Fin.last 3 := by decide
-- with threshold `3`, the score `-7` leaves the chain in the absorbing state `3`
example : lumpedStep 3 (Fin.last 3) (-7) = Fin.last 3 := by decide

-- along the scores `1, 1, -1, 2`, the chain with threshold `3` is at state `1` after three steps
-- and absorbed after four, and the chain with threshold `4` is at state `3` after four steps
example : lumpedChain 3 (fun k (_ : Unit) => ([1, 1, -1, 2] : List ℤ).getD k 0) 3 () = 1 := by
  decide
example : lumpedChain 3 (fun k (_ : Unit) => ([1, 1, -1, 2] : List ℤ).getD k 0) 4 () =
    Fin.last 3 := by
  decide
example : lumpedChain 4 (fun k (_ : Unit) => ([1, 1, -1, 2] : List ℤ).getD k 0) 4 () = 3 := by
  decide

/-! ## Block powers, recurrence and Lindley's recursion -/

-- for a `2 × 2` block `R` and a column `v`, two steps give `Π² = [[R², v + R v], [0, 1]]`
example (R : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    fromBlocks R (replicateCol Unit v) (0 : Matrix Unit (Fin 2) ℝ) (1 : Matrix Unit Unit ℝ) ^ 2 =
      fromBlocks (R ^ 2) (replicateCol Unit (v + R *ᵥ v)) 0 1 := by
  rw [localScore_markovChainImbedding.{0}.1]
  simp [sum_range_succ]

-- on `Fin 2`, the power sequence `i ↦ Rⁱ w` starts at `w` and satisfies `x (i + 1) = R x i`, so
-- the recurrence clause applies to it
example (R : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) (j : ℕ) :
    (fun i => R ^ i *ᵥ w) j = R ^ j *ᵥ w :=
  localScore_markovChainImbedding.{0}.2.2.1 R w (fun i => R ^ i *ᵥ w) (by simp)
    (fun i => by rw [pow_succ', ← mulVec_mulVec]) j

-- along `1, -2, 3` Lindley's recursion takes the values `0, 1, 0, 3`, all at most the local score,
-- and one of them equal to it
example : (∀ j ≤ 3, ([0, 1, 0, 3] : List ℝ).getD j 0 ≤ maxSegScore [1, -2, 3]) ∧
    ∃ j ≤ 3, ([0, 1, 0, 3] : List ℝ).getD j 0 = maxSegScore [1, -2, 3] :=
  localScore_markovChainImbedding.{0}.2.2.2.2.1 [1, -2, 3]
    (fun j => ([0, 1, 0, 3] : List ℝ).getD j 0) rfl fun j hj => by
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> norm_num

/-! ## Spectral gap -/

-- This positive 2 × 2 matrix is primitive and has a spectral gap.
example : ∃ lam ν : ℝ, 0 < lam ∧ 0 ≤ ν ∧ ν < lam ∧
    HasEigenvalueGap !![(1 : ℝ) / 2, 1 / 4; 1 / 4, 1 / 2] lam ν :=
  localScore_markovChainImbedding.{0}.2.2.2.2.2.2.2.1 _
    ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num,
      1, one_pos, fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩

-- without the gap the normalized powers can fail to converge, even for the transient block of an
-- absorbing stochastic matrix
example : ∃ P : StochasticMatrix 2, P.prob (Fin.last 2) (Fin.last 2) = 1 ∧
    IsComplexDiagonalizable (transientBlock P) ∧
    HasEigenvalueGap (transientBlock P) (1 / 2) (1 / 2) ∧
      ¬ ∃ L, Filter.Tendsto (fun i : ℕ => ((1 / 2 : ℝ) ^ i)⁻¹ • transientBlock P ^ i)
        Filter.atTop (nhds L) := by
  obtain ⟨P, hP, -, -, hR, hgap, -, -, hconv⟩ :=
    localScore_markovChainImbedding.{0}.2.2.2.2.2.2.2.2.1
  exact ⟨P, hP, hR, hgap, hconv⟩

-- twice the matrix `[[0, 1/2], [1/2, 0]]` squares to the identity
example : ((2 : ℝ) • !![(0 : ℝ), 1 / 2; 1 / 2, 0]) ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Cost -/

-- on `1, -2, 3`, Kadane's algorithm returns a value `m` with local score `max 0 m`, at a charge
-- of `3 · 2` operations; the local score is `3`
example : ∃ m, (Cslib.Algorithms.Lean.TimeM.maxSubarraySum [1, -2, 3]).ret = some m ∧
    maxSegScore [1, -2, 3] = max 0 m ∧
      (Cslib.Algorithms.Lean.TimeM.maxSubarraySum ([1, -2, 3] : List ℝ)).time = 6 :=
  localScore_markovChainImbedding.{0}.2.2.2.2.2.2.2.2.2.1 [1, -2, 3] (by simp)

example : maxSegScore [1, -2, 3] = 3 := by norm_num [maxSegScore]

-- three steps of the recurrence on a `2 × 2` matrix cost `3 · (2² + 2)` operations
example (R : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) : (timedRecurrence R w 3).time = 18 := by
  rw [(localScore_markovChainImbedding.{0}.2.2.2.2.2.2.2.2.2.2 R w 3).2]
  simp

end Cslib.Bioinformatics.Alignment.ScoreSignificance.MarkovChainImbedding
