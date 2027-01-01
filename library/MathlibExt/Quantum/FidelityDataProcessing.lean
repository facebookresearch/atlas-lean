/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BhattacharyyaCoeff
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Data processing for the classical fidelity

The Bhattacharyya coefficient `bhattacharyyaCoeff p q = ∑ x, √(p x * q x)` is the classical
fidelity of two probability vectors (M. A. Nielsen and I. L. Chuang, Chapter 9). It cannot
decrease when both vectors pass through the same row-stochastic matrix `S`, that is, under
the vector-matrix product `p ᵥ* S`, whose entry `j` is `∑ i, p i * S i j`. The proof applies the
Cauchy–Schwarz inequality to each output coordinate. The quantum version, for density operators
and quantum channels, is not included here.

## Main results

* `MathlibExt.Quantum.FidelityDataProcessing.bhattacharyyaCoeff_le_bhattacharyyaCoeff_vecMul`:
  for nonnegative `p`, `q` and a matrix `S` with nonnegative entries and rows summing to `1`,
  `bhattacharyyaCoeff p q ≤ bhattacharyyaCoeff (p ᵥ* S) (q ᵥ* S)`.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), Chapter 9.
-/

@[expose] public section

namespace MathlibExt.Quantum.FidelityDataProcessing

open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)
open Matrix

/-- **Data processing for the classical fidelity.** Passing two
nonnegative vectors `p` and `q` through the same row-stochastic
matrix `S` (nonnegative entries, each row summing to `1`) cannot
decrease their Bhattacharyya coefficient. -/
theorem bhattacharyyaCoeff_le_bhattacharyyaCoeff_vecMul {α β : Type*} [Fintype α] [Fintype β]
    (S : Matrix α β ℝ) (hS0 : ∀ i j, 0 ≤ S i j) (hS1 : ∀ i, ∑ j, S i j = 1)
    (p q : α → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i) :
    bhattacharyyaCoeff p q ≤ bhattacharyyaCoeff (p ᵥ* S) (q ᵥ* S) := by
  simp only [bhattacharyyaCoeff, vecMul_apply_eq_sum]
  calc ∑ i, Real.sqrt (p i * q i)
      = ∑ j, ∑ i, Real.sqrt (p i * q i) * S i j := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hS1, mul_one]
    _ ≤ ∑ j, Real.sqrt ((∑ i, p i * S i j) * (∑ i, q i * S i j)) :=
        Finset.sum_le_sum fun j _ => Real.le_sqrt_of_sq_le <|
          Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (hp0 i) (hS0 i j))
            (fun i _ => mul_nonneg (hq0 i) (hS0 i j)) fun i _ => by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg (hp0 i) (hq0 i)), sq, mul_mul_mul_comm]

end MathlibExt.Quantum.FidelityDataProcessing

end
