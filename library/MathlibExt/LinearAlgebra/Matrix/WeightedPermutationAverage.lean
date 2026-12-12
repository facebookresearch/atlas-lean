/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/FourRowPermanent.lean`, lines 17–35, in `openai/math` at
`3344da59991ed94f9ba711217b29c1d760badfa6`.
Copyright holder: not separately identified in the source file or its repository license.
Licensed under the Apache License, Version 2.0
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/LICENSE).
Authors: OpenAI, as credited in `lean/formalization.yaml`.
Adapted portions: the probability law and the formulas for its marginals, total variation,
weighted permutation average, and row power mean.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Tactic.NormNum

/-!
# Weighted permutation averages and four-row power means

A law on the permutations of `Fin 4` assigns nonnegative real weights of total one. This module
provides the coordinate marginals and total variation from the uniform law, the weighted average
of matrix products along permutations, and the normalized power mean of a row. For the uniform
law, the weighted average is the permanent divided by `24`.

The formulas follow the pinned public source, lines 17–35:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FourRowPermanent.lean#L17-L35
-/

public section

noncomputable section

namespace MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage

open scoped BigOperators

/-- A probability mass function on the permutations of the four sites `Fin 4`. -/
@[ext] structure Law where
  /-- The mass assigned to each permutation. -/
  mass : Equiv.Perm (Fin 4) → ℝ
  /-- All masses are nonnegative. -/
  mass_nonneg : ∀ σ, 0 ≤ mass σ
  /-- The masses sum to one. -/
  sum_mass : ∑ σ, mass σ = 1

namespace Law

/-- The uniform law assigns mass `1/24` to each permutation of `Fin 4`. -/
def uniform : Law where
  mass _ := 1 / 24
  mass_nonneg _ := by norm_num
  sum_mass := by
    have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      decide
    norm_num [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

/-- The mass of any single permutation under the uniform law. -/
@[simp] theorem uniform_mass (σ : Equiv.Perm (Fin 4)) : uniform.mass σ = 1 / 24 := by
  simp only [uniform]

/-- The probability that the permutation sends row `i` to column `j`. -/
def marginal (ν : Law) (i j : Fin 4) : ℝ :=
  ∑ σ, if σ i = j then ν.mass σ else 0

/-- A coordinate marginal sums the masses of precisely the permutations sending `i` to `j`. -/
theorem marginal_def (ν : Law) (i j : Fin 4) :
    ν.marginal i j = ∑ σ, if σ i = j then ν.mass σ else 0 := by
  simp only [marginal]

/-- For any given row, the column marginal probabilities sum to one. -/
theorem sum_marginal (ν : Law) (i : Fin 4) : ∑ j, ν.marginal i j = 1 := by
  simp_rw [marginal_def]
  rw [Finset.sum_comm]
  simpa using ν.sum_mass

/-- A law has uniform coordinate marginals if every row maps to every column with probability
`1/4`. -/
def UniformMarginals (ν : Law) : Prop := ∀ i j : Fin 4, ν.marginal i j = 1 / 4

/-- The pointwise criterion for uniform coordinate marginals. -/
theorem uniformMarginals_iff (ν : Law) :
    ν.UniformMarginals ↔ ∀ i j : Fin 4, ν.marginal i j = 1 / 4 := by
  simp only [UniformMarginals]

-- Postcomposing by the swap of `j` and `k` bijects the two sets of contributing permutations.
private theorem uniform_marginal_eq (i j k : Fin 4) :
    uniform.marginal i j = uniform.marginal i k := by
  rw [marginal_def, marginal_def]
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective (Equiv.swap j k)) _ _ fun σ => ?_
  have h : Equiv.swap j k (σ i) = k ↔ σ i = j := calc
    Equiv.swap j k (σ i) = k ↔ Equiv.swap j k (σ i) = Equiv.swap j k j := by
      rw [Equiv.swap_apply_left]
    _ ↔ σ i = j := (Equiv.swap j k).apply_eq_iff_eq
  simp only [Equiv.Perm.mul_apply, h, uniform_mass]

/-- Every row maps to every column with probability `1/4` under the uniform law. -/
@[simp] theorem uniform_marginal (i j : Fin 4) : uniform.marginal i j = 1 / 4 := by
  have h : (∑ k : Fin 4, uniform.marginal i k) = ∑ _ : Fin 4, uniform.marginal i j :=
    Finset.sum_congr rfl fun k _ => uniform_marginal_eq i k j
  rw [sum_marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  exact (eq_div_iff (by norm_num)).2 ((mul_comm _ _).trans h.symm)

/-- The uniform law has uniform coordinate marginals. -/
theorem uniform_uniformMarginals : uniform.UniformMarginals :=
  (uniformMarginals_iff uniform).2 uniform_marginal

/-- Finite total variation from the uniform law: half the `ℓ¹` distance between masses. -/
def totalVariation (ν : Law) : ℝ :=
  (∑ σ, |ν.mass σ - uniform.mass σ|) / 2

/-- Total variation from uniform as an explicit finite sum. -/
theorem totalVariation_def (ν : Law) :
    ν.totalVariation = (∑ σ, |ν.mass σ - 1 / 24|) / 2 := by
  simp only [totalVariation, uniform_mass]

/-- The uniform law has zero total variation from itself. -/
@[simp] theorem uniform_totalVariation : uniform.totalVariation = 0 := by
  simp [totalVariation_def]

/-- The expected product of the matrix entries `A i (σ i)` under the law on permutations `σ`. -/
def average (ν : Law) (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ σ, ν.mass σ * ∏ i, A i (σ i)

/-- The weighted average uses the permutation from rows to columns. -/
theorem average_def (ν : Law) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    ν.average A = ∑ σ, ν.mass σ * ∏ i, A i (σ i) := by
  simp only [average]

/-- A zero row makes every permutation product, and hence the weighted average, zero. -/
theorem average_eq_zero_of_zero_row (ν : Law) {A : Matrix (Fin 4) (Fin 4) ℝ} (i : Fin 4)
    (hi : ∀ j, A i j = 0) : ν.average A = 0 := by
  rw [average_def]
  exact Finset.sum_eq_zero fun σ _ => by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hi (σ i)), mul_zero]

/-- Under the uniform law the weighted average equals the Mathlib permanent divided by `24`. -/
theorem uniform_average_eq_permanent_div (A : Matrix (Fin 4) (Fin 4) ℝ) :
    uniform.average A = A.permanent / 24 := by
  -- In the permanent of the transpose, `σ` selects a column for each row of `A`.
  calc
    uniform.average A = (1 / 24) * A.transpose.permanent := by
      simp only [average_def, uniform_mass, Matrix.permanent, Matrix.transpose_apply,
        Finset.mul_sum]
    _ = A.permanent / 24 := by simp [Matrix.permanent_transpose, div_eq_mul_inv, mul_comm]

/-- The permutation matrix with a `1` at `(i, σ i)` tests the mass assigned to `σ`. -/
theorem average_permutationMatrix (ν : Law) (σ : Equiv.Perm (Fin 4)) :
    ν.average (Matrix.of fun i j => if σ i = j then 1 else 0) = ν.mass σ := by
  rw [average_def]
  refine (Finset.sum_eq_single σ (fun τ _ hτ => ?_)
    (fun h => (h (Finset.mem_univ σ)).elim)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext (Ne.symm hτ))
    have hz : ∏ i : Fin 4, (if σ i = τ i then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    simp only [Matrix.of_apply, hz, mul_zero]
  · simp [Matrix.of_apply]

/-- Agreement with the normalized permanent on *every* nonnegative matrix characterizes the
uniform law. Equality on a single matrix does not suffice. -/
theorem eq_uniform_iff_average_eq_permanent_div (ν : Law) :
    ν = uniform ↔ ∀ A : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 0 ≤ A i j) →
      ν.average A = A.permanent / 24 := by
  constructor
  · rintro rfl A _
    exact uniform_average_eq_permanent_div A
  · intro h
    ext σ
    have hσ := h (Matrix.of fun i j => if σ i = j then 1 else 0) (by
      intro i j
      simp only [Matrix.of_apply]
      split <;> norm_num)
    rw [← uniform_average_eq_permanent_div, average_permutationMatrix, average_permutationMatrix]
      at hσ
    exact hσ

end Law

/-- The normalized `L^p` mean of a nonnegative four-entry row, for `p > 0`. Both powers use real
exponents. -/
def rowPowerMean (p : ℝ) (row : Fin 4 → ℝ) : ℝ :=
  ((∑ j, row j ^ p) / 4) ^ (1 / p)

/-- The inner sum in the row power mean is normalized by the number of columns, `4`. -/
theorem rowPowerMean_def (p : ℝ) (row : Fin 4 → ℝ) :
    rowPowerMean p row = ((∑ j, row j ^ p) / 4) ^ (1 / p) := by
  simp only [rowPowerMean]

/-- At `p = 1` the row power mean is the arithmetic mean. -/
@[simp] theorem rowPowerMean_one (row : Fin 4 → ℝ) :
    rowPowerMean 1 row = (∑ j, row j) / 4 := by
  simp [rowPowerMean_def]

/-- A zero row has power mean zero at every positive exponent. -/
@[simp] theorem rowPowerMean_zero {p : ℝ} (hp : 0 < p) :
    rowPowerMean p (fun _ => 0) = 0 := by
  simp [rowPowerMean_def, hp.ne']

end MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage
