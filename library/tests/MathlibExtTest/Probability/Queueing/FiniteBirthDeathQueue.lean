/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.FiniteBirthDeathQueue
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.BirthDeathStationary
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the finite-capacity and finite-source queues

* With capacity `1` the M/M/1/K matrix is the two-state matrix `[[-λ, λ], [μ, -μ]]` of the
  single-server loss system.
* The matrices for capacity `2` with `λ = 2`, `μ = 3`, and for `2` machines with `λ = 1`, `μ = 3`,
  entry by entry, boundary rows included.
* Both are rate matrices and irreducible for positive rates, and their entry lemmas give the
  hypotheses of `finite_birth_death_stationary_law`.
* The hypotheses matter: with `λ < 0` the M/M/1/K matrix is no rate matrix, and with `μ = 0`
  state `1` does not lead to state `0`.
* The bundle `finiteBirthDeathQueueRateMatrices` projects to the two matrices; with capacity `1`
  and one machine both are the two-state matrix `[[-λ, λ], [μ, -μ]]`.
-/

open ProbabilityTheory Matrix

-- Capacity `1`: the single-server loss system, with no waiting room.
example (lam mu : ℝ) : mm1kRateMatrix 1 lam mu = !![-lam, lam; mu, -mu] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mm1kRateMatrix]

-- Capacity `2`, `λ = 2`, `μ = 3`: in state `0` only an arrival, in state `2` only a service.
example : mm1kRateMatrix 2 2 3 = !![-2, 2, 0; 3, -5, 2; 0, 3, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mm1kRateMatrix]

-- Two machines, `λ = 1`, `μ = 3`: failures at rates `2` and `1`, none once both are down.
example : finiteSourceRateMatrix 2 1 3 = !![-2, 2, 0; 3, -4, 1; 0, 3, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [finiteSourceRateMatrix]

example : IsRateMatrix (mm1kRateMatrix 2 2 3) :=
  isRateMatrix_mm1kRateMatrix (by norm_num) (by norm_num)

example : IsRateMatrix (finiteSourceRateMatrix 2 1 3) :=
  isRateMatrix_finiteSourceRateMatrix (by norm_num) (by norm_num)

-- With both machines down, the chain still reaches the state with none down.
example : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < finiteSourceRateMatrix 2 1 3 a b) 2 0 :=
  reflTransGen_finiteSourceRateMatrix (by norm_num) (by norm_num) 2 0

-- The entry lemmas give the hypotheses of `finite_birth_death_stationary_law`, here its detailed
-- balance conclusion for the M/M/1/K queue.
example {K : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    IsDetailedBalance (fun i => finiteBirthDeathWeight (mm1kRateMatrix K lam mu) i /
      ∑ j, finiteBirthDeathWeight (mm1kRateMatrix K lam mu) j) (mm1kRateMatrix K lam mu) :=
  (finite_birth_death_stationary_law (isRateMatrix_mm1kRateMatrix hlam hmu.le)
    (fun _ _ => mm1kRateMatrix_eq_zero) (fun k => by simpa using hmu)).1

example {N : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    IsDetailedBalance (fun i => finiteBirthDeathWeight (finiteSourceRateMatrix N lam mu) i /
      ∑ j, finiteBirthDeathWeight (finiteSourceRateMatrix N lam mu) j)
      (finiteSourceRateMatrix N lam mu) :=
  (finite_birth_death_stationary_law (isRateMatrix_finiteSourceRateMatrix hlam hmu.le)
    (fun _ _ => finiteSourceRateMatrix_eq_zero) (fun k => by simpa using hmu)).1

-- A negative arrival rate gives a negative upward entry, so no rate matrix.
example : ¬ IsRateMatrix (mm1kRateMatrix 1 (-1) 1) := fun h => by
  have h01 := h.nonneg_of_ne (i := 0) (j := 1) (by decide)
  norm_num [mm1kRateMatrix] at h01

-- With no service, every transition of positive rate goes up, so state `1` never leads to `0`.
example (lam : ℝ) :
    ¬ Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < mm1kRateMatrix 1 lam 0 a b) 1 0 := by
  intro h
  have key : ∀ a b : Fin 2,
      Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < mm1kRateMatrix 1 lam 0 a b) a b → a ≤ b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨-, hpos⟩ := hbc
      fin_cases b <;> fin_cases c
      · exact le_rfl
      · decide
      · norm_num [mm1kRateMatrix] at hpos
      · exact le_rfl
  exact absurd (key 1 0 h) (by decide)

-- The bundle records the two matrices.
example (K N : ℕ) (lam mu : ℝ) :
    (finiteBirthDeathQueueRateMatrices K N lam mu).1 = mm1kRateMatrix K lam mu := rfl

example (K N : ℕ) (lam mu : ℝ) :
    (finiteBirthDeathQueueRateMatrices K N lam mu).2 = finiteSourceRateMatrix N lam mu := rfl

-- Capacity `1` and one machine: both components are two-state matrices.
example (lam mu : ℝ) :
    (finiteBirthDeathQueueRateMatrices 1 1 lam mu).1 = !![-lam, lam; mu, -mu] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finiteBirthDeathQueueRateMatrices, mm1kRateMatrix]

example (lam mu : ℝ) :
    (finiteBirthDeathQueueRateMatrices 1 1 lam mu).2 = !![-lam, lam; mu, -mu] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finiteBirthDeathQueueRateMatrices, finiteSourceRateMatrix]
