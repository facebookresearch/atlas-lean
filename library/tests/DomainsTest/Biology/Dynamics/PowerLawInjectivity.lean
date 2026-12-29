/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PowerLawInjectivity
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Tests for power-law kinetics: a rate with exponent one; mass-action kinetics as the power-law
kinetics whose kinetic order has natural entries; the species formation rate function, the
mass-action field of `network A V`, of the one-species network `0 → X`, `X → 0` with kinetic order
`(0, 2)`, which vanishes at `x = 2` for the rate constants `(4, 1)`, and the stoichiometric
subspace of that network, the image of its column vectors; a reduced basis `(1, 1)` of the orthogonal complement of the image of
the column `(1, -1)`, and the first component of the extended rate function; a product of
`1 × 1` minors; and the zero matrix, which is injective over every kinetic order. -/

namespace DomainsTest.Biology.Dynamics.PowerLawInjectivity

open Domains.Biology.Dynamics.PowerLawInjectivity
open Matrix

-- One reaction with rate constant `2` and exponent `1`, at the concentration `3`.
example : powerLawKinetics ![2] !![(1 : ℝ)] ![3] = ![6] := by
  funext j
  fin_cases j
  simp [powerLawKinetics_apply]
  norm_num

-- With natural exponents, the power-law rates are the mass-action rates.
example {n m : ℕ} (κ : Fin m → ℝ) (Y : Fin m → Fin n → ℕ) (c : Fin n → ℝ) (j : Fin m) :
    powerLawKinetics κ (Matrix.of fun j i => (Y j i : ℝ)) c j = κ j * ∏ i, c i ^ Y j i := by
  simp [powerLawKinetics_apply, Real.rpow_natCast]

-- The network `0 → X`, `X → 0` with stoichiometric matrix `(1, -1)`, kinetic order `(0, 2)` and
-- rate constants `(4, 1)`: its rate function `4 - x²` vanishes at `x = 2`.
example : (network !![1, -1] !![0; 2]).massActionField ![4, 1] ![2] = ![0] := by
  rw [massActionField_network]
  funext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, powerLawKinetics_apply, Fin.sum_univ_two]
  norm_num

-- The stoichiometric subspace of that network is the image of `(1, -1)`.
example : (network !![(1 : ℝ), -1] !![0; 2]).stoichiometricSubspace =
    LinearMap.range (!![(1 : ℝ), -1]).mulVecLin :=
  stoichiometricSubspace_network _ _

-- In `network A V`, the second reaction has the kinetic order's row `2` as its source and `2 - 1`,
-- that row plus the column `-1` of the stoichiometric matrix, as its product.
example : (network !![(1 : ℝ), -1] !![0; 2]).src 1 = ![2] ∧
    (network !![(1 : ℝ), -1] !![0; 2]).prod 1 = ![1] := by
  rw [network_src, network_prod]
  constructor
  · funext i
    fin_cases i
    simp
  · funext i
    fin_cases i
    simp
    norm_num

-- `(1, 1)` is a reduced basis of the orthogonal complement of the image of the column `(1, -1)`,
-- the stoichiometric matrix of one reaction converting the second species into the first.
example : IsReducedBasis (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) (by norm_num) ![![1, 1]] := by
  rw [isReducedBasis_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [linearIndependent_unique_iff]
    intro h
    have := congrFun h 0
    simp at this
  · ext x
    rw [Set.range_unique, Submodule.mem_span_singleton, LinearMap.mem_ker,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨a, rfl⟩
      funext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro hx
      have h0 := congrFun hx 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      refine ⟨x 0, ?_⟩
      funext i
      fin_cases i
      · simp
      · simp
        linarith
  · intro i j
    fin_cases i
    fin_cases j
    simp

-- For that basis, the first component of the extended rate function is the conservation law
-- `c₀ + c₁`.
example (κ : Fin 1 → ℝ) (V : Matrix (Fin 1) (Fin 2) ℝ) (c : Fin 2 → ℝ) :
    extendedRate (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) ![![1, 1]] κ V c 0 = c 0 + c 1 := by
  rw [extendedRate_apply]
  simp [dotProduct, Fin.sum_univ_two]

-- The product of the `1 × 1` minors `2` and `3`.
example : minorProduct (s := 1) !![(2 : ℝ)] !![(3 : ℝ)] {0} {0} (Finset.card_singleton 0)
    (Finset.card_singleton 0) = 6 := by
  rw [minorProduct_def]
  simp [Matrix.det_unique, Finset.orderEmbOfFin_singleton]
  norm_num

-- The zero matrix is injective over every kinetic order: only equal vectors are compatible.
example {n m : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) : IsInjectiveOver 0 V := by
  rw [isInjectiveOver_iff]
  rintro κ - a b - - ⟨x, hx⟩ -
  simp only [Matrix.mulVecLin_apply, Matrix.zero_mulVec] at hx
  exact sub_eq_zero.1 hx.symm

end DomainsTest.Biology.Dynamics.PowerLawInjectivity
