/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SEPIASpatialNextGeneration

/-!
# Tests for the spatial next-generation matrix of a SEPIA network

For a single community with no mobility the susceptibles present are the population itself, and
when that population is positive the spatial allocation is one. When every community has
susceptibles present the columns of the allocation sum to one. The next-generation matrix
factors through the allocation, and when the stage exit rates are nonzero the reproduction
number of the network's next-generation construction is the spectral radius of that matrix.
-/

open Matrix
open Domains.Biology.Epidemiology.SEPIASpatial
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

-- One community with no mobility: the susceptibles present are the population itself.
example (N₀ : ℝ) :
    presentSusceptibles (n := 1) (fun _ => N₀) 1 0 0 = N₀ := by
  rw [presentSusceptibles_apply]
  simp

-- One community of positive size: the allocation is 1, so every infection stays at home.
example {N₀ : ℝ} (hN : 0 < N₀) : allocation (n := 1) (fun _ => N₀) 1 0 0 = 1 := by
  have hpos : ∀ j : Fin 1,
      0 < ∑ k, (fun _ : Fin 1 => N₀) k * (1 : Matrix (Fin 1) (Fin 1) ℝ) k j := by
    intro j
    fin_cases j
    simpa [Matrix.one_apply] using hN
  rw [allocation_apply hpos]
  simp [div_self hN.ne']

-- The columns of the allocation sum to one for any number of communities.
example {n : ℕ} {N : Fin n → ℝ} {CS : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ j, 0 < ∑ k, N k * CS k j) (j : Fin n) : ∑ i, allocation N CS i j = 1 :=
  sum_allocation_column hpos j

-- The reproduction number of the network is the spectral radius of the next-generation matrix.
example {n : ℕ} (p : Domains.Biology.Epidemiology.SEPIAModel.Params) (N : Fin n → ℝ)
    (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) (hδE : p.δE ≠ 0) (hδP : p.δP ≠ 0)
    (hI : p.η + p.γI + p.αI ≠ 0) (hγA : p.γA ≠ 0) :
    R0 (transmission p N CS CP CI CA) (transition p) =
      (spectralRadius ℂ ((nextGeneration p N CS CP CI CA).map (algebraMap ℝ ℂ))).toReal :=
  r0_transmission_transition p N CS CP CI CA hδE hδP hI hγA

-- The next-generation matrix factors through the allocation.
example {n : ℕ} (p : Domains.Biology.Epidemiology.SEPIAModel.Params) (N : Fin n → ℝ)
    (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) :
    nextGeneration p N CS CP CI CA =
      allocation N CS * ((p.βP / p.δP) • CP.transpose +
        (p.σ * p.βI / (p.η + p.γI + p.αI)) • CI.transpose +
        ((1 - p.σ) * p.βA / p.γA) • CA.transpose) :=
  nextGeneration_eq_allocation_mul p N CS CP CI CA
