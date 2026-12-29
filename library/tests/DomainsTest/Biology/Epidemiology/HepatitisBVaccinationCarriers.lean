/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HepatitisBVaccinationCarriers

/-! # Tests for the hepatitis B model with vaccination and carriers -/

namespace DomainsTest.Biology.Epidemiology.HepatitisBVaccinationCarriers

open Domains.Biology.Epidemiology.HepatitisBVaccinationCarriers
open MathlibExt.Biology.Epidemiology

-- Unit rates, no vertical transmission, no disease-induced mortality and no recovery of latent
-- individuals.
private def ex : Parameters where
  δ := 1
  d := 1
  r := 0
  k := 1
  w := 1
  n := 1
  μ₁ := 1
  μ₂ := 0
  β := 1
  γ := 1
  a := 1
  m := 0
  e := 1
  δ_nonneg := zero_le_one
  d_nonneg := zero_le_one
  r_nonneg := le_rfl
  k_nonneg := zero_le_one
  w_nonneg := zero_le_one
  n_nonneg := zero_le_one
  μ₁_pos := one_pos
  μ₂_nonneg := le_rfl
  β_nonneg := zero_le_one
  γ_nonneg := zero_le_one
  a_nonneg := zero_le_one
  m_nonneg := le_rfl
  e_nonneg := zero_le_one

-- The disease-free state is `(2/3, 0, 0, 0, 0, 1/3)`.
example : diseaseFreeState ex = ![2 / 3, 0, 0, 0, 0, 1 / 3] := by
  rw [diseaseFreeState_def]
  simp only [ex]
  norm_num

-- It is a zero of the right-hand sides.
example : field ex (diseaseFreeState ex) = 0 := field_diseaseFreeState ex

-- A state with no acutely infected, latent or carrier individuals is a zero of the right-hand
-- sides exactly when it is the disease-free state.
example (x : Fin 6 → ℝ) (hA : x 1 = 0) (hM : x 2 = 0) (hC : x 3 = 0) :
    field ex x = 0 ↔ x = diseaseFreeState ex :=
  field_eq_zero_iff ex x hA hM hC

-- The total population of the state `(1, 1, 1, 1, 1, 1)` changes at rate `δ - 6 μ₁ = -5`.
example : ∑ i, field ex (fun _ => 1) i = -5 := by
  rw [sum_field]
  simp only [ex, Fin.sum_const]
  norm_num

-- The latent class gains `γ A` from the acute class and loses `(μ₁ + μ₂ + a + m - r δ d) M`.
example (x : Fin 6 → ℝ) : field ex x 2 = newInfections ex x 1 - transfers ex x 1 :=
  (field_infected ex x).2.1

-- The next-generation setting: `F ≥ 0` and `V` is a nonsingular M-matrix.
example (i j : Fin 3) : 0 ≤ newInfectionMatrix ex i j := newInfectionMatrix_nonneg ex i j

example : (transitionMatrix ex).IsNonsingularMMatrix :=
  transitionMatrix_isNonsingularMMatrix (by simp only [ex]; norm_num)

-- The basic reproduction number is `1 · 1 · 1 · 3 · 2 / (1 · 2 · 2 · 3 · 2) = 1/4`.
example : NextGenerationMatrix.R0 (newInfectionMatrix ex) (transitionMatrix ex) = 1 / 4 := by
  rw [R0_eq (by simp only [ex]; norm_num)]
  simp only [ex]
  norm_num

end DomainsTest.Biology.Epidemiology.HepatitisBVaccinationCarriers
