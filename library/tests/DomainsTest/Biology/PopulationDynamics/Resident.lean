/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.Resident
import Mathlib.Tactic.NormNum

/-! # Role, proposal and reward checks for the rare-mutation chain -/

open Resident Matrix Finset Filter Topology

namespace ResidentTest

private def game : Matrix (Fin 2) (Fin 2) ℝ := !![7, 2; 5, 11]

-- With two mutants in five players the two focal individuals omit different partners.
example : residentPayoff game 5 0 1 2 = 9 / 2 ∧ mutantPayoff game 5 0 1 2 = 13 / 2 := by
  norm_num [game, residentPayoff, mutantPayoff]

-- For a population of two, only the cross-payoffs matter: the invading strategy earns 5
-- against the resident's 2. The proposal probability is 1/2, not one.
example : chain game 2 1 0 1 = (1 + Real.exp (-3))⁻¹ / 2 := by
  have h := ((rareMutation (P := Fin 2)).1 2 le_rfl 1 zero_le_one game 0
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)).1 0 1
  rw [h.2.2.2 (by decide), h.2.1]
  norm_num [game, residentPayoff, mutantPayoff, sum_range_succ, prod_range_succ]

-- A neutral mutant fixes with probability 1/3. Half the proposals are the current strategy.
example : chain game 3 0 0 0 = 5 / 6 := by
  have h := (rareMutation (P := Fin 2)).1 3 (by decide) 0 le_rfl game 0
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
  have hsum := sum_row_of_mem_rowStochastic h.2.1 0
  have h01 := h.1 0 1
  rw [Fin.sum_univ_two, h01.2.2.2 (by decide), h01.2.2.1 rfl] at hsum
  norm_num at hsum
  exact eq_sub_of_add_eq hsum |>.trans (by norm_num)

-- With only one strategy its payoff is the limiting payoff from the sole initial state.
example (π : Matrix (Fin 1) (Fin 1) ℝ) :
    Tendsto (fun n : ℕ => (chain π 2 1 ^ n) 0 0 * π 0 0) atTop (𝓝 (π 0 0)) := by
  have h := (rareMutation (P := Fin 1)).1 2 le_rfl 1 zero_le_one π 0
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
  obtain ⟨w, ⟨hw, hs, hstat⟩, _⟩ := h.2.2.2.1
  have ht := (h.2.2.2.2 w hw hs hstat 0).1
  rw [Fin.sum_univ_one] at hs
  simpa only [Fin.sum_univ_one, hs, one_mul] using ht

end ResidentTest
