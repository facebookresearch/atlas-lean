/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.OpenQuasispecies
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the steady states of the open quasispecies system

Two types, each replicating into either type with probability `1/2`, with death rates `1` and
`γ = 1`.

* With replication rates `2`, `D⁻¹ Q M` has the entries `1` and the eigenvector `(1, 1)` with
  eigenvalue `2`, which bounds the modulus of every complex eigenvalue: there is exactly one
  nonzero nonnegative steady state with total size `ln 2`, and not exactly one with total size
  `ln 3`; every such steady state has total size `ln 2` and mean fitness `2`; and the bound
  `∑_i m_i ≤ 4` gives total size at most `ln 4`.
* With replication rates `1/4`, the eigenvalue is `1/4 < 1`, and there is no nonzero nonnegative
  steady state.
-/

namespace DomainsTest.Biology.Dynamics.OpenQuasispecies

open Matrix Domains.Biology.Dynamics.OpenQuasispecies

/-- Each type replicates into either type with probability `1/2`. -/
noncomputable def Q : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem hQ : ∀ j, ∑ i, Q i j = 1 := by
  intro j
  fin_cases j <;> simp [Q, Fin.sum_univ_two] <;> norm_num

theorem hd : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> simp

theorem entries (c : ℝ) (i j : Fin 2) :
    (diagonal (![1, 1] : Fin 2 → ℝ)⁻¹ * (Q * diagonal ![c, c])) i j = c / 2 := by
  rw [diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [Q] <;> ring

theorem perron (c : ℝ) :
    (diagonal (![1, 1] : Fin 2 → ℝ)⁻¹ * (Q * diagonal ![c, c])) *ᵥ ![1, 1] = c • ![1, 1] := by
  funext i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, entries, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp

-- Replication rates `2`: the eigenvalue `2` bounds the modulus of every complex eigenvalue.
example : ∀ μ ∈ spectrum ℂ ((diagonal (![1, 1] : Fin 2 → ℝ)⁻¹ * (Q * diagonal ![2, 2])).map
    (algebraMap ℝ ℂ)), ‖μ‖ ≤ 2 := by
  obtain ⟨-, -, h⟩ := steady_state_perron (Q := Q) (m := ![2, 2]) (d := ![1, 1]) hQ hd one_pos
  exact (h (fun i j => by rw [entries]; norm_num) 2 _ hd (perron 2)).1.2

-- Every nonzero nonnegative steady state has total size `ln 2` and mean fitness `2`.
example (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i) (hu0 : u ≠ 0)
    (hF : openQuasispeciesField Q ![2, 2] ![1, 1] 1 u = 0) :
    ∑ i, u i = Real.log 2 ∧
      (∑ i, (![2, 2] : Fin 2 → ℝ) i * u i) / ∑ i, (![1, 1] : Fin 2 → ℝ) i * u i = 2 := by
  obtain ⟨-, -, h⟩ := steady_state_perron (Q := Q) (m := ![2, 2]) (d := ![1, 1]) hQ hd one_pos
  obtain ⟨-, hS, hf⟩ :=
    (h (fun i j => by rw [entries]; norm_num) 2 _ hd (perron 2)).2.2.2.1 u hu hu0 hF
  exact ⟨by simpa using hS, hf⟩

-- Exactly one with total size `ln 2`, and not exactly one with total size `ln 3`.
example : ∃! u : Fin 2 → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧
    openQuasispeciesField Q ![2, 2] ![1, 1] 1 u = 0 ∧
    ∑ i, u i = 1⁻¹ * Real.log 2 := by
  obtain ⟨-, -, h⟩ := steady_state_perron (Q := Q) (m := ![2, 2]) (d := ![1, 1]) hQ hd one_pos
  exact ((h (fun i j => by rw [entries]; norm_num) 2 _ hd (perron 2)).2.1 2 (by norm_num)).2 rfl

example : ¬ ∃! u : Fin 2 → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧
    openQuasispeciesField Q ![2, 2] ![1, 1] 1 u = 0 ∧
    ∑ i, u i = 1⁻¹ * Real.log 3 := by
  obtain ⟨-, -, h⟩ := steady_state_perron (Q := Q) (m := ![2, 2]) (d := ![1, 1]) hQ hd one_pos
  rw [(h (fun i j => by rw [entries]; norm_num) 2 _ hd (perron 2)).2.1 3 (by norm_num)]
  norm_num

-- The bound `∑_i m_i ≤ 4` gives total size at most `ln 4`, since `min_i d_i = 1`.
example (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i) (hF : openQuasispeciesField Q ![2, 2] ![1, 1] 1 u = 0) :
    ∑ i, u i ≤ Real.log 4 := by
  obtain ⟨-, -, h⟩ := steady_state_perron (Q := Q) (m := ![2, 2]) (d := ![1, 1]) hQ hd one_pos
  have hb := (h (fun i j => by rw [entries]; norm_num) 2 _ hd (perron 2)).2.2.2.2 4
    (by simp [Fin.sum_univ_two]; norm_num) (by norm_num) u hu hF
  have hmin : Finset.univ.inf' Finset.univ_nonempty (![1, 1] : Fin 2 → ℝ) = 1 :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun i _ => by fin_cases i <;> simp)
  simpa [hmin] using hb

-- Replication rates `1/4`: the eigenvalue `1/4` is below `1`, and no nonzero nonnegative steady
-- state exists.
example : ¬ ∃ u : Fin 2 → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧
    openQuasispeciesField Q ![1 / 4, 1 / 4] ![1, 1] 1 u = 0 := by
  obtain ⟨-, -, h⟩ :=
    steady_state_perron (Q := Q) (m := ![1 / 4, 1 / 4]) (d := ![1, 1]) hQ hd one_pos
  rw [(h (fun i j => by rw [entries]; norm_num) (1 / 4) _ hd (perron (1 / 4))).2.2.1]
  norm_num

end DomainsTest.Biology.Dynamics.OpenQuasispecies
