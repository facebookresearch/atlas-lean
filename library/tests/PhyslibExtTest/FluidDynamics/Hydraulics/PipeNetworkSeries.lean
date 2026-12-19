/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkSeries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix FluidDynamics.Hydraulics.PipeNetwork
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian

private abbrev pathIncidence : Matrix (Fin 3) (Fin 2) ℝ := incidenceMatrix Fin.castSucc Fin.succ
private abbrev resistance : Fin 2 → ℝ := ![2, 3]
private abbrev flows : Fin 2 → ℝ := ![-2, -2]
private abbrev heads : Fin 3 → ℝ := ![0, 8, 20]

-- Hand computation at Q = -2: the middle node balances, the two drops are
-- -8 and -12, the end-to-end drop is -20, and the branch powers are 16 and 24.
example : pathIncidence.mulVec flows = ![2, 0, -2] ∧
    -(pathIncidenceᵀ.mulVec heads) = (fun i => resistance i * flows i * |flows i|) ∧
    heads 0 - heads (Fin.last 2) = -20 ∧
    (∑ i : Fin 2, resistance i) * (-2) * |(-2 : ℝ)| = -20 ∧
    flows 0 * (heads 0 - heads 1) = 16 ∧ flows 1 * (heads 1 - heads 2) = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext v
    rw [pathIncidence, incidence_mulVec, Finset.sum_filter, Finset.sum_filter]
    fin_cases v <;> norm_num [Fin.sum_univ_two, flows, Fin.castSucc, Fin.succ, Fin.castAdd,
      Fin.castLE]
  · funext i
    simp only [Pi.neg_apply, pathIncidence, incidenceMatrix_transpose_mulVec_apply]
    fin_cases i <;> norm_num [heads, resistance, flows, Fin.castSucc, Fin.succ, Fin.castAdd,
      Fin.castLE, abs_of_nonpos]
  · norm_num [heads, Fin.last]
  · norm_num [Fin.sum_univ_two, resistance, abs_of_nonpos]
  · norm_num [flows, heads]
  · norm_num [flows, heads]

-- Client: a solution on an empty path has coincident terminals and zero drop.
example (R q : Fin 0 → ℝ) (h : Fin 1 → ℝ) (Q : ℝ)
    (hp : IsPipeFlowEquations Fin.castSucc Fin.succ R q
      (fun v => (if v = Fin.last 0 then Q else 0) - (if v = 0 then Q else 0)) h) :
    h 0 - h (Fin.last 0) = 0 := by
  calc
    h 0 - h (Fin.last 0) = (∑ i, R i) * Q * |Q| := (pipeFlowEquations_series hp).2
    _ = 0 := by simp

-- Client: any pipe-flow solution with these sources has the hand-computed
-- flows and endpoint drop, and both branches dissipate nonnegative power.
example (q : Fin 2 → ℝ) (h : Fin 3 → ℝ)
    (hp : IsPipeFlowEquations Fin.castSucc Fin.succ resistance q
      (fun v => (if v = Fin.last 2 then (-2 : ℝ) else 0) - (if v = 0 then -2 else 0)) h) :
    q = flows ∧ h 0 - h (Fin.last 2) = -20 ∧
      (∀ i : Fin 2, 0 ≤ q i * (h i.castSucc - h i.succ)) := by
  obtain ⟨hq, hdrop⟩ := pipeFlowEquations_series hp
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simpa [flows] using hq _
  · norm_num [Fin.sum_univ_two, resistance, abs_of_nonpos] at hdrop
    exact hdrop
  · intro i
    apply pipeFlowEquations_branch_dissipation_nonneg hp i
    fin_cases i <;> norm_num [resistance]
