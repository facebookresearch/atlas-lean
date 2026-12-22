/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EvolutionaryFolkTheoremTendsto
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A boundary limit and a stationary counterexample

The first strategy always earns one and the second always earns zero. An interior orbit
converges to the first vertex, but the second vertex is itself a constant non-Nash orbit.
-/

open Filter Matrix Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

example : IsNash !![1, 1; 0, 0] ![1, 0] := by
  let x (t : ℝ) := ![Real.sigmoid t, 1 - Real.sigmoid t]
  have hx : IsReplicatorSolution !![1, 1; 0, 0] x := by
    intro i t _
    fin_cases i <;> simp [replicatorField_apply, x, mulVec, dotProduct, Fin.sum_univ_two]
    · exact Real.hasDerivAt_sigmoid t
    · convert (Real.hasDerivAt_sigmoid t).const_sub 1 using 1
      ring
  have hpos : ∀ i, 0 < x 0 i := by
    intro i
    fin_cases i <;> norm_num [x]
  refine isNash_of_tendsto hx ⟨fun i => (hpos i).le, by simp [x, Fin.sum_univ_two]⟩ hpos ?_
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact Real.tendsto_sigmoid_atTop
  · simpa [x] using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_sigmoid_atTop

-- Without initial positivity the same conclusion would fail even for a constant solution.
example : IsReplicatorSolution !![1, 1; 0, 0] (fun _ => ![0, 1]) ∧
    ![0, 1] ∈ simplex (Fin 2) ∧ ¬ IsNash !![1, 1; 0, 0] ![0, 1] := by
  refine ⟨?_, ⟨fun i => ?_, by norm_num [Fin.sum_univ_two]⟩, ?_⟩
  · intro i t _
    fin_cases i <;> simp [replicatorField_apply, mulVec, dotProduct, Fin.sum_univ_two,
      hasDerivAt_const]
  · fin_cases i <;> norm_num
  · intro hnash
    have := (isNash_iff_forall_pure_payoff_le.mp hnash).2 0
    norm_num [mulVec, dotProduct, Fin.sum_univ_two] at this
