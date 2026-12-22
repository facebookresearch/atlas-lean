/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.AverageConsensus
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Filter Matrix
open scoped Topology

namespace EndpointMapMultigraph

private def start (_ : Unit) : Fin 2 := 0
private def finish (_ : Unit) : Fin 2 := 1
private def weight (_ : Unit) : ℝ := 2

private theorem weight_pos (e : Unit) : 0 < weight e := by norm_num [weight]
private theorem ends_ne (e : Unit) : start e ≠ finish e := by
  change (0 : Fin 2) ≠ 1
  decide

private theorem pair_connected : (underlyingGraph start finish).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨0⟩⟩
  intro i j
  have h := (underlyingGraph_adj_of_ne start finish (ends_ne ())).reachable
  fin_cases i <;> fin_cases j
  · exact .rfl
  · exact h
  · exact h.symm
  · exact .rfl

private def initial : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]

private theorem initial_average : vertexAverage initial = 2 := by
  norm_num [vertexAverage, initial, Fin.sum_univ_two]

-- The actual trajectory from unequal coordinates preserves their mean, including at time zero.
example (t : ℝ) (ht : 0 ≤ t) :
    vertexAverage (laplacianTrajectory start finish weight initial t) = 2 := by
  have h := isLaplacianFlow_laplacianTrajectory start finish weight initial
  rw [h.vertexAverage_eq_initial ht, laplacianTrajectory_zero, initial_average]

private theorem unequal_to_consensus : averageConsensusVector initial ≠ initial := by
  intro h
  have h' : vertexAverage initial = (3 : ℝ) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [initial_average] at h'
  norm_num at h'

-- Strict decay at positive times is nonvacuous for this initial vector.
example (t : ℝ) (ht : 0 < t) :
    ‖laplacianTrajectory start finish weight initial t - averageConsensusVector initial‖ <
      ‖initial - averageConsensusVector initial‖ := by
  have hf := isLaplacianFlow_laplacianTrajectory start finish weight initial
  have h := hf.norm_sub_averageConsensusVector_le (fun e ↦ (weight_pos e).le)
    (by decide) ht.le
  rw [laplacianTrajectory_zero] at h
  have hgap := (algebraicConnectivity_pos_iff start finish weight_pos ends_ne
    (by decide)).2 pair_connected
  have hfactor : Real.exp (-algebraicConnectivity start finish weight * t) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hgap) ht
  have hnorm : 0 < ‖initial - averageConsensusVector initial‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr unequal_to_consensus.symm)
  exact h.trans_lt (by simpa using mul_lt_mul_of_pos_right hfactor hnorm)

-- Both the vector and the matrix limits are specialized to numerical values.
example : Tendsto (laplacianTrajectory start finish weight initial) atTop
    (𝓝 (WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 : ℝ)))) := by
  have hf := isLaplacianFlow_laplacianTrajectory start finish weight initial
  have h := hf.tendsto_averageConsensusVector weight_pos ends_ne (by decide) pair_connected
  simpa [averageConsensusVector, initial_average] using h

example : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • laplacian start finish weight)) atTop
    (𝓝 (Matrix.of (fun _ _ : Fin 2 ↦ (2 : ℝ)⁻¹))) := by
  simpa using tendsto_exp_neg_laplacian weight_pos ends_ne (by decide) pair_connected

private def noEnd : Empty → Fin 2 := Empty.elim
private def noWeight : Empty → ℝ := Empty.elim

private theorem edgeless : underlyingGraph noEnd noEnd = ⊥ := by
  ext i j
  rw [underlyingGraph_adj]
  simp

private theorem edgeless_mean (i : Fin 2) : componentAverage noEnd noEnd i initial = initial i := by
  classical
  have hi : (Finset.univ.filter fun j ↦ (underlyingGraph noEnd noEnd).Reachable i j) = {i} := by
    ext j
    simp [edgeless, SimpleGraph.reachable_bot, eq_comm]
  simp [componentAverage, hi]

-- With no edge, the two different singleton means prevent convergence to any constant.
example (r : ℝ) : ¬ Tendsto (laplacianTrajectory noEnd noEnd noWeight initial) atTop
    (𝓝 (WithLp.toLp 2 (fun _ : Fin 2 ↦ r))) := by
  have h := isLaplacianFlow_laplacianTrajectory noEnd noEnd noWeight initial
  refine h.not_tendsto_const_of_componentAverage_ne
    (fun e ↦ e.elim) (fun e ↦ e.elim) (a := 0) (b := 1) ?_ r
  rw [laplacianTrajectory_zero, edgeless_mean, edgeless_mean]
  norm_num [initial]

end EndpointMapMultigraph
