/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.Training
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum

/-! # Tests for training on a single edge directed against the vertex numbering -/

noncomputable section

open CSLibExt.MachineLearning.NeuralNetworks.Training
open scoped Classical

namespace TrainingTests

private def square (x : ℝ) := x ^ 2

private def graph : Digraph (Fin 2) := ⟨fun u v => u = 1 ∧ v = 0⟩

private abbrev arch : Architecture where
  n := 2
  graph := graph
  acyclic := by
    apply Digraph.isAcyclic_iff_wellFounded.mpr
    refine Subrelation.wf ?_ (measure (fun v : Fin 2 => 1 - v.val)).wf
    rintro u v ⟨rfl, rfl⟩
    exact Nat.lt_succ_self 0
  activation _ := square

private theorem input : (1 : Fin 2) ∈ arch.graph.roots :=
  Digraph.mem_roots.mpr fun _ h => (by decide : (1 : Fin 2) ≠ 0) h.2

private theorem nonInput : (0 : Fin 2) ∉ arch.graph.roots :=
  fun h => Digraph.mem_roots.mp h 1 ⟨rfl, rfl⟩

private def output : ↥arch.graph.leaves :=
  ⟨0, Digraph.mem_leaves.mpr fun _ h => (by decide : (0 : Fin 2) ≠ 1) h.1⟩

private def edge : arch.Edge := ⟨(1, 0), rfl, rfl⟩

private theorem forward (N : Network arch) (d : arch.DataPoint ℝ) :
    N.value d 0 = square (N.bias ⟨0, nonInput⟩ + N.weight edge * d ⟨1, Or.inl input⟩) := by
  rw [Network.value_eq, dite_eq_right nonInput]
  let p : {u // arch.graph.Adj u 0} := ⟨1, rfl, rfl⟩
  rw [Finset.sum_eq_single p]
  · rw [Network.value_eq, dite_eq_left input]
    rfl
  · exact fun u _ h => (h (Subtype.ext u.property.1)).elim
  · simp

-- Input 2, target 4; use a signed residual to distinguish the two output slots.
private def datum : arch.DataPoint ℚ := fun i => if i.val = 1 then 2 else 4

private abbrev problem (r : Mathlib.Ineq) : TrainingInstance.Single square where
  arch := arch
  allowed _ := Or.inr rfl
  activeEdges := ∅
  activeNeurons := ∅
  data := {datum}
  cost := MvPolynomial.X (.inl output) - MvPolynomial.X (.inr output)
  relation := r
  threshold := 0

private theorem residual (r : Mathlib.Ineq) (N : Network arch) :
    (problem r).totalCost N = (N.bias ⟨0, nonInput⟩ + N.weight edge * 2) ^ 2 - 4 := by
  simp only [TrainingInstance.totalCost, problem, Finset.sum_singleton, map_sub,
    MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
  unfold output
  rw [forward]
  norm_num [datum, square, show (0 : Fin 2) ≠ 1 by decide]

-- Equality and weak inequality include the boundary.
example : (problem .eq).Feasible := by
  let N : Network arch := ⟨fun _ => 1, fun _ => 0⟩
  refine ⟨N, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  change (problem .eq).totalCost N = ((0 : ℚ) : ℝ)
  rw [residual]
  norm_num [N]

example : (problem .le).Feasible := by
  let N : Network arch := ⟨fun _ => 1, fun _ => 0⟩
  refine ⟨N, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  change (problem .le).totalCost N ≤ ((0 : ℚ) : ℝ)
  rw [residual]
  norm_num [N]

-- A strict improvement would require changing an inactive parameter.
private abbrev strictProblem : TrainingInstance.Strict {square} := ⟨problem .lt, rfl⟩

example : ¬strictProblem.val.Feasible := by
  rintro ⟨N, hw, hb, h⟩
  change (problem .lt).totalCost N < ((0 : ℚ) : ℝ) at h
  rw [residual, hw edge (by simp [strictProblem, problem]),
    hb ⟨0, nonInput⟩ (by simp [strictProblem, problem])] at h
  norm_num at h

-- Freeing the output bias permits a negative residual with the same fixed weight.
example : TrainingInstance.Feasible { problem .lt with activeNeurons := {0} } := by
  let N : Network arch := ⟨fun _ => 1, fun _ => -2⟩
  refine ⟨N, fun _ _ => rfl, ?_, ?_⟩
  · intro v hv
    exact (v.property (Digraph.mem_roots.mpr fun _ h => hv (Finset.mem_singleton.mpr h.2))).elim
  · change (problem .lt).totalCost N < ((0 : ℚ) : ℝ)
    rw [residual]
    norm_num [N]

end TrainingTests
