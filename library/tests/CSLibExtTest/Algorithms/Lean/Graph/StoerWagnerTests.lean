/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StoerWagner.WordRAM
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-! # Small weighted cuts and word-RAM boundary cases -/

open Finset Cslib.Algorithms.Lean.Graph
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (cutCapacity)

namespace Cslib.Algorithms.Lean.Graph.StoerWagner

private def fourWeight (i j : Fin 4) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (j = 0 ∧ i = 1) then 9
  else if (i = 0 ∧ j = 3) ∨ (j = 0 ∧ i = 3) then 1
  else if (i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2) then 1
  else if (i = 2 ∧ j = 3) ∨ (j = 2 ∧ i = 3) then 7
  else 0

private def four : WeightedGraph (Fin 4) :=
  ⟨fourWeight, fun i j => (by decide : ∀ a b, fourWeight a b = fourWeight b a) i j⟩

private def reduced := quotientWeights four (mergeMap 2 3 (by decide : (2 : Fin 4) ≠ 3))
private def pairSide : Finset {v : Fin 4 // v ≠ 3} := {⟨2, by decide⟩}

-- The last singleton's first-phase weight is 8, but its contracted pair can be cut for 2.
example : cutWeight four {3} = 8 ∧ cutWeight reduced pairSide = 2 ∧
    liftCut (mergeMap 2 3 (by decide)) pairSide = ({2, 3} : Finset (Fin 4)) := by decide

private theorem ordered : IsMaximumAdjacencyOrdering (cutCapacity
    (fun i j => (four.weight i j : ℝ))) (Equiv.refl (Fin 4)) (2, 3) := by
  rw [isMaximumAdjacencyOrdering_cutCapacity_iff
    (fun i j => congrArg (fun w : ℕ => (w : ℝ)) (four.symmetric i j))
    (fun i j => Nat.cast_nonneg _) (Equiv.refl (Fin 4)) (2, 3)]
  refine ⟨rfl, fun i j hij => ?_⟩
  have h : ∀ i j : Fin 4, i ≤ j →
      (∑ v ∈ univ.filter (· < i), four.weight j v) ≤
        ∑ v ∈ univ.filter (· < i), four.weight i v := by decide
  change (∑ v ∈ (univ.filter (· < i)).image id, (four.weight j v : ℝ)) ≤
    ∑ v ∈ (univ.filter (· < i)).image id, (four.weight i v : ℝ)
  rw [Finset.image_id]
  exact_mod_cast h i j hij

-- Exercise the proved return step: the contracted minimum, not the first phase, wins.
example : IsGlobalMin four ({2, 3} : Finset (Fin 4)) := by
  have hr : IsGlobalMin reduced pairSide := by unfold IsGlobalMin IsCut; decide
  have hne : (2 : Fin 4) ≠ 3 := by decide
  have h := isGlobalMin_finishPhase four (Equiv.refl (Fin 4)) 2 3 hne ordered (some pairSide) hr
  have he : finishPhase four 2 3 (by decide) (some pairSide) = {2, 3} := by decide
  rwa [he] at h

-- Both orientations divide the original labels and yield the same light cut.
example : cutWeight four ({2, 3} : Finset (Fin 4)) = 2 ∧ cutWeight four {0, 1} = 2 ∧
    totalWeight four = 18 := by decide

private def tight : WeightedGraph (Fin 2) where
  weight i j := if i = j then 0 else 3
  symmetric i j := by simp [eq_comm]

-- Four addressable cells and largest possible two-bit weight. Five steps are not a halt.
example : (MatrixRAM.run MatrixRAM.twoVertexProgram tight 2 5).halted = false ∧
    (MatrixRAM.run MatrixRAM.twoVertexProgram tight 2 6).halted = true ∧
      MatrixRAM.outputSide 2 (MatrixRAM.run MatrixRAM.twoVertexProgram tight 2 6) = {0} ∧
        (MatrixRAM.run MatrixRAM.twoVertexProgram tight 2 6).registers 1 = 3 := by decide

private def loops : WeightedGraph (Fin 2) where
  weight i j := if i = j then 2 else 0
  symmetric i j := by simp [eq_comm]

-- Diagonal entries may occupy the input word range but are irrelevant to the minimum cut.
example : totalWeight loops = 4 ∧ IsGlobalMin loops {0} ∧ cutWeight loops {0} = 0 := by
  exact ⟨by decide, (MatrixRAM.twoVertex_minCut loops).1, by decide⟩

end Cslib.Algorithms.Lean.Graph.StoerWagner
