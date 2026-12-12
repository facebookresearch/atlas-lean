/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ConflictHypergraphRounding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Conflict reports, scan order and threshold ties on small alignment grids -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.ConflictHypergraphRounding

open Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
open Domains.Biology.ComputationalBiology.ConflictHypergraphRounding

private abbrev Site := Fin 2 × Fin 3
private def rows : Finset (Fin 2) := {0, 1}
private def left : Finset (Fin 3) := {0, 1}
private def right : Finset (Fin 3) := {1, 2}
private def firstScan : List Site := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
private def overlapFirst : List Site := [(1, 1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 2)]
private def E : Finset (Finset Site) := conflictEdges {(rows, left)} {(rows, right)}

-- A repeated report produces only one edge; a one-molecule report is not a quadruple.
example : conflictEdges {(rows, left), ({0}, right)} {(rows, left), (rows, right)} =
    {rows.product left, rows.product right} := by decide

-- An early choice can become redundant. A different ordering hits both edges immediately.
example : firstScan.toFinset = overlapFirst.toFinset ∧
    greedyPrune E firstScan = {(0, 0), (0, 1)} ∧ greedyPrune E overlapFirst = {(1, 1)} ∧
    IsVertexCover E {(0, 1)} := by
  unfold IsVertexCover
  decide

-- The inclusive threshold keeps a tie and excludes a zero coordinate.
example : thresholdSet (fun v : Site => if v.2 = 2 then 0 else 1 / 4) 4 = rows.product left := by
  ext v
  rcases v with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [thresholdSet, rows, left]

-- A two-vertex edge with unit weights: the LP and the pruned cover cost one, the threshold two.
example :
    let F : Finset (Finset (Fin 2)) := {Finset.univ}
    let w : Fin 2 → ℝ := fun _ => 1
    let x : Fin 2 → ℝ := fun _ => 1 / 2
    let L : List (Fin 2) := [1, 0]
    IsVertexCover F (greedyPrune F L) ∧ coverWeight w (greedyPrune F L) = 1 ∧
      coverWeight w (thresholdSet x 2) = 2 ∧ dotProduct w x = 1 := by
  dsimp only
  obtain ⟨hx, hobj, hS, _, hweight, _⟩ := singleEdge_tight (k := 2) (by decide)
  norm_cast at hS hobj hweight hx
  have hL : ([1, 0] : List (Fin 2)).toFinset = thresholdSet (fun _ => (1 : ℝ) / 2) 2 := by
    rw [hS]
    decide
  have hD : IsVertexCover ({Finset.univ} : Finset (Finset (Fin 2))) {0} := by
    simp [IsVertexCover]
  obtain ⟨_, _, hc, _⟩ := roundingChain (by decide : 0 < 2) (by decide) (fun _ => zero_le_one)
    hx hL hD
  refine ⟨hc, ?_, hweight, hobj⟩
  rw [show greedyPrune ({Finset.univ} : Finset (Finset (Fin 2))) [1, 0] = {1} by decide]
  simp [coverWeight]

-- On the three-by-three witness, four holds against the minimum cover but three fails.
example : ∃ (o d : Finset (Finset (Fin 3) × Finset (Fin 3))) (w : Fin 3 × Fin 3 → ℝ)
    (L : List (Fin 3 × Fin 3)) (D : Finset (Fin 3 × Fin 3)),
    let E := conflictEdges o d
    let C := greedyPrune E L
    IsVertexCover E C ∧ IsVertexCover E D ∧ coverWeight w D = 1 ∧
      coverWeight w C ≤ 4 * coverWeight w D ∧ ¬ coverWeight w C ≤ 3 * coverWeight w D := by
  obtain ⟨o, d, w, x, L, D, _, hw, _, hx, hLP, _, _, hL, _, hcost, hD, hmin, _⟩ :=
    four_tight_after_pruning
  obtain ⟨hc, hfour⟩ := alignmentConflictRounding o d hw hx hL hD
  refine ⟨o, d, w, L, D, hc, hD, hmin, hfour, ?_⟩
  rw [hcost, hLP, hmin]
  norm_num

end DomainsTest.Biology.ComputationalBiology.ConflictHypergraphRounding
