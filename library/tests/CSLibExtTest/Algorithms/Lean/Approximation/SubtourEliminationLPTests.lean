/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.SubtourEliminationLP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! # Tests for the subtour elimination LP

The instance is four cities on a unit square: adjacent corners at distance `1`, opposite corners
at distance `2`. The tests read entries and edge costs (an entry outside the list is `0`, and an
edge's cost is read in the row of its smaller endpoint), check that the square is metric while an
asymmetric matrix and a matrix breaking the triangle inequality are not, evaluate cut values of
the Hamiltonian cycle `0, 1, 2, 3, 0`, and show that a vector meeting every degree constraint
can break a cut constraint (two disjoint edges of weight `2`), which a global minimum cut detects.
They then instantiate the results on the square: the cycle is feasible with objective value `4`,
so `OPT_LP ≤ 4`, and the LP attains its value at an optimal solution of objective value at most
`4`.
-/

namespace Cslib.Algorithms.Lean.Approximation.SubtourEliminationLP

open MetaMathlibExt.Complexity.NPComplete.Tsp (TspInstance TourLength)

/-- Four cities on a unit square, with no bound. -/
private abbrev square : TspInstance :=
  (4, [[0, 1, 2, 1], [1, 0, 1, 2], [2, 1, 0, 1], [1, 2, 1, 0]], 0)

example : weight square 0 2 = 2 := rfl

-- An entry outside the list is read as `0`.
example : weight ((3, [[0, 5]], 0) : TspInstance) 2 1 = 0 := rfl

-- The cost of an edge is read in the row of its smaller endpoint, whichever way it is written.
example : edgeCost ((2, [[0, 1], [5, 0]], 0) : TspInstance) ⟨s(1, 0), by decide⟩ = 1 := rfl

private theorem square_isMetric : IsMetric square := ⟨by decide, by decide⟩

-- An asymmetric matrix is not metric.
example : ¬IsMetric ((2, [[0, 1], [5, 0]], 0) : TspInstance) := fun h =>
  absurd (h.symm 0 1) (by decide)

-- Costs `1`, `1` and `3` on a triangle break the triangle inequality.
example : ¬IsMetric ((3, [[0, 1, 3], [1, 0, 1], [3, 1, 0]], 0) : TspInstance) := fun h =>
  absurd (h.triangle 0 1 2 (by decide) (by decide) (by decide)) (by decide)

-- `cycleIndicator 1` is the indicator vector of the Hamiltonian cycle `0, 1, 2, 3, 0`.
example : cycleIndicator (1 : Equiv.Perm (Fin 4)) ⟨s(0, 1), by decide⟩ = 1 := by
  simp only [cycleIndicator]
  rw [ite_eq_left (by decide)]

example : cycleIndicator (1 : Equiv.Perm (Fin 4)) ⟨s(0, 2), by decide⟩ = 0 := by
  simp only [cycleIndicator]
  rw [ite_eq_right (by decide)]

-- The cycle crosses `{0}` twice and `{0, 2}` four times.
example : cutValue (cycleIndicator (1 : Equiv.Perm (Fin 4))) {0} = 2 := by
  have h : (Finset.univ \ {0} : Finset (Fin 4)) = {1, 2, 3} := by decide
  simp only [cutValue, MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity, h,
    Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [cycleIndicator]
  rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  norm_num

example : cutValue (cycleIndicator (1 : Equiv.Perm (Fin 4))) {0, 2} = 4 := by
  have h : (Finset.univ \ {0, 2} : Finset (Fin 4)) = {1, 3} := by decide
  simp only [cutValue, MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity, h]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp only [cycleIndicator]
  rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide),
    dite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_left (by decide)]
  norm_num

/-- Weight `2` on the edges `01` and `23`, and `0` elsewhere. -/
private noncomputable def twoEdges (e : Edge 4) : ℝ :=
  if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 2 else 0

-- `twoEdges` meets every degree constraint but is not feasible: the cut of `{0, 1}` is empty.
example : cutValue twoEdges {0} = 2 := by
  have h : (Finset.univ \ {0} : Finset (Fin 4)) = {1, 2, 3} := by decide
  simp only [cutValue, MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity, h,
    Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [twoEdges]
  rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  norm_num

private theorem cutValue_twoEdges_pair : cutValue twoEdges {0, 1} = 0 := by
  have h : (Finset.univ \ {0, 1} : Finset (Fin 4)) = {2, 3} := by decide
  simp only [cutValue, MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity, h]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp only [twoEdges]
  rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide),
    dite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide)]
  norm_num

example : ¬IsFeasible twoEdges := by
  intro h
  have hcut := h.cut {0, 1} (by decide) (by decide)
  rw [cutValue_twoEdges_pair] at hcut
  norm_num at hcut

-- Every cut value of `twoEdges` is a sum of nonnegative weights, so `{0, 1}` is a global minimum
-- cut, and the separation result finds the violated cut constraint there.
example : ¬IsFeasible twoEdges := by
  have hmin : IsMinOn (cutValue twoEdges) {T | T.Nonempty ∧ T ≠ Finset.univ} {0, 1} := by
    refine isMinOn_iff.2 fun T _ => ?_
    rw [cutValue_twoEdges_pair, cutValue_eq_sum]
    refine Finset.sum_nonneg fun e _ => ?_
    unfold twoEdges
    split_ifs <;> norm_num
  rw [isFeasible_iff_of_isMinOn (by decide) (by decide) hmin, cutValue_twoEdges_pair]
  norm_num

-- Without the cut constraint of `{0, 1}`, the edge `01` may carry more than `1`.
example : 1 < twoEdges ⟨s(0, 1), by decide⟩ := by
  norm_num [twoEdges]

/-! ### The results on the square -/

example : IsFeasible (cycleIndicator (1 : Equiv.Perm (Fin 4))) :=
  isFeasible_cycleIndicator (by decide) 1

private theorem objective_square_cycle : objective square (cycleIndicator 1) = 4 := by
  rw [objective_cycleIndicator square square_isMetric.symm (by decide) 1]
  have h : TourLength square.2.1 (List.ofFn fun j => ((1 : Equiv.Perm (Fin 4)) j : ℕ)) = 4 := by
    decide
  rw [h]
  norm_num

example : lpValue square ≤ 4 := by
  have h : minTourLength square ≤ 4 := by
    refine ciInf_le_of_le (OrderBot.bddBelow _) 1 ?_
    decide
  exact (lpValue_le_minTourLength square square_isMetric.symm (by decide)).trans
    (by exact_mod_cast h)

example : IsLeast (objective square '' {x | IsFeasible x}) (lpValue square) :=
  isLeast_lpValue square (by decide)

-- An optimal solution of the square's LP attains `OPT_LP` and costs at most the tour
-- `0, 1, 2, 3, 0`.
example : ∃ x, IsOptimal square x ∧ objective square x = lpValue square ∧
    objective square x ≤ 4 := by
  obtain ⟨x, hx⟩ := exists_isOptimal square (by decide)
  refine ⟨x, hx, hx.objective_eq_lpValue, ?_⟩
  rw [← objective_square_cycle]
  exact isMinOn_iff.1 hx.2 _ (isFeasible_cycleIndicator (by decide) 1)

end Cslib.Algorithms.Lean.Approximation.SubtourEliminationLP
