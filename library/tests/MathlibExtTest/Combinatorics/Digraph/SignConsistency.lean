/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Digraph.SignConsistency
import Mathlib.Tactic

namespace MetaMathlibExt.SignConsistencyTest

open LabeledDigraph

/-- A triangle `0 → 1 → 2 → 0` whose last edge is negative. -/
def negTriangle : LabeledDigraph (Fin 3) (Fin 3) ℤˣ where
  src := ![0, 1, 2]
  tgt := ![1, 2, 0]
  label := ![1, 1, -1]

/-- The consistent edges of the labeling `(1, 1, 1)` of the negative triangle are the edges `0`
and `1`. -/
example : negTriangle.consistentEdges (fun _ => 1) = {0, 1} := by decide

/-- The optimum of the sign consistency problem for the negative triangle is `2`. -/
example : negTriangle.maxConsistentEdges = 2 := by decide

/-- The degree of monotonicity of the negative triangle is `2 / 3`. -/
example : negTriangle.degreeOfMonotonicity = some (2 / 3) := by
  rw [degreeOfMonotonicity_eq_some, show negTriangle.maxConsistentEdges = 2 by decide]
  norm_num

/-- The negative triangle, traversed along its edges, is a closed directed chain of parity `-1`. -/
example : ∃ c : negTriangle.Chain 0 0, c.IsDirected ∧ c.parity = -1 :=
  ⟨.forward 0 rfl (.forward 1 rfl (.forward 2 rfl (.nil 0))), trivial, by decide⟩

/-- The negative triangle is not balanced. -/
example : ¬ negTriangle.IsBalanced := fun h =>
  absurd (h 0 (.forward 0 rfl (.forward 1 rfl (.forward 2 rfl (.nil 0))))) (by decide)

/-- A triangle with two negative edges `0 → 1`, `1 → 2` and a positive edge `0 → 2`. -/
def balancedTriangle : LabeledDigraph (Fin 3) (Fin 3) ℤˣ where
  src := ![0, 1, 0]
  tgt := ![1, 2, 2]
  label := ![-1, -1, 1]

/-- The labeling `(1, -1, 1)` makes every edge of the balanced triangle consistent. -/
example : balancedTriangle.IsSignConsistent :=
  ⟨![1, -1, 1], by decide⟩

/-- The balanced triangle is balanced. -/
example : balancedTriangle.IsBalanced :=
  isBalanced_iff_isSignConsistent.2 ⟨![1, -1, 1], by decide⟩

/-- The degree of monotonicity of the balanced triangle is `1`. -/
example : balancedTriangle.degreeOfMonotonicity = some 1 :=
  degreeOfMonotonicity_eq_one_iff.2 (isBalanced_iff_isSignConsistent.2 ⟨![1, -1, 1], by decide⟩)

/-- Two opposite edges `0 → 1` and `1 → 0` of different signs. -/
def oppositePair : LabeledDigraph (Fin 2) (Fin 2) ℤˣ where
  src := ![0, 1]
  tgt := ![1, 0]
  label := ![1, -1]

/-- The pair of opposite edges is not balanced. -/
example : ¬ oppositePair.IsBalanced := fun h =>
  absurd (h 0 (.forward 0 rfl (.forward 1 rfl (.nil 0)))) (by decide)

/-- The optimum of the sign consistency problem for the opposite pair is `1`. -/
example : oppositePair.maxConsistentEdges = 1 := by decide

/-- The degree of monotonicity of the opposite pair is `1 / 2`. -/
example : oppositePair.degreeOfMonotonicity = some (1 / 2) := by
  rw [degreeOfMonotonicity_eq_some, show oppositePair.maxConsistentEdges = 1 by decide]
  norm_num

/-- A single negative loop. -/
def negativeLoop : LabeledDigraph (Fin 1) (Fin 1) ℤˣ where
  src := ![0]
  tgt := ![0]
  label := ![-1]

/-- The degree of monotonicity of a single negative loop is `0`: the positivity of the degree
of monotonicity needs its hypothesis that no edge is a loop. -/
example : negativeLoop.degreeOfMonotonicity = some 0 := by
  rw [degreeOfMonotonicity_eq_some, show negativeLoop.maxConsistentEdges = 0 by decide]
  norm_num

/-- A signed digraph on two vertices with no edge. -/
def noEdges : LabeledDigraph (Fin 2) Empty ℤˣ where
  src := Empty.elim
  tgt := Empty.elim
  label := Empty.elim

/-- The degree of monotonicity of `noEdges` is undefined. -/
example : noEdges.degreeOfMonotonicity = none :=
  degreeOfMonotonicity_eq_none_iff.2 inferInstance

/-- `noEdges` is balanced. -/
example : noEdges.IsBalanced :=
  isBalanced_iff_isSignConsistent.2 ⟨fun _ => 1, fun e => e.elim⟩

/-- The degree of monotonicity of the negative triangle, which has no loop, is positive and at
most `1`. -/
example : ∀ q, negTriangle.degreeOfMonotonicity = some q → 0 < q ∧ q ≤ 1 := fun _ hq =>
  ⟨degreeOfMonotonicity_pos (by decide) hq, degreeOfMonotonicity_le_one hq⟩

/-- In the balanced triangle, the direct edge `0 → 2` and the chain `0 → 1 → 2` have the same
parity. -/
example : (Chain.forward (G := balancedTriangle) 2 rfl (.nil 2)).parity =
    (Chain.forward (G := balancedTriangle) 0 rfl (.forward 1 rfl (.nil 2))).parity :=
  IsBalanced.parity_eq (isBalanced_iff_isSignConsistent.2 ⟨![1, -1, 1], by decide⟩) _ _

/-- The balanced triangle has no closed directed chain of parity `-1` at the vertex `0`. -/
example : ¬ ∃ c : balancedTriangle.Chain 0 0, c.IsDirected ∧ c.parity = -1 :=
  IsBalanced.not_exists_isDirected_parity_eq_neg_one
    (isBalanced_iff_isSignConsistent.2 ⟨![1, -1, 1], by decide⟩) 0

/-- Some signed digraph on four vertices is not balanced. -/
example : ∃ G : LabeledDigraph (Fin 4) (Fin 4) ℤˣ, ¬ G.IsBalanced :=
  let ⟨G, _, _, _, h⟩ := noIncoherentFeedForward_noNegativeLoop_not_isBalanced
  ⟨G, h⟩

end MetaMathlibExt.SignConsistencyTest
