/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.SubtourEliminationLP
public import WantedExt.Complexity.NPComplete.TspWanted
public import MathlibExt.Combinatorics.Matching.GaleShapley
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity

/-! # Minimum perfect matchings cost at most half a tour -/

@[expose] public section

namespace MathlibExt.Combinatorics.Matching.Tour

open Cslib.Algorithms.Lean.Approximation.SubtourEliminationLP (weight)
open MetaMathlibExt.Complexity.NPComplete.Tsp
open MathlibExt.Combinatorics.Matching.GaleShapley (PerfectMatching)

/-- A bijection on a finite vertex set represents an undirected perfect matching when it is
an involution with no fixed points. -/
def IsUndirectedMatching {α : Type*} (O : Finset α)
    (M : PerfectMatching ↥O ↥O) : Prop :=
  Function.Involutive (fun v => M v) ∧ ∀ v, M v ≠ v

/-- The total matching cost, counting each pair once at its smaller vertex index. -/
def matchingCost (i : TspInstance) (O : Finset (Fin i.1))
    (M : PerfectMatching ↥O ↥O) : ℕ :=
  ∑ v : ↥O, if v.1 < (M v).1 then weight i v.1 (M v).1 else 0

/-- **Minimum perfect matchings cost at most half a tour.** For a well-formed symmetric TSP
instance whose costs satisfy the triangle inequality, a closed walk visiting every vertex,
and an even-cardinality vertex set `O`, every minimum-weight undirected perfect matching on
`O` has twice its cost at most the walk's cost.

This is the exact natural-number-cost instance of the metric matching bound, using the
instance model underlying `tspDec`. Costs are nonnegative by their type, and `WellFormed`
supplies a nonempty finite vertex set, symmetry and zero diagonal. The walk may repeat
vertices; `TourLength` includes its return edge. The set `O` may be empty. Minimum weight
is taken over all fixed-point-free involutions on `O`, with each pair counted once.
`Cslib.Algorithms.Lean.MetricTSP.two_nsmul_weight_le_tourCost` proves the bound for a cost
function on any vertex set, where a perfect matching is given by the first entries of its pairs
and a bijection to the second ones.

Sources: N. Christofides, "Worst-Case Analysis of a New Heuristic for the Travelling Salesman
Problem", technical report 388, Graduate School of Industrial Administration,
Carnegie-Mellon University, 1976; D. P. Williamson and D. B. Shmoys, *The Design of
Approximation Algorithms*, Cambridge University Press, 2011. -/
theorem_wanted minimum_perfect_matching_le_half_tour
    (i : TspInstance) (hwell : WellFormed i)
    (htriangle : ∀ a b c : Fin i.1, weight i a c ≤ weight i a b + weight i b c)
    (τ : List (Fin i.1)) (hvisit : ∀ v : Fin i.1, v ∈ τ)
    (O : Finset (Fin i.1)) (heven : Even O.card)
    (M : PerfectMatching ↥O ↥O) (hmatching : IsUndirectedMatching O M)
    (hminimum : ∀ N : PerfectMatching ↥O ↥O, IsUndirectedMatching O N →
      matchingCost i O M ≤ matchingCost i O N) :
    2 * matchingCost i O M ≤ TourLength i.2.1 (τ.map Fin.val)

end MathlibExt.Combinatorics.Matching.Tour
