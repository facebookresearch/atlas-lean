/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Approximation.TerminalSteinerMST
public import MathlibExt.Geometry.SteinerRatio

/-!
# Euclidean minimum spanning trees

Use the complete graph on the finite set of sites. The weights come from the
Euclidean metric in the ambient dimension. In the plane the resulting lengths
agree with those used for the Steiner ratio.
-/

@[expose] public section

noncomputable section
open Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST
open Cslib.Algorithms.Lean.MinimumSpanningTree
open MathlibExt.Geometry.SteinerRatio
open scoped NNReal
namespace Cslib.Algorithms.Lean.Geometry.EuclideanMST

/-- Euclidean distances as symmetric nonnegative costs on pairs of points,
with zero self-cost. -/
def costs (d : ℕ) : Costs (EuclideanSpace ℝ (Fin d)) where
  weight := nndist
  symmetric := nndist_comm
  weight_self := nndist_self

variable {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}

/-- An unordered pair has cost equal to the norm of the difference of its endpoints,
by `Costs.edgeCost_mk` and `dist_eq_norm`. -/
theorem edgeCost_eq_norm (p q : EuclideanSpace ℝ (Fin d)) :
    ((costs d).edgeCost s(p, q) : ℝ) = ‖p - q‖ := dist_eq_norm p q

/-- Total Euclidean length of a graph on the sites `S`. Its edge finset includes
each unordered pair of adjacent vertices exactly once. -/
def length (T : SimpleGraph S) : ℝ := by
  classical
  exact ∑ e ∈ T.edgeFinset, ((costs d).edgeCost (e.map Subtype.val) : ℝ)

/-- Converting the nonnegative graph cost to a real gives the Euclidean length,
by `NNReal.coe_sum` applied to `Costs.graphCost`. -/
theorem graphCost_eq_length (T : SimpleGraph S) :
    ((costs d).graphCost T : ℝ) = length T := by
  classical
  rw [Costs.graphCost, NNReal.coe_sum, length]

/-- In the plane the Euclidean cost is the edge length used in the Steiner ratio. -/
theorem edgeCost_eq_edgeLength (e : Sym2 Plane) :
    ((costs 2).edgeCost e : ℝ) = edgeLength e := by
  induction e using Sym2.inductionOn with
  | _ x y => rfl

/-- In dimension two the sum of the Euclidean costs is `SteinerRatio.totalLength`. -/
theorem length_eq_totalLength {V : Finset Plane} (T : SimpleGraph V) :
    length T = totalLength T := by
  classical
  simp only [length, totalLength, edgeCost_eq_edgeLength]

/-- A Euclidean minimum spanning tree of a finite nonempty set `S` in positive
dimension is exactly a connected acyclic graph on `S` of least total Euclidean
length among all trees on `S`. This specializes `Costs.isMinimumSpanningTree_iff_graphCost`
to Euclidean distances. Positive dimension and nonemptiness specify the point sets
under consideration. The equivalence also holds in dimension zero and on the empty set.

Source: [P. K. Agarwal, H. Edelsbrunner, O. Schwarzkopf and E. Welzl, *Euclidean Minimum
Spanning Trees and Bichromatic Closest Pairs* (§1, pp. 407–408)][agarwal1991euclidean]
(not read; unverified) -/
theorem isMinimumSpanningTree_iff (_hd : 0 < d) (_hS : S.Nonempty) (T : SimpleGraph S) :
    IsMinimumSpanningTree ((costs d).completeEdgeWeight S) T ↔
      T.IsTree ∧ ∀ U : SimpleGraph S, U.IsTree → length T ≤ length U := by
  rw [Costs.isMinimumSpanningTree_iff_graphCost]
  simp only [← graphCost_eq_length, NNReal.coe_le_coe]

end Cslib.Algorithms.Lean.Geometry.EuclideanMST
