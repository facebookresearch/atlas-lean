/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.CostDigraph
public import Mathlib.Data.EReal.Basic

/-!
# Shortest-path distance with real edge costs

`CostDigraph.shortestPathDistance` distinguishes a missing path from a missing minimum.

## References

* [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
  (§2.9, pp. 49–50; §10.1, pp. 192–193)][mehlhorn2008toolbox].
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

namespace CostDigraph

variable {V : Type*} [Finite V] (G : CostDigraph V)

open scoped Classical in
/-- The distance from `u` to `v` in the finite loopless digraph `G` with real edge costs.
It is `+∞` if there is no directed path, `-∞` if paths exist but none minimizes cost,
and otherwise the cost of a minimizing path. Paths can repeat vertices; the path with no
edges has cost zero.

Source: [K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*
(§2.9, pp. 49–50; §10.1, pp. 192–193, definition of μ)][mehlhorn2008toolbox]. -/
noncomputable def shortestPathDistance (u v : V) : EReal :=
  if @Quiver.Reachable V G.quiver u v then
    if h : ∃ p : G.Path u v, G.IsShortestPath p then (G.pathCost h.choose : EReal) else ⊥
  else ⊤

end CostDigraph

end Cslib.Algorithms.Lean
