/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MatchingPolytope

/-!
# The degree-1 fractional matching polytope

`fractionalMatchingPolytope G` is the set of vectors in `ℝ^E`, indexed by the edges of a finite
simple graph `G`, that are nonnegative and sum to at most `1` over the edges at each vertex. It
contains the matching polytope of `G` (`matchingPolytope_subset_fractionalMatchingPolytope`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.FractionalMatchingPolytope

open Finset MathlibExt.Combinatorics.MatchingPolytopeWanted

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Degree-1 fractional matching polytope.** For a finite simple graph $G = (V, E)$, the
degree-1 fractional matching polytope $P_{\mathrm{deg}}(G)$ is the set of vectors
$x \in \mathbb{R}^E$, indexed by the edges of $G$, such that $x_e \ge 0$ for every edge $e$ and
$\sum_{e \in \delta(v)} x_e \le 1$ for every vertex $v$, where $\delta(v)$ is the set of edges
incident to $v$. A vertex with no incident edge imposes no condition, as its sum is empty.

Source: [L. Sanità, *The diameter of the fractional matching polytope and its hardness
implications* (arXiv:1806.03397v2, §1, eq. (2), p. 2)][sanita2018diameter]. -/
def fractionalMatchingPolytope : Set (G.edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧
    ∀ v : V, ∑ e ∈ univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V)), x e ≤ 1}

/-- **The matching polytope lies in the degree-1 fractional matching polytope.** For a finite simple
graph $G = (V, E)$, the matching polytope $P_{\mathrm{match}}(G)$, the convex hull in $\mathbb{R}^E$
of the incidence vectors of the matchings of $G$, is contained in the degree-1 fractional matching
polytope $P_{\mathrm{deg}}(G)$, the set of vectors $x \in \mathbb{R}^E$ such that $x_e \ge 0$ for
every edge $e$ and $\sum_{e \in \delta(v)} x_e \le 1$ for every vertex $v$, where $\delta(v)$ is the
set of edges incident to $v$.

Source: derived here, from the library's description of the matching polytope by nonnegativity,
degree and odd-set inequalities, whose nonnegativity and degree conditions are those of
$P_{\mathrm{deg}}(G)$. -/
theorem matchingPolytope_subset_fractionalMatchingPolytope :
    matchingPolytope G ⊆ fractionalMatchingPolytope G := by
  intro x hx
  rw [matchingPolytope_eq] at hx
  exact ⟨hx.1, hx.2.1⟩

end MathlibExt.Combinatorics.FractionalMatchingPolytope
