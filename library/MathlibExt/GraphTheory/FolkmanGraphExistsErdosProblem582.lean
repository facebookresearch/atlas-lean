/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

import MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924

/-!
# `K₄`-free graphs that arrow the triangle (Erdős Problem 582)

We specialize the restricted Ramsey theorem to two colours and cliques of size three.
Colouring unordered pairs by membership in the red edge set turns the resulting monochromatic
clique into a triangle in the red graph or in its relative complement. This works even for
arbitrary `R`, since only pairs adjacent in `G` are inspected on the clique.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.FolkmanGraphExistsErdosProblem582Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #582, https://www.erdosproblems.com/582 (status PROVED
(LEAN)). UnsolvedMath record UM-30006940 (`EP-582`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The graph is finite (on `Fin n`), which makes the existence claim stronger; a colouring is a red
subgraph `R ≤ G` with blue edges `G \ R`, and a monochromatic triangle is a triangle of `R` or of `G
\ R`. Compared with the formal-conjectures statement `ErdosProblems/582.lean` (equivalent; no code
imported).
-/

/-- Erdős Problem 582 (Erdős and Hajnal): there is a finite `K₄`-free graph `G` such that every
red/blue colouring of its edges (red edges `R ≤ G`, blue edges `G \ R`) has a monochromatic
triangle. -/
def kFourFreeEdgeRamseyForTriangles : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 ∧
    ∀ R ≤ G, ¬ R.CliqueFree 3 ∨ ¬ (G \ R).CliqueFree 3

/--
Resolved true: Folkman proved that such graphs exist; the least number of vertices of one lies
between `21` (Bikov and Nenov) and `786` (Lange, Radziszowski and Xu); erdosproblems.com/582 lists
the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #582,
https://www.erdosproblems.com/582 (status PROVED (LEAN)); resolution: J. Folkman, Graphs with
monochromatic complete subgraphs in every edge coloring, SIAM J. Appl. Math. (1970), 19-24,
erdosproblems.com/582: existence proved by Folkman; the least order N of such a graph satisfies 21 ≤
N ≤ 786 (Bikov and Nenov 2020; Lange, Radziszowski and Xu 2014), https://www.erdosproblems.com/582.
-/
public theorem kFourFreeEdgeRamseyForTriangles_holds : kFourFreeEdgeRamseyForTriangles := by
  classical
  obtain ⟨n, G, hfree, hmono⟩ :=
    CliqueFreeEdgeRamseyErdosProblem924Wanted.cliqueFreeEdgeRamseyGraph_holds 2 3 le_rfl le_rfl
  refine ⟨n, G, hfree, ?_⟩
  suffices ∀ R : SimpleGraph (Fin n), ¬ R.CliqueFree 3 ∨ ¬ (G \ R).CliqueFree 3 from
    fun R _ => this R
  intro R
  let c : Sym2 (Fin n) → Fin 2 := fun e => if e ∈ R.edgeSet then 0 else 1
  obtain ⟨s, hs, i, hi⟩ := hmono c
  have red (x) (hx : x ∈ s) (y) (hy : y ∈ s) (hne : x ≠ y) : R.Adj x y ↔ i = 0 := by
    rw [← hi x hx y hy hne]
    simp [c, SimpleGraph.mem_edgeSet]
  by_cases h : i = 0
  · left
    exact fun hf => hf s ⟨fun x hx y hy hne => (red x hx y hy hne).mpr h, hs.card_eq⟩
  · right
    refine fun hf => hf s ⟨?_, hs.card_eq⟩
    intro x hx y hy hne
    exact ⟨hs.isClique hx hy hne, mt (red x hx y hy hne).mp h⟩

end MathlibExt.GraphTheory.FolkmanGraphExistsErdosProblem582Wanted
