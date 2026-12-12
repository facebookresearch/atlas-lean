/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# List colouring planar graphs (Erdős Problem 631)

Erdős Problem 631 (Erdős, Rubin and Taylor): does every planar graph `G` have list chromatic number
`χ_L(G) ≤ 5`? Is this best possible?
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631PlanarListChromaticFiveAttainedHolds

@[expose] public section

namespace MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #631, https://www.erdosproblems.com/631, which the
erdosproblems database lists as proved (`data/problems.yaml` at commit
02368ba0fa7c1e29c219556884c88188788b342f of https://github.com/teorth/erdosproblems). UnsolvedMath
record UM-30006959 (`EP-631`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Graphs are finite. Planarity is MathlibExt's `SimpleGraph.IsPlanar` (a crossing-free straight-line
drawing), equivalent to planarity for finite simple graphs by Fáry's theorem; `χ_L(G) ≤ q` is
MathlibExt's `SimpleGraph.IsListColorable q` (every assignment of lists of at least `q` colours
admits a proper colouring from the lists). 'Best possible' means that some planar graph has `χ_L(G)
= 5` (MathlibExt's `SimpleGraph.IsChoiceNumber 5`). MathlibExt's `planar_five_choosable_of_step`
proves the first part only conditionally on geometric step data.
-/

/-- Erdős Problem 631, first question (Erdős, Rubin and Taylor): every finite planar graph has list
chromatic number at most `5`. Planarity is `SimpleGraph.IsPlanar` (a crossing-free straight-line
drawing, equivalent to planarity for finite graphs by Fáry's theorem). -/
def planarFiveChoosable : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsPlanar → G.IsListColorable 5

/--
Every finite planar graph is `5`-choosable: for every finite type `V`, every simple graph `G` on `V`
that is straight-line planar (`SimpleGraph.IsPlanar`) is `5`-list-colorable
(`SimpleGraph.IsListColorable 5`). Thomassen proved that every planar graph is `5`-choosable; the
erdosproblems database lists the problem as proved (`data/problems.yaml` at commit
02368ba0fa7c1e29c219556884c88188788b342f of https://github.com/teorth/erdosproblems). Source: T. F.
Bloom, Erdős Problems, Problem #631, https://www.erdosproblems.com/631; resolution: C. Thomassen,
Every planar graph is 5-choosable, J. Combin. Theory Ser. B (1994), 180-181; M. Voigt, List
colourings of planar graphs, Discrete Math. 120 (1993), 215-219; Thomassen proved χ_L(G) ≤ 5 for
planar G and Voigt constructed a planar graph with χ_L(G) = 5 (a simpler one by Gutner, 1996).
-/
public theorem_wanted planarFiveChoosable_holds : planarFiveChoosable

end MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631Wanted
