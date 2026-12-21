/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.LocalIndependenceErdosProblem804LocalIndependenceCubeLogRefuted
import Mathlib.Tactic.NormNum

/-!
# Tests for the cubic logarithmic local independence refutation

The refutation yields counterexamples beyond every threshold for every positive constant.
The local condition is also checked on a five-vertex graph with one edge.

Sources:
- T. F. Bloom, Erdős Problems, Problem #804, https://www.erdosproblems.com/804.
- N. Alon and B. Sudakov, On graphs with subgraphs having large independence numbers,
  J. Graph Theory 56 (2007), 149–157,
  https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal4.pdf.
-/

namespace MathlibExtTest.GraphTheory.LocalIndependenceErdosProblem804LocalIndependenceCubeLogRefuted

open MathlibExt.GraphTheory.LocalIndependenceErdosProblem804Wanted

private theorem counterexamples_above (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
      HasLocalIndependence G ⌊Real.log n ^ 3⌋₊ ⌈Real.log n⌉₊ ∧
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
        (I.card : ℝ) < c * Real.log n ^ 3 := by
  by_contra! h
  apply localIndependenceCubeLog_refuted
  exact ⟨c, hc, Filter.eventually_atTop.mpr ⟨N, h⟩⟩

example : ∃ n ≥ 100, ∃ G : SimpleGraph (Fin n),
    HasLocalIndependence G ⌊Real.log n ^ 3⌋₊ ⌈Real.log n⌉₊ ∧
    ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
      (I.card : ℝ) < Real.log n ^ 3 := by
  simpa using counterexamples_above 1 (by norm_num) 100

example (c : ℝ) (hc : 0 < c) :
    ∃ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n),
      HasLocalIndependence G ⌊Real.log n ^ 3⌋₊ ⌈Real.log n⌉₊ ∧
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
        (I.card : ℝ) < c * Real.log n ^ 3 := by
  exact Filter.frequently_atTop.mpr (counterexamples_above c hc)

example : HasLocalIndependence (SimpleGraph.edge (0 : Fin 5) 1) 4 3 := by
  intro S hS
  refine ⟨S.erase 0, Finset.erase_subset _ _, ?_, ?_⟩
  · by_cases h0 : 0 ∈ S
    · rw [Finset.card_erase_of_mem h0, hS]
    · norm_num only [Finset.erase_eq_of_notMem h0, hS]
  · intro a ha b hb hab hadj
    have ha0 := (Finset.mem_erase.mp ha).1
    have hb0 := (Finset.mem_erase.mp hb).1
    simp_all [SimpleGraph.edge]

end MathlibExtTest.GraphTheory.LocalIndependenceErdosProblem804LocalIndependenceCubeLogRefuted
