/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Language
public import CSLibExt.Complexity.NPComplete.BookThicknessTwoDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularDefs
public import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismDefs
import MathlibExt.GraphTheory.HamiltonianBook.Equivalence
import Mathlib.Data.Finset.Sort

/-!
# Three certificates on one graph

For degree at least four, a positive size threshold and regularity force a
well-formed instance to have at least three vertices. On a Hamiltonian graph
a two-page embedding certifies planarity. An induced copy of the graph on
`K` vertices with no edges certifies the independent set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

/-- For degree at least four, well-formedness and feasibility amount to a positive
threshold and three well-formed, feasible instances on the same edge list. The
third uses the edgeless graph on exactly `K` vertices as its induced pattern. -/
public theorem criteria {k : ℕ} (hk : 4 ≤ k) (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) :
    (WellFormed k (n, E, K) ∧
      TriangleFreeIndependentSet.TriangleFreeIndependentSetFeasible (n, E, K)) ↔
    (BookThicknessTwo.WellFormed (n, E) ∧ BookThicknessTwo.BookThicknessTwoFeasible (n, E)) ∧
    (HamiltonianCircuitRegular.WellFormed k (n, E) ∧
      HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible (n, E)) ∧
    (InducedSubgraphIsomorphism.WellFormed (n, E, K, []) ∧
      InducedSubgraphIsomorphism.InducedSubgraphIsomorphismFeasible (n, E, K, [])) ∧
    0 < K := by
  classical
  have empty (a b : Fin K) :
      ¬(InducedSubgraphIsomorphism.GraphPattern (n, E, K, [])).Adj a b := by
    simp [InducedSubgraphIsomorphism.GraphPattern, Cslib.Complexity.Karp.edgeGraph]
  constructor
  · rintro ⟨⟨hs, hK, hn, hp, hr, hh⟩, s, hsize, hind⟩
    have hpos : 0 < n := hK.trans_le hn
    have hdegree : k < n := by
      have h := (TriangleFreeIndependentSet.Graph (n, E, K)).degree_lt_card_verts ⟨0, hpos⟩
      rw [hr.degree_eq] at h
      simpa using h
    refine ⟨⟨hs, (MathlibExt.GraphTheory.HamiltonianBook.planar_iff_book hh).mp hp⟩,
      ⟨⟨⟨hpos, hs⟩, hr⟩, show 3 ≤ n by omega, hh⟩,
      ⟨⟨hs.1, hs.2, List.nodup_nil, by simp⟩, ?_⟩, hK⟩
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hsize
    let f := t.orderEmbOfFin hcard
    refine ⟨f, f.injective, fun a b => iff_of_false (empty a b) fun he => ?_⟩
    exact hind (hts (t.orderEmbOfFin_mem hcard a)) (hts (t.orderEmbOfFin_mem hcard b)) he.ne he
  · rintro ⟨⟨hs, hb⟩, ⟨⟨_, hr⟩, _, hh⟩, ⟨_, f, hf, he⟩, hK⟩
    have hle : K ≤ n := by simpa using Fintype.card_le_of_injective f hf
    have hp := (MathlibExt.GraphTheory.HamiltonianBook.planar_iff_book hh).mpr hb
    refine ⟨⟨hs, hK, hle, hp, hr, hh⟩, Finset.univ.map ⟨f, hf⟩, by simp, ?_⟩
    intro a ha b hbb _ hadj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hbb
    exact empty u v ((he u v).mpr hadj)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
