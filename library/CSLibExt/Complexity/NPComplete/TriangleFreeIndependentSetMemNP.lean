/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TriangleFreeIndependentSetIndSetDecPolyManyOneRedTriangleFreeIndependentSet
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Verify
import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# INDEPENDENT SET on triangle-free graphs belongs to NP

This module proves `triangleFreeIndependentSet_mem_NP`: INDEPENDENT SET on triangle-free graphs,
`triangleFreeIndependentSetDec`, belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

-- Every vertex of the triangle has a neighbour, as the induced-subgraph test requires.
private theorem triangle_adj (a : Fin 3) : ∃ b, (SimpleGraph.completeGraph (Fin 3)).Adj a b :=
  ⟨a + 1, by fin_cases a <;> decide⟩

-- A graph has no triangle exactly when the triangle is not an induced subgraph of it.
private theorem cliqueFree_three_iff {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ¬ (SimpleGraph.completeGraph (Fin 3)).IsIndContained G :=
  (SimpleGraph.not_cliqueFree_iff_top_isContained 3).not_right.trans
    (not_congr SimpleGraph.top_isIndContained_iff_top_isContained).symm

-- An instance is well formed and feasible exactly when the INDUCED SUBGRAPH ISOMORPHISM instance
-- with the same host and the graph on `K` vertices without edges as pattern is well formed and
-- feasible, `K` is positive and the graph has no triangle.
private theorem wellFormed_and_feasible_iff (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) :
    (WellFormed (n, E, K) ∧ TriangleFreeIndependentSetFeasible (n, E, K)) ↔
      (InducedSubgraphIsomorphism.WellFormed (n, E, K, []) ∧
        InducedSubgraphIsomorphism.InducedSubgraphIsomorphismFeasible (n, E, K, [])) ∧
      0 < K ∧ (Graph (n, E, K)).CliqueFree 3 := by
  have hpat (a b : Fin K) :
      ¬ (InducedSubgraphIsomorphism.GraphPattern (n, E, K, [])).Adj a b := by
    simp [InducedSubgraphIsomorphism.GraphPattern, Cslib.Complexity.Karp.edgeGraph]
  constructor
  · rintro ⟨⟨⟨hnd, he⟩, hc, hK, -⟩, s, hs, hind⟩
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hs
    let e := t.orderIsoOfFin htc
    refine ⟨⟨⟨hnd, he, List.nodup_nil, by simp⟩, fun a => (e a : Fin n),
      Subtype.val_injective.comp e.injective, fun a b => ?_⟩, hK, hc⟩
    refine iff_of_false (hpat a b) fun hab => ?_
    exact hind (hts (e a).2) (hts (e b).2) hab.ne hab
  · rintro ⟨⟨⟨hnd, he, -, -⟩, f, hf, hadj⟩, hK, hc⟩
    refine ⟨⟨⟨hnd, he⟩, hc, hK, by simpa using Fintype.card_le_of_injective f hf⟩,
      Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf]; simp, ?_⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ - hab
    exact hpat a b ((hadj a b).mpr hab)

/-- **INDEPENDENT SET belongs to NP on triangle-free graphs.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem triangleFreeIndependentSet_mem_NP :
    triangleFreeIndependentSetDec ∈ Cslib.Complexity.NP := by
  -- A certificate is one for INDUCED SUBGRAPH ISOMORPHISM with the input graph as host and the
  -- graph on `K` vertices without edges as pattern. That instance is well formed exactly when the
  -- edge list is, and an induced copy of the pattern is a set of `K` vertices no two of which are
  -- adjacent. Two polynomial-time tests on the input complete the check: one rejects failed decodes
  -- and `K = 0`, and the induced-subgraph test `GraphColoring.exists_isPolyTime_isIndContained` for
  -- the triangle rejects graphs that contain a triangle.
  obtain ⟨_, f, t, -, hf, ht, bad, fields⟩ :=
    Cslib.Complexity.PolynomialEncoding.FrameLoop.graph_fields
  obtain ⟨u, hu, htri⟩ :=
    GraphColoring.exists_isPolyTime_isIndContained (SimpleGraph.completeGraph (Fin 3)) triangle_adj
  obtain ⟨p, R, hR, hiff⟩ := ComplexityTheory.comp_mem_NP
    InducedSubgraphIsomorphism.inducedSubgraphIsomorphism_mem_NP hf
  refine ⟨p, fun q => R q && (t q.1 && !u q.1),
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hR
      (Cslib.Complexity.isPolyTime_fst.comp (ComplexityTheory.IsPolyTime.combine Bool.and ht
        (Cslib.Complexity.PolynomialEncoding.FrameLoop.polyNotB hu))), fun x => ?_⟩
  simp only [Bool.and_eq_true, ← and_assoc, exists_and_right, ← hiff x]
  cases hx : BitstringEncoding.bitDecode (α := TriangleFreeIndependentSetInstance) x with
  | none => simp [triangleFreeIndependentSetDec, hx, bad x hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨-, hf', ht'⟩ := fields x n E K hx
    have hu' (hw : InducedSubgraphIsomorphism.WellFormed (n, E, K, [])) :
        u x = true ↔ ¬ (Graph (n, E, K)).CliqueFree 3 := by
      rw [cliqueFree_three_iff, not_not]
      exact htri x (n, E, K) hx ⟨hw.1, hw.2.1⟩
    simp only [triangleFreeIndependentSetDec, Function.comp_apply,
      InducedSubgraphIsomorphism.inducedSubgraphIsomorphismDec, hx, hf', decide_eq_true_eq, ht',
      wellFormed_and_feasible_iff, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨hw, hfe⟩, hK, hc⟩
      exact ⟨⟨⟨hw, hfe⟩, hK⟩, Bool.eq_false_iff.mpr fun h => (hu' hw).mp h hc⟩
    · rintro ⟨⟨⟨hw, hfe⟩, hK⟩, hux⟩
      refine ⟨⟨hw, hfe⟩, hK, ?_⟩
      by_contra hc
      simp [(hu' hw).mpr hc] at hux

end MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
