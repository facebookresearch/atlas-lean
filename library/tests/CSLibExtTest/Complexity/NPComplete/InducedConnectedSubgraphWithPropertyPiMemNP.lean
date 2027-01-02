/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPiMemNP

/-!
# Certificates for induced connected subgraphs with a property

Even with arbitrarily many isolated vertices in the binary input, one vertex suffices for a
bound of one. The same verifier must reject malformed lists with both orientations of an edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPiMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
open MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi

private def isolated (n : ℕ) : InducedSubgraphWithPropertyPiInstance := (n + 1, [], 1)
private def repeated : InducedSubgraphWithPropertyPiInstance := (2, [(0, 1), (1, 0)], 1)

example (Φ : GraphProperty) (hHer : IsHereditary Φ) (hNontriv : IsConnectedNontrivial Φ)
    (hPoly : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
      (∀ n, ∃ w, w.length ≤ p.eval (bitEncode (isolated n)).length ∧
        V (bitEncode (isolated n), w) = true) ∧
      (∀ w, w.length ≤ p.eval (bitEncode repeated).length → V (bitEncode repeated, w) = false) := by
  obtain ⟨p, V, hV, hv⟩ := inducedConnectedSubgraphWithPropertyPi_mem_NP Φ hHer hNontriv hPoly
  refine ⟨p, V, hV, fun n => (hv _).mp ?_, fun w hw => ?_⟩
  · obtain ⟨m, hm, G, -, hG⟩ := hNontriv.1 1
    let f : Fin 1 ↪ Fin m := ⟨fun _ => ⟨0, hm⟩, Function.injective_of_subsingleton _⟩
    let g : Fin 1 ↪ Fin (n + 1) := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
    simp only [inducedConnectedSubgraphWithPropertyPiDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by simp [isolated, WellFormed, SimpleEdgeList], 1, le_rfl, g, ?_, ?_⟩
    · exact ⟨fun i j => by rw [Subsingleton.elim i j]⟩
    · have he : (Graph (isolated n)).comap g = G.comap f := by
        ext i j
        rw [Subsingleton.elim i j]
        simp
      exact (congrArg (Φ 1) he).mpr (hHer G f hG)
  · apply Bool.eq_false_iff.mpr
    intro h
    have ha := (hv _).mpr ⟨w, hw, h⟩
    simp [inducedConnectedSubgraphWithPropertyPiDec, WellFormed, repeated, SimpleEdgeList] at ha

end CSLibExtTest.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPiMemNP
