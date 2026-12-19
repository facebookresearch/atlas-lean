/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraphConnectedOuterplanarSubgraphMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for `connectedOuterplanarSubgraph_mem_NP`

The triangle on `0, 1, 2` with `K = 3` is a yes-instance: the whole triangle is connected and has
a one-page book embedding with the spine order `0, 1, 2`. So the NP verifier accepts some short
certificate for its encoding. Asking for `K = 0` edges gives a malformed instance, whose encoding
the verifier rejects with every certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConnectedOuterplanarSubgraphMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph
open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted

/-- The triangle on `0, 1, 2` with `K = 3`. -/
abbrev triangle : ConnectedOuterplanarSubgraphInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The same triangle with the malformed bound `K = 0`. -/
abbrev zeroTriangle : ConnectedOuterplanarSubgraphInstance := (3, [(0, 1), (1, 2), (0, 2)], 0)

/-- The triangle graph. -/
abbrev triGraph : SimpleGraph (Fin 3) := Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]

theorem triangle_wellFormed : WellFormed triangle := by
  unfold WellFormed
  decide

theorem not_zeroTriangle_wellFormed : ¬ WellFormed zeroTriangle := by
  unfold WellFormed
  decide

theorem triGraph_adj (u v : Fin 3) (h : u ≠ v) : triGraph.Adj u v := by
  simp only [triGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨h, ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

theorem mem_triGraph_support (v : Fin 3) : v ∈ triGraph.support := by
  rw [SimpleGraph.mem_support]
  by_cases h : v = 0
  · exact ⟨1, triGraph_adj v 1 (by rw [h]; decide)⟩
  · exact ⟨0, triGraph_adj v 0 h⟩

theorem triangle_connected : (triGraph.induce triGraph.support).Connected := by
  have : Nonempty triGraph.support := ⟨⟨0, mem_triGraph_support 0⟩⟩
  refine ⟨fun a b => ?_⟩
  by_cases h : a = b
  · rw [h]
  · exact SimpleGraph.Adj.reachable (triGraph_adj a.1 b.1 fun e => h (Subtype.ext e))

theorem triangle_book : HasBookEmbedding (triGraph.induce triGraph.support) 1 := by
  refine ⟨fun a => a.1.1, fun a b h => Subtype.ext (Fin.ext h), fun _ => 0, ?_⟩
  rintro _ _ ⟨v, w, x, y, -, -, -, -, -, -, h⟩
  have := y.1.isLt
  have := w.1.isLt
  dsimp only at h
  omega

theorem triangle_feasible : ConnectedOuterplanarSubgraphFeasible triangle :=
  ⟨_, List.Sublist.refl _, le_refl _, triangle_connected, triangle_book⟩

theorem decide_of_true {p : Prop} (inst : Decidable p) (h : p) : @decide p inst = true :=
  decide_eq_true h

theorem decide_of_false {p : Prop} (inst : Decidable p) (h : ¬ p) : @decide p inst = false :=
  decide_eq_false h

theorem triangle_yes : connectedOuterplanarSubgraphDec (bitEncode triangle) = true := by
  simp only [connectedOuterplanarSubgraphDec, bitDecode_bitEncode]
  exact decide_of_true _ ⟨triangle_wellFormed, triangle_feasible⟩

theorem zeroTriangle_no : connectedOuterplanarSubgraphDec (bitEncode zeroTriangle) = false := by
  simp only [connectedOuterplanarSubgraphDec, bitDecode_bitEncode]
  exact decide_of_false _ fun h => not_zeroTriangle_wellFormed h.1

/-- The theorem itself. -/
example : connectedOuterplanarSubgraphDec ∈ Cslib.Complexity.NP :=
  connectedOuterplanarSubgraph_mem_NP

/-- The verifier accepts a polynomially short certificate for the triangle. -/
theorem triangle_certified :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
        ∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
          R (bitEncode triangle, w) = true := by
  obtain ⟨p, R, hR, h⟩ := connectedOuterplanarSubgraph_mem_NP
  exact ⟨p, R, hR, (h _).mp triangle_yes⟩

/-- The same verifier rejects every certificate for the malformed instance. -/
theorem zeroTriangle_rejected :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
        (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
          R (bitEncode triangle, w) = true) ∧
        ∀ w : List Bool, w.length ≤ p.eval (bitEncode zeroTriangle).length →
          R (bitEncode zeroTriangle, w) = false := by
  obtain ⟨p, R, hR, h⟩ := connectedOuterplanarSubgraph_mem_NP
  refine ⟨p, R, hR, (h _).mp triangle_yes, fun w hw => ?_⟩
  cases hr : R (bitEncode zeroTriangle, w) with
  | false => rfl
  | true =>
    have := (h _).mpr ⟨w, hw, hr⟩
    rw [zeroTriangle_no] at this
    exact absurd this Bool.false_ne_true

end CSLibExtTest.Complexity.NPComplete.ConnectedOuterplanarSubgraphMemNP
