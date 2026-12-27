/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeFiveColorabilityP6FreeMemNP
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free

open BitstringEncoding ComplexityTheory
open GraphColoring (GraphColoringInstance Graph)

private abbrev triangle (k : ℕ) : GraphColoringInstance := (3, [(0, 1), (0, 2), (1, 2)], k)

private abbrev path : GraphColoringInstance := (6, [(1, 0), (1, 2), (3, 2), (3, 4), (5, 4)], 5)

private abbrev clique : GraphColoringInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 5)

private theorem triangle_accepted : fiveColorabilityP6FreeDec (bitEncode (triangle 5)) = true := by
  have hw : WellFormed (triangle 5) := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, rfl, ?_⟩
    rintro ⟨f⟩
    have h := Fintype.card_le_of_injective f f.injective
    simp at h
  have hf : GraphColoring.GraphColoringFeasible (triangle 5) :=
    (Graph (triangle 5)).colorable_of_fintype.mono (by simp)
  simp [fiveColorabilityP6FreeDec, hw, hf]

private theorem path_rejected : fiveColorabilityP6FreeDec (bitEncode path) = false := by
  have hg : Graph path = SimpleGraph.pathGraph 6 := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hw : ¬ WellFormed path := fun h => h.2.2 (by rw [hg])
  simp [fiveColorabilityP6FreeDec, hw]

private theorem clique_rejected : fiveColorabilityP6FreeDec (bitEncode clique) = false := by
  have hg : Graph clique = ⊤ := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hf : ¬ GraphColoring.GraphColoringFeasible clique := by
    unfold GraphColoring.GraphColoringFeasible
    rw [hg]
    rintro ⟨c⟩
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by decide)
    exact c.valid ((SimpleGraph.top_adj a b).2 hab) he
  simp [fiveColorabilityP6FreeDec, hf]

/-- One polynomially bounded verifier certifies the triangle and rejects the forbidden path,
the oversized clique, the wrong color bound, a self-loop, and an undecodable input. -/
example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool), IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (triangle 5)).length ∧
      R (bitEncode (triangle 5), w)) ∧
    ∀ x ∈ [bitEncode path, bitEncode clique, bitEncode (triangle 3),
      bitEncode ((2, [(0, 0)], 5) : GraphColoringInstance), [true]],
      ¬ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) := by
  obtain ⟨p, R, hR, h⟩ := fiveColorabilityP6Free_mem_NP
  refine ⟨p, R, hR, (h _).mp triangle_accepted, ?_⟩
  intro x hx hcert
  have hyes : fiveColorabilityP6FreeDec x = true := (h x).mpr hcert
  have hbound : ¬ WellFormed (triangle 3) := fun hw => absurd hw.2.1 (by decide)
  have hloop : ¬ WellFormed (2, [(0, 0)], 5) := fun hw =>
    absurd hw.1 (by unfold GraphColoring.WellFormed; decide)
  have hdecode : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · simp [path_rejected] at hyes
  · simp [clique_rejected] at hyes
  · simp [fiveColorabilityP6FreeDec, hbound] at hyes
  · simp [fiveColorabilityP6FreeDec, hloop] at hyes
  · simp [fiveColorabilityP6FreeDec, hdecode] at hyes

end MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free
