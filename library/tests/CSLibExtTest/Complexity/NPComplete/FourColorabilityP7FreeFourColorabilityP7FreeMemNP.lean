/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FourColorabilityP7FreeFourColorabilityP7FreeMemNP
import Mathlib.Tactic.FinCases

/-!
# 4-COLORABILITY OF P7-FREE GRAPHS NP membership tests

The tests decide concrete instances: a triangle and a path on six vertices with four colors are
yes-instances; the path `P_7` with four colors is colorable but is rejected because it contains
itself as an induced path; a bound `K ≠ 4`, a loop and an undecodable bit string are rejected.
They then extract the verifier promised by NP membership and check that it accepts a short
certificate of the triangle and no certificate of `P_7`.
-/

namespace CSLibExtTest.Complexity.NPComplete.FourColorabilityP7FreeFourColorabilityP7FreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free

/-- A graph on fewer than seven vertices contains no induced `P_7`. -/
private theorem small_free {n : ℕ} (hn : n < 7) (G : SimpleGraph (Fin n)) :
    ¬ (SimpleGraph.pathGraph 7).IsIndContained G := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at h
  omega

/-- A decision with any instance of a false proposition is `false`. -/
private theorem decide_false_of_not {p : Prop} (inst : Decidable p) (h : ¬ p) :
    @decide p inst = false := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

/-- The triangle with four colors is a yes-instance. -/
private theorem triangle_yes :
    fourColorabilityP7FreeDec
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 4) : GraphColoringInstance)) = true := by
  classical
  simp only [fourColorabilityP7FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, rfl, small_free (by decide) _⟩, ?_⟩
  · simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed]
  · exact SimpleGraph.Colorable.mono (by decide)
      (Nonempty.intro (SimpleGraph.Coloring.mk id fun h => h.ne))

/-- The path on six vertices with four colors is a yes-instance. -/
example :
    fourColorabilityP7FreeDec
      (bitEncode ((6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)], 4) :
        GraphColoringInstance)) = true := by
  classical
  simp only [fourColorabilityP7FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, rfl, small_free (by decide) _⟩, ?_⟩
  · simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed]
  · refine SimpleGraph.Colorable.mono (n := 2) (by decide) (Nonempty.intro
      (SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_))
    intro u v huv
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at huv
    simp only [ne_eq, Fin.mk.injEq]
    omega

/-- The edge list of `P_7` gives `P_7` itself. -/
private theorem p7_contained :
    (SimpleGraph.pathGraph 7).IsIndContained
      (Graph ((7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 4) :
        GraphColoringInstance)) := by
  refine ⟨⟨⟨id, fun _ _ h => h⟩, fun {a b} => ?_⟩⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.pathGraph_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- `P_7` with four colors is colorable but not `P_7`-free, so it is rejected. -/
private theorem p7_no :
    fourColorabilityP7FreeDec
      (bitEncode ((7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 4) :
        GraphColoringInstance)) = false := by
  simp only [fourColorabilityP7FreeDec, bitDecode_bitEncode]
  refine decide_false_of_not _ ?_
  unfold WellFormed
  exact fun h => h.1.2.2 p7_contained

/-- A bound `K ≠ 4` is rejected. -/
example :
    fourColorabilityP7FreeDec
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : GraphColoringInstance)) = false := by
  simp [fourColorabilityP7FreeDec, WellFormed]

/-- A loop is rejected. -/
example :
    fourColorabilityP7FreeDec
      (bitEncode ((3, [(0, 0)], 4) : GraphColoringInstance)) = false := by
  simp [fourColorabilityP7FreeDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed]

/-- The empty bit string does not decode and is rejected. -/
example : fourColorabilityP7FreeDec [] = false := rfl

/-- The verifier of NP membership accepts a short certificate of the triangle and rejects every
certificate of `P_7`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 4) : GraphColoringInstance)).length ∧
      R (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 4) : GraphColoringInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode ((7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 4) :
        GraphColoringInstance)).length →
      R (bitEncode ((7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 4) :
        GraphColoringInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := fourColorabilityP7Free_mem_NP
  refine ⟨p, R, hR, (h _).mp triangle_yes, fun w hw => ?_⟩
  cases hr : R (bitEncode ((7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 4) :
      GraphColoringInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [p7_no] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.FourColorabilityP7FreeFourColorabilityP7FreeMemNP
