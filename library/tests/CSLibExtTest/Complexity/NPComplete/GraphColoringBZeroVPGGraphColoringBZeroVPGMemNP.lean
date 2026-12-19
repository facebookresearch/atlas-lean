/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphColoringBZeroVPGGraphColoringBZeroVPGMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for GRAPH K-COLORABILITY ON B₀-VPG GRAPHS

Acceptance includes well-formedness, the color bounds, a grid representation, and a coloring.
The tests accept a triangle drawn as three overlapping horizontal segments with three colors,
reject it with two colors and malformed or undecodable inputs, and extract the verifier that NP
membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphColoringBZeroVPGMemNP

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.BitstringEncoding

example : GraphColoringBZeroVPG.graphColoringBZeroVPGDec ∈ Cslib.Complexity.NP :=
  GraphColoringBZeroVPG.graphColoringBZeroVPG_mem_NP

example (i : GraphColoring.GraphColoringInstance)
    (h : GraphColoringBZeroVPG.graphColoringBZeroVPGDec (bitEncode i) = true) :
    GraphColoring.WellFormed i ∧ 3 ≤ i.2.2 ∧ i.2.2 ≤ i.1 ∧
      GraphColoringBZeroVPG.IsBZeroVPG (GraphColoring.Graph i) ∧
        GraphColoring.GraphColoringFeasible i := by
  classical
  simpa [GraphColoringBZeroVPG.graphColoringBZeroVPGDec,
    GraphColoringBZeroVPG.WellFormed, and_assoc] using h

example (x : List Bool)
    (h : bitDecode (α := GraphColoring.GraphColoringInstance) x = none) :
    GraphColoringBZeroVPG.graphColoringBZeroVPGDec x = false := by
  simp [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, h]

example (i : GraphColoring.GraphColoringInstance) (h : ¬ GraphColoring.WellFormed i) :
    GraphColoringBZeroVPG.graphColoringBZeroVPGDec (bitEncode i) = false := by
  classical
  simp [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, GraphColoringBZeroVPG.WellFormed, h]

example (i : GraphColoring.GraphColoringInstance) (h : i.2.2 < 3) :
    GraphColoringBZeroVPG.graphColoringBZeroVPGDec (bitEncode i) = false := by
  classical
  have hk : ¬ 3 ≤ i.2.2 := Nat.not_le_of_lt h
  simp [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, GraphColoringBZeroVPG.WellFormed, hk]

example (i : GraphColoring.GraphColoringInstance) (h : i.1 < i.2.2) :
    GraphColoringBZeroVPG.graphColoringBZeroVPGDec (bitEncode i) = false := by
  classical
  have hk : ¬ i.2.2 ≤ i.1 := Nat.not_le_of_lt h
  simp [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, GraphColoringBZeroVPG.WellFormed, hk]

example (i : GraphColoring.GraphColoringInstance)
    (h : ¬ GraphColoringBZeroVPG.IsBZeroVPG (GraphColoring.Graph i)) :
    GraphColoringBZeroVPG.graphColoringBZeroVPGDec (bitEncode i) = false := by
  classical
  simp [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, GraphColoringBZeroVPG.WellFormed, h]

example (i : GraphColoring.GraphColoringInstance) (h : ¬ GraphColoring.GraphColoringFeasible i) :
    GraphColoringBZeroVPG.graphColoringBZeroVPGDec (bitEncode i) = false := by
  classical
  simp [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, h]

private abbrev triangle : GraphColoring.GraphColoringInstance :=
  (3, [(0, 1), (0, 2), (1, 2)], 3)

private theorem triangle_adj (u v : Fin 3) (h : u ≠ v) :
    (GraphColoring.Graph triangle).Adj u v := by
  fin_cases u <;> fin_cases v <;>
    simp_all [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, triangle]

private theorem triangle_segments (a b : ℕ × ℕ) (hab : a ≤ b)
    (haxis : a.1 = b.1 ∨ a.2 = b.2) :
    GraphColoringBZeroVPG.IsBZeroVPG (GraphColoring.Graph triangle) := by
  refine ⟨fun _ => a, fun _ => b, fun _ => ⟨hab, haxis⟩, ?_⟩
  intro u v huv
  exact ⟨fun _ => ⟨a, ⟨le_rfl, hab⟩, ⟨le_rfl, hab⟩⟩, fun _ => triangle_adj u v huv⟩

example : GraphColoringBZeroVPG.IsBZeroVPG (GraphColoring.Graph triangle) :=
  triangle_segments (0, 0) (2, 0) (by decide) (Or.inr rfl)

example : GraphColoringBZeroVPG.IsBZeroVPG (GraphColoring.Graph triangle) :=
  triangle_segments (0, 0) (0, 2) (by decide) (Or.inl rfl)

private theorem triangle_accepted :
    GraphColoringBZeroVPG.graphColoringBZeroVPGDec (bitEncode triangle) = true := by
  classical
  have hw : GraphColoring.WellFormed triangle := by
    simp [GraphColoring.WellFormed]
  have hr := triangle_segments (0, 0) (2, 0) (by decide) (Or.inr rfl)
  have hc : GraphColoring.GraphColoringFeasible triangle := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => v) ?_⟩
    intro u v huv
    exact (GraphColoring.Graph triangle).ne_of_adj huv
  simp only [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨⟨hw, by decide, hr⟩, hc⟩

example : GraphColoringBZeroVPG.graphColoringBZeroVPGDec
    (bitEncode ((3, [(0, 1), (0, 1)], 3) : GraphColoring.GraphColoringInstance)) = false := by
  classical
  have hw : ¬ GraphColoring.WellFormed (3, [(0, 1), (0, 1)], 3) := by
    simp [GraphColoring.WellFormed]
  simp [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, GraphColoringBZeroVPG.WellFormed, hw]

private abbrev triangleTwo : GraphColoring.GraphColoringInstance :=
  (3, [(0, 1), (0, 2), (1, 2)], 2)

private theorem triangleTwo_rejected :
    GraphColoringBZeroVPG.graphColoringBZeroVPGDec (bitEncode triangleTwo) = false := by
  classical
  simp [GraphColoringBZeroVPG.graphColoringBZeroVPGDec, GraphColoringBZeroVPG.WellFormed]

example : GraphColoringBZeroVPG.graphColoringBZeroVPGDec [] = false := by
  rfl

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
      R (bitEncode triangle, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangleTwo).length →
      R (bitEncode triangleTwo, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := GraphColoringBZeroVPG.graphColoringBZeroVPG_mem_NP
  refine ⟨p, R, hR, (h _).mp triangle_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode triangleTwo, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [triangleTwo_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.GraphColoringBZeroVPGMemNP
