/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DefectiveSuperconcentratorDefs

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator

open DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DefectiveSuperconcentratorInstance) :
    defectiveSuperconcentratorDec (bitEncode i) = true ↔
      WellFormed i ∧ DefectiveSuperconcentratorFeasible i := by
  simp [defectiveSuperconcentratorDec, bitDecode_bitEncode]

/-- Input `0`, output `1`, and the arcs `A` on two vertices. -/
private abbrev wire (A : List (ℕ × ℕ)) : DefectiveSuperconcentratorInstance := (2, A, [0], [1])

/-- A digraph whose arcs are listed in increasing vertex order has no cycle. -/
private theorem acyclic_of_lt (A : List (ℕ × ℕ)) (h : ∀ e ∈ A, e.1 < e.2) (v : ℕ) :
    ¬ Relation.TransGen (fun u w => (u, w) ∈ A) v v := by
  have hlt : ∀ {u w}, Relation.TransGen (fun u w => (u, w) ∈ A) u w → u < w := by
    intro u w h'
    induction h' with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun h' => lt_irrefl v (hlt h')

/-- Both wires are well formed: at most the arc `0 → 1`. -/
private theorem wire_wellFormed (A : List (ℕ × ℕ)) (hA : A = [] ∨ A = [(0, 1)]) :
    WellFormed (wire A) := by
  rcases hA with rfl | rfl <;>
  · exact ⟨by decide, acyclic_of_lt _ (by decide), by decide, by decide, by decide, by decide,
      List.disjoint_left.mpr (by simp), rfl⟩

/-- Without an arc the input cannot reach the output, so the digraph is defective. -/
private theorem empty_feasible : DefectiveSuperconcentratorFeasible (wire []) := by
  intro h
  obtain ⟨P, hP, -⟩ := h {0} {1} (by simp) (by simp) rfl
  obtain ⟨s, hs, t, ht, hh, hl, -, hc⟩ := hP ⟨0, by simp⟩
  simp only [Finset.mem_singleton] at hs ht
  subst hs ht
  rcases hp : P ⟨0, by simp⟩ with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [hp] at hh
  · simp [hp] at hh hl; omega
  · rw [hp] at hc
    simp at hc

/-- The arc `0 → 1` links every set of inputs to every equal-size set of outputs. -/
private theorem arc_superconcentrator : IsSuperconcentrator (wire [(0, 1)]) := by
  intro S T hS hT hcard
  rcases Finset.subset_singleton_iff.mp (by simpa using hS) with rfl | rfl
  · exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  · rcases Finset.subset_singleton_iff.mp (by simpa using hT) with rfl | rfl
    · simp at hcard
    · refine ⟨fun _ => [0, 1],
        fun _ => ⟨0, by simp, 1, by simp, rfl, rfl, by dsimp only; decide, by dsimp only; decide⟩,
        fun j k hjk => absurd (Fin.ext (by have := j.2; have := k.2; simp at *; omega)) hjk⟩

/-- The decision problem accepts the arcless wire. -/
example : defectiveSuperconcentratorDec (bitEncode (wire [])) = true := by
  simp [defectiveSuperconcentratorDec, bitDecode_bitEncode, wire_wellFormed [] (.inl rfl),
    empty_feasible]

/-- It rejects the well-formed wire with the arc, a superconcentrator. -/
example : WellFormed (wire [(0, 1)]) ∧
    defectiveSuperconcentratorDec (bitEncode (wire [(0, 1)])) = false :=
  ⟨wire_wellFormed _ (.inr rfl), by
    simp [defectiveSuperconcentratorDec, bitDecode_bitEncode,
      DefectiveSuperconcentratorFeasible, arc_superconcentrator]⟩

/-- Malformed but feasible: an arc to the missing vertex `5` links nothing, so the input still
cannot reach the output; the decision problem rejects the instance only through `WellFormed`. -/
example : DefectiveSuperconcentratorFeasible (wire [(0, 5)]) ∧
    defectiveSuperconcentratorDec (bitEncode (wire [(0, 5)])) = false := by
  have hw : ¬ WellFormed (wire [(0, 5)]) :=
    fun h => absurd (h.1.2 (0, 5) (by simp)).2.1 (by decide)
  refine ⟨fun h => ?_, by simp [defectiveSuperconcentratorDec, bitDecode_bitEncode, hw]⟩
  obtain ⟨P, hP, -⟩ := h {0} {1} (by simp) (by simp) rfl
  obtain ⟨s, hs, t, ht, hh, hl, -, hc⟩ := hP ⟨0, by simp⟩
  simp only [Finset.mem_singleton] at hs ht
  subst hs ht
  rcases hp : P ⟨0, by simp⟩ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp [hp] at hh
  · simp [hp] at hh hl; omega
  · rw [hp] at hc hl
    simp at hc hl
    omega
  · rw [hp] at hc
    simp at hc
    omega

/-- Malformed: an input that is also an output, or inputs and outputs of different sizes. -/
example : ¬ WellFormed ((1, [], [0], [0]) : DefectiveSuperconcentratorInstance) ∧
    ¬ WellFormed ((3, [], [0, 2], [1]) : DefectiveSuperconcentratorInstance) :=
  ⟨fun h => h.2.2.2.2.2.2.1 (List.mem_singleton_self 0) (List.mem_singleton_self 0),
    fun h => absurd h.2.2.2.2.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : defectiveSuperconcentratorDec [true] = false := by
  have h : bitDecode (α := DefectiveSuperconcentratorInstance) [true] = none := rfl
  simp [defectiveSuperconcentratorDec, h]

end MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator
