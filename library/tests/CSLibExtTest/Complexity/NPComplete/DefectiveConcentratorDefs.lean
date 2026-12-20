/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DefectiveConcentratorDefs

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveConcentrator

open MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator
  (DefectiveSuperconcentratorInstance)
open DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DefectiveSuperconcentratorInstance) :
    defectiveConcentratorDec (bitEncode i) = true ↔
      WellFormed i ∧ DefectiveConcentratorFeasible i := by
  simp [defectiveConcentratorDec, bitDecode_bitEncode]

/-- Inputs `0` and `2`, the one output `1`, and the arcs `A`. -/
private abbrev funnel (A : List (ℕ × ℕ)) : DefectiveSuperconcentratorInstance :=
  (3, A, [0, 2], [1])

/-- Along arcs into vertex `1` only, every path has at most two vertices. -/
private theorem acyclic_into_one (A : List (ℕ × ℕ)) (h : ∀ e ∈ A, e.2 = 1 ∧ e.1 ≠ 1)
    (v : ℕ) :
    ¬ Relation.TransGen (fun u w => (u, w) ∈ A) v v := by
  have h1 : ∀ {u w}, Relation.TransGen (fun u w => (u, w) ∈ A) u w → w = 1 ∧ u ≠ 1 := by
    intro u w h'
    induction h' with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact absurd (h _ hbc).2 (by rw [ih.1]; exact fun h => h rfl)
  exact fun h' => (h1 h').2 (h1 h').1

/-- The funnels are well formed: fewer outputs than inputs is allowed here. -/
private theorem funnel_wellFormed (A : List (ℕ × ℕ))
    (hA : A = [(0, 1)] ∨ A = [(0, 1), (2, 1)]) :
    WellFormed (funnel A) := by
  rcases hA with rfl | rfl <;>
  · exact ⟨by decide, acyclic_into_one _ (by decide), by decide, by decide, by decide, by decide,
      List.disjoint_left.mpr (by simp), by decide⟩

/-- With both arcs into the output, each single input reaches it. -/
private theorem both_concentrator : IsConcentrator (funnel [(0, 1), (2, 1)]) := by
  intro S hS hcard
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  have hx : x = 0 ∨ x = 2 := by simpa using hS (Finset.mem_singleton_self x)
  refine ⟨fun _ => [x, 1], fun _ => ⟨x, by simp, 1, by simp, rfl, rfl, ?_, ?_⟩,
    fun j k hjk => absurd (Fin.ext (by have := j.2; have := k.2; simp at *; omega)) hjk⟩ <;>
    rcases hx with rfl | rfl <;> dsimp only <;> decide

/-- With only the arc from `0`, the input `2` cannot reach the output. -/
private theorem one_feasible : DefectiveConcentratorFeasible (funnel [(0, 1)]) := by
  intro h
  obtain ⟨P, hP, -⟩ := h {2} (by simp) rfl
  obtain ⟨s, hs, t, ht, hh, hl, -, hc⟩ := hP ⟨0, by simp⟩
  simp only [Finset.mem_singleton, List.mem_singleton] at hs ht
  subst hs ht
  rcases hp : P ⟨0, by simp⟩ with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [hp] at hh
  · simp [hp] at hh hl; omega
  · rw [hp] at hc hh
    simp at hc hh
    omega

/-- The decision problem accepts the funnel missing the arc from `2`. -/
example : defectiveConcentratorDec (bitEncode (funnel [(0, 1)])) = true := by
  simp [defectiveConcentratorDec, bitDecode_bitEncode, funnel_wellFormed _ (.inl rfl),
    one_feasible]

/-- It rejects the well-formed funnel with both arcs, a concentrator. -/
example : WellFormed (funnel [(0, 1), (2, 1)]) ∧
    defectiveConcentratorDec (bitEncode (funnel [(0, 1), (2, 1)])) = false :=
  ⟨funnel_wellFormed _ (.inr rfl), by
    simp [defectiveConcentratorDec, bitDecode_bitEncode, DefectiveConcentratorFeasible,
      both_concentrator]⟩

/-- Malformed but feasible: an arc to the missing vertex `5` links nothing, so the input cannot
reach the output; the decision problem rejects the instance only through `WellFormed`. -/
example : DefectiveConcentratorFeasible (2, [(0, 5)], [0], [1]) ∧ defectiveConcentratorDec
    (bitEncode ((2, [(0, 5)], [0], [1]) : DefectiveSuperconcentratorInstance)) = false := by
  have hw : ¬ WellFormed (2, [(0, 5)], [0], [1]) :=
    fun h => absurd (h.1.2 (0, 5) (by simp)).2.1 (by decide)
  refine ⟨fun h => ?_, by simp [defectiveConcentratorDec, bitDecode_bitEncode, hw]⟩
  obtain ⟨P, hP, -⟩ := h {0} (by simp) rfl
  obtain ⟨s, hs, t, ht, hh, hl, -, hc⟩ := hP ⟨0, by simp⟩
  simp only [Finset.mem_singleton, List.mem_singleton] at hs ht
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

/-- Malformed: more outputs than inputs. -/
example : ¬ WellFormed ((3, [], [0], [1, 2]) : DefectiveSuperconcentratorInstance) :=
  fun h => absurd h.2.2.2.2.2.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : defectiveConcentratorDec [true] = false := by
  have h : bitDecode (α := DefectiveSuperconcentratorInstance) [true] = none := rfl
  simp [defectiveConcentratorDec, h]

end MetaMathlibExt.Complexity.NPComplete.DefectiveConcentrator
