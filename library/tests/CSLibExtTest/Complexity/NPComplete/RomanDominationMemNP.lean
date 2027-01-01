/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RomanDominationMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# ROMAN DOMINATION NP membership tests

The tests decide the path on three vertices with bound `2`, which has a Roman dominating function
of weight `2`, and an edge beside an isolated vertex with bound `2`, which has none. They run the
decoded check on certificates for both instances, and they extract the verifier that NP membership
provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.RomanDominationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RomanDomination

-- The path `0 - 1 - 2` with bound `2`: label `2` on the middle vertex and `0` on both ends.
private abbrev path : RomanDominationInstance := (3, [(0, 1), (1, 2)], 2)

private theorem path_accepted : romanDominationDec (bitEncode path) = true := by
  simp only [romanDominationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun v => if (v : ℕ) = 1 then 2 else 0,
    fun v => by dsimp only; split <;> omega, fun v hv => ⟨1, ?_, by simp⟩,
    by simp [Fin.sum_univ_three]⟩
  dsimp only at hv
  fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

-- The edge `0 - 1` and the isolated vertex `2` with bound `2`: the isolated vertex needs label `1`
-- or more, and the edge weight `2` or more.
private abbrev edgeAndPoint : RomanDominationInstance := (3, [(0, 1)], 2)

private theorem edgeAndPoint_rejected : romanDominationDec (bitEncode edgeAndPoint) = false := by
  simp only [romanDominationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, f, -, h0, hs⟩
  have adj : ∀ u v : Fin 3, (Graph edgeAndPoint).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h0' : ∀ v, f v = 0 → ∃ u, ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧ f u = 2 := by
    intro v hv
    obtain ⟨u, hu, hu2⟩ := h0 v hv
    exact ⟨u, (adj u v).1 hu, hu2⟩
  change ∑ v : Fin 3, f v ≤ 2 at hs
  rw [Fin.sum_univ_three] at hs
  have h2 : f 2 ≠ 0 := fun h => by
    obtain ⟨u, hu, -⟩ := h0' 2 h
    simp at hu
  have h₀ : f 0 = 0 → f 1 = 2 := fun h => by
    obtain ⟨u, hu, hu2⟩ := h0' 0 h
    rcases hu with ⟨-, h'⟩ | ⟨rfl, -⟩
    · simp at h'
    · exact hu2
  have h₁ : f 1 = 0 → f 0 = 2 := fun h => by
    obtain ⟨u, hu, hu2⟩ := h0' 1 h
    rcases hu with ⟨rfl, -⟩ | ⟨-, h'⟩
    · exact hu2
    · simp at h'
  omega

-- The check on certificates for the path: both ends beside the middle vertex pass. The check
-- fails when the bound is `1`, when the list gives a vertex label `0` twice, when it pairs two
-- vertices that no edge joins, and when a vertex of label `0` is also a neighbor of label `2`.
example : check path [(0, 1), (2, 1)] = true := by decide
example : check (3, [(0, 1), (1, 2)], 1) [(0, 1), (2, 1)] = false := by decide
example : check path [(0, 1), (0, 1)] = false := by decide
example : check path [(0, 2), (1, 2)] = false := by decide
example : check path [(0, 1), (1, 2)] = false := by decide

-- One pair saves no weight, so on the edge beside the isolated vertex it fails with bound `2` and
-- passes with bound `3`. A repeated edge makes the instance ill formed.
example : check edgeAndPoint [(0, 1)] = false := by decide
example : check (3, [(0, 1)], 3) [(0, 1)] = true := by decide
example : check (3, [(0, 1), (0, 1)], 3) [(0, 1)] = false := by decide

-- The verifier that NP membership provides accepts some short certificate for the path and
-- rejects every short certificate for the edge beside the isolated vertex. Adapted from the last
-- example of `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode edgeAndPoint).length →
      R (bitEncode edgeAndPoint, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := romanDomination_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode edgeAndPoint, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [edgeAndPoint_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.RomanDominationMemNP
