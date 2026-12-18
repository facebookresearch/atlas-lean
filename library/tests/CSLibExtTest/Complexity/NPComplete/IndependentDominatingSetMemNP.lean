/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetMemNP
import CSLibExt.Computability.Complexity.Preimage

/-!
# INDEPENDENT DOMINATING SET NP membership tests

The tests decide an edge with two isolated vertices for two bounds: the isolated vertices belong to
every dominating set, so the least independent dominating set has three vertices, and the bound `3`
is accepted while the bound `2` is rejected. They then extract the verifier that NP membership
provides, and check the consumer shapes of the membership theorem.
-/

namespace CSLibExtTest.Complexity.NPComplete.IndependentDominatingSetMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

-- The edge `0 - 1` with the isolated vertices `2` and `3`, and the bound `3`: `{0, 2, 3}` is an
-- independent dominating set.
private abbrev loose : IndependentDominatingSetInstance := (4, [(0, 1)], 3)

private theorem loose_accepted : independentDominatingSetDec (bitEncode loose) = true := by
  simp only [independentDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {0, 2, 3}, by decide, fun v => ?_,
    fun u hu v hv huv => ?_⟩
  · fin_cases v <;> simp [loose, Graph, Cslib.Complexity.Karp.edgeGraph]
  · fin_cases u <;> fin_cases v <;> simp_all [loose, Graph, Cslib.Complexity.Karp.edgeGraph]

-- The same graph with the bound `2`: a dominating set contains the isolated vertices `2` and `3`
-- and one of `0` and `1`.
private abbrev tight : IndependentDominatingSetInstance := (4, [(0, 1)], 2)

private theorem tight_rejected : independentDominatingSetDec (bitEncode tight) = false := by
  simp only [independentDominatingSetDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, hdom, -⟩
  have h₂ : (2 : Fin 4) ∈ S := by
    rcases hdom 2 with h | ⟨u, -, hu⟩
    · exact h
    · fin_cases u <;> simp [tight, Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  have h₃ : (3 : Fin 4) ∈ S := by
    rcases hdom 3 with h | ⟨u, -, hu⟩
    · exact h
    · fin_cases u <;> simp [tight, Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  have h₀₁ : ∃ a : Fin 4, a.val < 2 ∧ a ∈ S := by
    rcases hdom 0 with h | ⟨u, hu, hadj⟩
    · exact ⟨0, by decide, h⟩
    · refine ⟨u, ?_, hu⟩
      fin_cases u <;> simp_all [tight, Graph, Cslib.Complexity.Karp.edgeGraph]
  obtain ⟨a, ha, haS⟩ := h₀₁
  have hsub : ({a, 2, 3} : Finset (Fin 4)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact haS
    · exact h₂
    · exact h₃
  have hcard : ({a, 2, 3} : Finset (Fin 4)).card = 3 := by
    fin_cases a <;> simp at ha ⊢
  have := Finset.card_le_card hsub
  simp only [tight] at hS
  omega

-- The verifier that NP membership provides accepts some short certificate for the bound `3` and
-- rejects every short certificate for the bound `2`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode loose).length ∧
      R (bitEncode loose, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode tight).length →
      R (bitEncode tight, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := independentDominatingSet_mem_NP
  refine ⟨p, R, hR, (h _).mp loose_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode tight, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [tight_rejected] at ha
    contradiction

-- The membership in the class of `MetaMathlibExt.ComplexityTheory`.
example : independentDominatingSetDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  independentDominatingSet_mem_NP

-- A problem with a polynomial-time many-one reduction to INDEPENDENT DOMINATING SET belongs to NP.
example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hr : Cslib.Complexity.PolyManyOneRed L independentDominatingSetDec) :
    L ∈ Cslib.Complexity.NP :=
  MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed independentDominatingSet_mem_NP hr

end CSLibExtTest.Complexity.NPComplete.IndependentDominatingSetMemNP
