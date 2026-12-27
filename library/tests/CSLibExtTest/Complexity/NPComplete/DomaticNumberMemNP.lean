/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DomaticNumberMemNP

/-!
# DOMATIC NUMBER NP membership tests

The tests extract the verifier that NP membership provides and check that it accepts a witness
within the polynomial bound for an edge with bound `2` and for three isolated vertices with bound
`1`, and that it accepts no witness within that bound for two isolated vertices with bound `2`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DomaticNumberMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DomaticNumber

-- The edge `{0, 1}` with bound `2`: its endpoints are two dominating blocks.
private abbrev edgeTwo : DomaticNumberInstance := (2, [(0, 1)], 2)

-- Three isolated vertices with bound `1`: all vertices form one dominating block.
private abbrev isolatedOne : DomaticNumberInstance := (3, [], 1)

-- Two isolated vertices with bound `2`: every dominating block contains both vertices.
private abbrev isolatedTwo : DomaticNumberInstance := (2, [], 2)

private theorem edgeTwo_accepted : domaticNumberDec (bitEncode edgeTwo) = true := by
  have hw : WellFormed edgeTwo := by unfold edgeTwo WellFormed; decide
  have hf : DomaticNumberFeasible edgeTwo := by
    refine ⟨2, le_rfl, fun v => v, fun j v => ?_⟩
    simp only [edgeTwo, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at j v ⊢
    revert j v
    decide
  simp [domaticNumberDec, bitDecode_bitEncode, hw, hf]

private theorem isolatedOne_accepted : domaticNumberDec (bitEncode isolatedOne) = true := by
  have hw : WellFormed isolatedOne := by unfold isolatedOne WellFormed; decide
  have hf : DomaticNumberFeasible isolatedOne :=
    ⟨1, le_rfl, fun _ => 0, fun _ _ => Or.inl (Subsingleton.elim _ _)⟩
  simp [domaticNumberDec, bitDecode_bitEncode, hw, hf]

private theorem isolatedTwo_rejected : domaticNumberDec (bitEncode isolatedTwo) = false := by
  have hf : ¬ DomaticNumberFeasible isolatedTwo := by
    rintro ⟨k, hk, c, h⟩
    change 2 ≤ k at hk
    -- The vertex `0` lies in one block only; another block must contain a neighbour of `0`.
    let j : Fin k := if (c 0 : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj : c 0 ≠ j := by
      intro he
      have hv := congrArg Fin.val he
      by_cases h0 : (c 0 : ℕ) = 0 <;> simp [j, h0] at hv
    rcases h j 0 with h₁ | ⟨u, -, hu⟩
    · exact hj h₁
    · simp [isolatedTwo, Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  simp [domaticNumberDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode edgeTwo).length ∧
      R (bitEncode edgeTwo, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode isolatedOne).length ∧
      R (bitEncode isolatedOne, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode isolatedTwo).length →
      R (bitEncode isolatedTwo, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := domaticNumber_mem_NP
  refine ⟨p, R, hR, (h _).mp edgeTwo_accepted, (h _).mp isolatedOne_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode isolatedTwo, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [isolatedTwo_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.DomaticNumberMemNP
