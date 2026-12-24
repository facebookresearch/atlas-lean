/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentMemNP
import Mathlib.Data.Fin.VecNotation

/-!
# FEASIBLE REGISTER ASSIGNMENT NP membership tests

The tests take two instances with one register. In the first, vertex `0` has the operand `1`: the
order `1, 0` computes `1` into the register and then `0` over it, so it is accepted. In the
second, vertex `0` has the operands `1` and `2`, which must both be held while `0` is computed,
so it is rejected. The verifier that NP membership provides accepts a short certificate for the
first and rejects every short certificate for the second.

The feasibility proof in `accepted` follows the frame of `fork_feasible` in
`CSLibExtTest.Complexity.NPComplete.FeasibleRegisterAssignmentDefs`, and the last example is
adapted from the last example of `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeasibleRegisterAssignmentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency (Graph)
open MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment

-- Vertex `0` with the operand `1`, one register.
private abbrev chain : FeasibleRegisterAssignmentInstance := (2, [(0, 1)], 1, [0, 0])

-- Vertex `0` with the operands `1` and `2`, one register.
private abbrev fork : FeasibleRegisterAssignmentInstance := (3, [(0, 1), (0, 2)], 1, [0, 0, 0])

-- A cycle through `v` would leave `v` along an arc and enter it along one, but the only arc
-- leaves `0` and enters `1`.
private theorem chain_acyclic :
    ∀ v, ¬ Relation.TransGen (Graph (toRegisterSufficiency chain)).Adj v v := by
  intro v hv
  obtain ⟨c, hvc, -⟩ := Relation.TransGen.head'_iff.1 hv
  obtain ⟨d, -, hdv⟩ := Relation.TransGen.tail'_iff.1 hv
  change ((v : ℕ), (c : ℕ)) ∈ [(0, 1)] at hvc
  change ((d : ℕ), (v : ℕ)) ∈ [(0, 1)] at hdv
  simp only [List.mem_singleton, Prod.mk.injEq] at hvc hdv
  omega

private theorem accepted : feasibleRegisterAssignmentDec (bitEncode chain) = true := by
  have hw : WellFormed chain := ⟨⟨by decide, by decide, chain_acyclic, by decide⟩, rfl, by decide⟩
  have hf : FeasibleRegisterAssignmentFeasible chain := by
    refine ⟨Equiv.swap 0 1, (![∅, {1}, {0}] : Fin 3 → Finset (Fin 2)), ?_⟩
    dsimp only [toRegisterSufficiency, Graph]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
  simp [feasibleRegisterAssignmentDec, bitDecode_bitEncode, hw, hf]

-- When `0` is computed, both of its operands are held, but one register holds one vertex.
private theorem rejected : feasibleRegisterAssignmentDec (bitEncode fork) = false := by
  have hf : ¬ FeasibleRegisterAssignmentFeasible fork := by
    rintro ⟨v, S, hcard, -, -, hstep, -⟩
    have hk : v (v.symm 0) = 0 := v.apply_symm_apply 0
    have hop : ∀ u : Fin 3, ((0 : ℕ), (u : ℕ)) ∈ [(0, 1), (0, 2)] →
        u ∈ S (v.symm 0).castSucc := fun u hu =>
      (hstep (v.symm 0)).2.2 u (by
        change (((v (v.symm 0) : Fin 3) : ℕ), (u : ℕ)) ∈ _
        rw [hk]
        exact hu)
    have h₂ : 1 < (S (v.symm 0).castSucc).card :=
      Finset.one_lt_card.2 ⟨1, hop 1 (by decide), 2, hop 2 (by decide), by decide⟩
    have h₁ : (S (v.symm 0).castSucc).card ≤ 1 := hcard _
    omega
  simp [feasibleRegisterAssignmentDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode chain).length ∧
      R (bitEncode chain, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode fork).length →
      R (bitEncode fork, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := feasibleRegisterAssignment_mem_NP
  refine ⟨p, R, hR, (h _).mp accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode fork, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.FeasibleRegisterAssignmentMemNP
