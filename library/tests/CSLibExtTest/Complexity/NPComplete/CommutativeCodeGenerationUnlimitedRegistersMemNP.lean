/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersMemNP
import Mathlib.Tactic.FinCases

/-!
# Two roots sharing their left operand

The first operation overwrites the right operand so the second can use the shared leaf.
Giving the first root two left arcs instead must fail even though a guessed relabelling
could repair the labels.
-/

namespace CSLibExtTest.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegisters
  (Registers Graph IsLeaf)

private abbrev mixedOrders (b : Bool) : CommutativeCodeGenerationUnlimitedRegistersInstance :=
  (5, [(3, 0, true), (3, 1, b), (4, 0, true), (4, 2, false)], 2)

private theorem mixedWellFormed : WellFormed (mixedOrders false) := by
  have smaller : ∀ v w : Fin 5, (Graph (mixedOrders false)).Adj v w → w < v := by
    simp only [Graph, mixedOrders]
    decide
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide⟩
  · have path {v w} (h : Relation.TransGen (Graph (mixedOrders false)).Adj v w) : w < v := by
      induction h with
      | single h => exact smaller _ _ h
      | tail _ h ih => exact (smaller _ _ h).trans ih
    exact fun _ h => (lt_irrefl _ (path h))
  · have sub : ∀ v w : Fin 5, (Graph (mixedOrders false)).Adj v w →
        w = 0 ∨ w = (if v = 3 then 1 else 2) := by
      simp only [Graph, mixedOrders]
      decide
    intro v
    let u : Fin 5 := if v = 3 then 1 else 2
    refine (Set.ncard_le_ncard (t := ({0, u} : Set (Fin 5))) (fun w hw => sub v w hw)).trans ?_
    simpa using Set.ncard_insert_le (0 : Fin 5) {u}

private theorem mixedFeasible : CommutativeCodeGenerationUnlimitedRegistersFeasible
    (mixedOrders false) := by
  let s : Registers 5 := fun r => if h : r < 3 then some ⟨r, by omega⟩ else none
  let t := Function.update s 1 (some 3)
  have leaf : ∀ v : Fin 5, IsLeaf (mixedOrders false) v ↔ v.val < 3 := by
    simp only [IsLeaf, Graph, mixedOrders]
    decide
  have slot (r : ℕ) (v : Fin 5) : s r = some v ↔ r = v.val ∧ v.val < 3 := by
    unfold s
    split <;> simp [Fin.ext_iff] <;> omega
  refine ⟨[.opRev 1 0, .base (.op 0 2)], le_rfl,
    fun j => match j.val with | 0 => s | 1 => t | _ => Function.update t 0 (some 4),
    fun r v h => (leaf v).mpr ((slot r v).mp h).2, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨v.val, (slot _ _).mpr ⟨rfl, (leaf v).mp hv⟩, fun r hr => ((slot r v).mp hr).1⟩
  · intro j
    fin_cases j
    · exact ⟨3, 0, 1, rfl, rfl, by decide, by decide, rfl⟩
    · exact ⟨4, 0, 2, rfl, rfl, by decide, by decide, rfl⟩
  · have root : ∀ v : Fin 5, (∀ w, ¬ (Graph (mixedOrders false)).Adj w v) → v = 3 ∨ v = 4 := by
      simp only [Graph, mixedOrders]
      decide
    intro v hv
    rcases root v hv with rfl | rfl
    · exact ⟨1, 1, rfl⟩
    · exact ⟨2, 0, rfl⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧ ∀ b : Bool,
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (mixedOrders b)).length ∧
        V (bitEncode (mixedOrders b), w) = true) ↔ b = false := by
  obtain ⟨p, V, hv, accept⟩ := commutativeCodeGenerationUnlimitedRegisters_mem_NP
  refine ⟨p, V, hv, fun b => (accept _).symm.trans ?_⟩
  simp only [commutativeCodeGenerationUnlimitedRegistersDec, bitDecode_bitEncode, decide_eq_true_eq]
  cases b with
  | false => exact iff_of_true ⟨mixedWellFormed, mixedFeasible⟩ rfl
  | true =>
    have bad : ¬ WellFormed (mixedOrders true) := fun h =>
      h.2.2.2.2.1 (3, 0, true) (by decide) (3, 1, true) (by decide) rfl (by decide) rfl
    simp [bad]

#print axioms commutativeCodeGenerationUnlimitedRegisters_mem_NP

end CSLibExtTest.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersMemNP
