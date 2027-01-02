/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.NLSubsetP
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Tests for NL contained in P

A zero-work-tape machine reads the first input bit. The containment gives a
polynomial-time decider for its language and for its complement.
-/

public section

namespace CSLibExtTest.Complexity.KeyTheorems.NLSubsetP

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.NLSubsetP

open Turing

private def emitBit (b : Option Bool) : Action 0 Bool Unit :=
  ⟨0, Fin.elim0, some (b.getD false), none⟩

private def readFirst : MultiTapeNTM 0 Bool Unit :=
  ⟨(), fun _ b _ a => a = emitBit b⟩

private theorem init_read (x : List Bool) : (readFirst.initCfg x).inputSymbol = x.head? := by
  cases x with
  | nil => exact inputSymbol_eq_none_of_boundary (Or.inr rfl)
  | cons b x => exact inputSymbolInner 0 rfl (by simp)

private theorem readFirst_endpoint (x : List Bool) (r : readFirst.RunPath x)
    (h : r.head = readFirst.initCfg x) :
    r.last = readFirst.initCfg x ∨ r.last = (emitBit x.head?).apply (readFirst.initCfg x) := by
  induction r using RelSeries.inductionOn' with
  | singleton c => exact Or.inl h
  | snoc r c hstep ih =>
    rw [RelSeries.head_snoc] at h
    rw [RelSeries.last_snoc]
    change readFirst.Step r.last c at hstep
    rcases ih h with he | he
    · rw [he] at hstep
      exact Or.inr (by simpa [MultiTapeNTM.Step, readFirst, Cfg.init, ← init_read x] using hstep)
    · rw [he] at hstep
      exact Or.inr ((MultiTapeNTM.step_of_halt rfl).mp hstep)

private theorem firstBit_mem_NL : (fun x : List Bool => x.headD false) ∈ NL := by
  refine ⟨0, 0, 0, 0, Unit, inferInstance, readFirst, ?_, ?_⟩
  · intro x p
    simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]
  · intro x
    have hs : readFirst.Step (readFirst.initCfg x)
        ((emitBit x.head?).apply (readFirst.initCfg x)) :=
      ⟨emitBit x.head?, by rw [init_read]; rfl, rfl⟩
    change x.headD false = true ↔ _
    constructor
    · intro hx
      let p : readFirst.ComputationPath x :=
        ⟨(RelSeries.singleton _ (readFirst.initCfg x)).snoc _ hs, by simp⟩
      refine ⟨p, ?_, ?_⟩
      · change ((emitBit x.head?).apply (readFirst.initCfg x)).Halted
        rfl
      · change ((emitBit x.head?).apply (readFirst.initCfg x)).output = [true]
        simpa [Action.apply, emitBit] using hx
    · rintro ⟨p, _, ho⟩
      rcases readFirst_endpoint x p.toRunPath p.head_eq with he | he <;> rw [he] at ho
      · cases ho
      · simpa [Action.apply, emitBit] using ho

example : (fun x : List Bool => x.headD false) ∈ P :=
  nl_subset_p firstBit_mem_NL

example : (fun x : List Bool => x.headD false)ᶜ ∈ P :=
  compl_mem_P (nl_subset_p firstBit_mem_NL)

end CSLibExtTest.Complexity.KeyTheorems.NLSubsetP
