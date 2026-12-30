/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Current
import Mathlib.Tactic

/-! # Compositional specifications for comparison branches

An ordering code from a completed span comparison selects the equality branch when it matches
zero and the strict-order branch when it matches one. With those constants initialized, the
choice reflects decoded values and preserves both the parsed layout and the current slot.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal

variable {x : List Bool}

/-- **Normal block contract.** A block returns a frame satisfying the given predicate. -/
def Returns (r : ℕ → Bool) (F : ℕ) (s : Frame 48 x) (code : Block) (P : Frame 48 x → Prop) :=
  ∃ t, code.eval r F s = some (.ok t) ∧ P t

/-- **Branching after a comparison.** Given a block writing the ordering code, dispatch to the
selected continuation. The compared code is tested against the contents of a constant register. -/
theorem compare_dispatch (r : ℕ → Bool) (F : ℕ) (s : Frame 48 x) (cmp yes no : Block)
    (check : Reg) (test : Bool) (out : Frame 48 x → Prop)
    (compared : ∃ t, cmp.eval r F s = some (.ok t) ∧ Preserves s t cmpScratch ∧
      decide (t.reg 35 = t.reg check) = test)
    (cont : ∀ t, Preserves s t cmpScratch → Returns r F t (if test then yes else no) out) :
    Returns r F s (.seq cmp (.branch (eqR 35 check) yes no)) out := by
  obtain ⟨t, e, keep, code⟩ := compared
  obtain ⟨u, eu, hu⟩ := cont t keep
  refine ⟨u, ?_, hu⟩
  have ht : tick r t (eqR 35 check true false) = some (.ok (test, t)) := by
    rw [← code]; simp [eqR, tick]
  rw [Code.eval_seq, e]
  change (Code.branch (eqR 35 check) yes no).eval r F t = some (.ok u)
  rw [Code.eval, ht]; cases test <;> exact eu

/-- **Select by equality of two stored spans.** A comparison followed by a test against
constant zero takes the positive branch exactly when the numerical equality test succeeds. -/
theorem cmp_eq_test (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (f g : Span)
    (a b c d : Reg) (A B : Reg → Block) (cs : Constants s)
    (h : ∃ t, (compareSpans a b c d A B).eval r F s = some (.ok t) ∧ Preserves s t cmpScratch ∧
      t.reg 35 = cmpCode (fieldVal x f) (fieldVal x g)) :
    ∃ t, (compareSpans a b c d A B).eval r F s = some (.ok t) ∧ Preserves s t cmpScratch ∧
      decide (t.reg 35 = t.reg 0) = fieldEq x f g := by
  obtain ⟨t, e, k, o⟩ := h
  refine ⟨t, e, k, Bool.eq_iff_iff.mpr ?_⟩
  rw [decide_eq_true_eq, o, (k.2.2 0 (by decide)).trans cs.2.1, fieldEq_iff]
  by_cases eq : fieldVal x f = fieldVal x g <;> by_cases lt : fieldVal x f < fieldVal x g <;>
    simp [cmpCode, eq, lt]

/-- **Select by strict order of two stored spans.** A comparison followed by a test against
constant one takes the positive branch exactly when the numerical order test succeeds. -/
theorem cmp_lt_test (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (f g : Span)
    (a b c d : Reg) (A B : Reg → Block) (cs : Constants s)
    (h : ∃ t, (compareSpans a b c d A B).eval r F s = some (.ok t) ∧ Preserves s t cmpScratch ∧
      t.reg 35 = cmpCode (fieldVal x f) (fieldVal x g)) :
    ∃ t, (compareSpans a b c d A B).eval r F s = some (.ok t) ∧ Preserves s t cmpScratch ∧
      decide (t.reg 35 = t.reg 1) = fieldLt x f g := by
  obtain ⟨t, e, k, o⟩ := h
  refine ⟨t, e, k, Bool.eq_iff_iff.mpr ?_⟩
  rw [decide_eq_true_eq, o, (k.2.2 1 (by decide)).trans cs.2.2.1, fieldLt_iff]
  by_cases eq : fieldVal x f = fieldVal x g <;> by_cases lt : fieldVal x f < fieldVal x g <;>
    simp [cmpCode, eq, lt]

/-- **Comparison preserves the parsed layout.** -/
theorem stable_cmp {s t : Frame 48 x} (st : Stable s) (k : Preserves s t cmpScratch) : Stable t :=
  st.of_agree k.1 fun i hi =>
    k.2.2 i ((by decide : Disjoint staticRegs cmpScratch).notMem_of_mem_left_finset hi)

/-- **Comparison preserves the selected input slot.** -/
theorem current_cmp {s t : Frame 48 x} {v : Slot} (p : Current s v)
    (k : Preserves s t cmpScratch) :
    Current t v := p.of_agree (k.2.2 _ (by decide)) (k.2.2 _ (by decide)) (k.2.2 _ (by decide))

end Cslib.Complexity.USTCON.Machine.Blocks
