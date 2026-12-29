/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.HMLTraceEquivalence

/-! # Trace agreement, branching observations, and empty traces -/

namespace Cslib.Logic.Modal.HML

private inductive Label where
  | a | b | c

private inductive State where
  | joined | split | both | left | right | dead

private def step : State → Label → State → Prop
  | .joined, .a, t => t = .both
  | .split, .a, t => t = .left ∨ t = .right
  | .both, .b, t | .both, .c, t | .left, .b, t | .right, .c, t => t = .dead
  | _, _, _ => False

private def fork : LTS State Label := ⟨step⟩

private theorem tr_iff (s : State) (label : Label) (t : State) :
    fork.Tr s label t ↔ step s label t := Iff.rfl

private theorem both_mem_traces (w : List Label) :
    w ∈ fork.traces .both ↔ w ∈ fork.traces .left ∨ w ∈ fork.traces .right := by
  cases w with
  | nil => simp [LTS.mem_traces_iff]
  | cons label w => cases label <;> simp [LTS.mem_traces_cons_iff, tr_iff, step]

private theorem same_traces : fork.HomTraceEq .joined .split := by
  apply Set.ext
  intro w
  cases w with
  | nil => simp [LTS.mem_traces_iff]
  | cons label w =>
    cases label <;> simp [LTS.mem_traces_cons_iff, tr_iff, step, or_and_right, exists_or,
      both_mem_traces]

-- Both roots offer precisely [], [a], [a,b], and [a,c], although only one
-- has a single a-successor offering both subsequent choices.
example : AgreeOn fork (traceFragment Label) .joined .split :=
  (homTraceEq_iff_agreeOn_traceFragment fork _ _).1 same_traces

example : (traceFormula [.a, .b]).Holds fork .joined ∧
    ¬(traceFormula [.b, .a]).Holds fork .joined := by
  simp [traceFormula, diamondWord, tr_iff, step]

example : (traceFormula ([] : List Label)).Holds fork .dead := by
  rw [holds_traceFormula]
  exact LTS.traces_in .refl

example : (traceFormula [.a]).Holds fork .joined ∧
    ¬([Label.a] ∈ fork.completeTraces .joined) := by
  constructor
  · simp [traceFormula, diamondWord, tr_iff, step]
  · rintro ⟨t, ht, h⟩
    have h' : t = .both := (tr_iff ..).1 ((LTS.MTr.singleton_iff ..).1 h)
    subst t
    exact ht .b .dead ((tr_iff ..).2 rfl)

private def jointTest : Formula Label :=
  .diamond .a (.conj (.diamond .b .truth) (.diamond .c .truth))

private def boxedTest : Formula Label := .box .a (.diamond .b .truth)

-- Conjunction inside a diamond tests a single successor, which trace
-- equivalence does not observe. The box tests every successor, not some.
example : jointTest ∈ negationFreeFragment Label ∧ jointTest ∉ traceFragment Label ∧
    jointTest.Holds fork .joined ∧ ¬jointTest.Holds fork .split := by
  simp [jointTest, negationFreeFragment, traceFragment, Formula.NegationFree,
    Formula.ConjunctionFree, tr_iff, step, or_and_right, exists_or]

example : boxedTest.ConjunctionFree ∧ boxedTest ∉ traceFragment Label ∧
    boxedTest.Holds fork .joined ∧ ¬boxedTest.Holds fork .split := by
  simp [boxedTest, traceFragment, negationFreeFragment, Formula.box,
    Formula.NegationFree, Formula.ConjunctionFree, tr_iff, step]

example : (Formula.box Label.a .falsity).Holds fork .dead ∧
    ¬(Formula.diamond Label.a .truth).Holds fork .dead := by
  simp [tr_iff, step]

-- No image-finiteness premise: every state has infinitely many successors,
-- and every finite word is executable from every state.
private def infiniteFork : LTS ℕ Unit := ⟨fun _ _ _ => True⟩

private theorem all_words (w : List Unit) (s : ℕ) : w ∈ infiniteFork.traces s := by
  induction w generalizing s with
  | nil => exact LTS.traces_in .refl
  | cons a w ih => exact (LTS.mem_traces_cons_iff a w).2 ⟨s, trivial, ih s⟩

example : ¬Finite (infiniteFork.image 0 ()) ∧
    AgreeOn infiniteFork (traceFragment Unit) 0 1 := by
  constructor
  · intro h
    let f (n : ℕ) : infiniteFork.image 0 () := ⟨n, trivial⟩
    have hf : Finite ℕ := Finite.of_injective f (fun _ _ he => congrArg Subtype.val he)
    exact not_finite ℕ
  · apply (homTraceEq_iff_agreeOn_traceFragment infiniteFork _ _).1
    apply Set.ext
    intro w
    exact ⟨fun _ => all_words w _, fun _ => all_words w _⟩

end Cslib.Logic.Modal.HML
