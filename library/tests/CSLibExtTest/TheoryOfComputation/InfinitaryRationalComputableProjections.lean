/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.InfinitaryRationalComputableProjections

/-! # Computable projections: concrete domains and images -/

namespace Cslib.Automata.BuchiTransducerProjectionsTest

open BuchiTransducer

/-- One possible run reads nothing initially and then one `3` per step, while always writing `7`. -/
private def machine : BuchiTransducer ℕ ℕ :=
  ⟨0, [0], [(0, ([], [7]), 0), (0, ([3], [7]), 0)]⟩

private abbrev labels : ωSequence (List ℕ × List ℕ) :=
  .cons ([], [7]) (.const ([3], [7]))

private theorem singleton_blocks (a n : ℕ) :
    ((ωSequence.const [a]).take n).flatten = (ωSequence.const a).take n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ωSequence.take_succ', ih]

private theorem spells_singletons (a : ℕ) :
    (ωSequence.const [a]).Spells (ωSequence.const a) := by
  constructor
  · intro n
    simp [singleton_blocks]
  · intro k
    exact ⟨k, by simp [singleton_blocks]⟩

private theorem spells_after_silence (a : ℕ) :
    (ωSequence.cons [] (.const [a])).Spells (.const a) := by
  constructor
  · intro n
    cases n with
    | zero => rfl
    | succ n => simp [ωSequence.take_succ_cons, singleton_blocks]
  · intro k
    exact ⟨k + 1, by simp [ωSequence.take_succ_cons, singleton_blocks]⟩

private theorem machine_realizes : machine.Realizes (.const 3) (.const 7) := by
  refine ⟨labels, ?_, ?_, ?_⟩
  · let q : ↥machine.states := ⟨0, by decide⟩
    refine ⟨ωSequence.const q, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      cases i with
      | zero => exact List.Mem.head _
      | succ i => exact List.Mem.tail _ (List.Mem.head _)
    · exact Filter.Eventually.frequently (Filter.Eventually.of_forall (fun _ => List.Mem.head _))
  · have eq : labels.map Prod.fst = ωSequence.cons [] (.const [3]) := by
      ext i
      cases i <;> rfl
    rw [eq]
    exact spells_after_silence 3
  · have eq : labels.map Prod.snd = ωSequence.const [7] := by
      ext i
      cases i <;> rfl
    rw [eq]
    exact spells_singletons 7

/-- Every output word of `machine` is the constant word `7`. -/
private theorem machine_output {x y : ωSequence ℕ} (h : machine.Realizes x y) :
    y = .const 7 := by
  obtain ⟨ls, ⟨ss, run, _⟩, _, hout⟩ := h
  have he : ls.map Prod.snd = ωSequence.const [7] := by
    apply DFunLike.ext
    intro i
    have step := run.trans i
    change (Subtype.val (ss i), ls i, Subtype.val (ss (i + 1))) ∈
      [(0, ([], [7]), 0), (0, ([3], [7]), 0)] at step
    simp only [List.mem_cons, List.not_mem_nil, or_false] at step
    rcases step with step | step
    · exact congrArg (fun e => e.2.1.2) step
    · exact congrArg (fun e => e.2.1.2) step
  exact hout.eq_of_spells (he ▸ spells_singletons 7)

/-- Consumes input and visits its final state forever, but never writes output. -/
private def silentOutput : BuchiTransducer ℕ ℕ := ⟨0, [0], [(0, ([3], []), 0)]⟩

private theorem silentOutput_not_realizes (x y : ωSequence ℕ) : ¬ silentOutput.Realizes x y := by
  rintro ⟨ls, ⟨ss, run, _⟩, _, hout⟩
  have he : ls.map Prod.snd = ωSequence.const ([] : List ℕ) := by
    apply DFunLike.ext
    intro i
    have step := run.trans i
    change (Subtype.val (ss i), ls i, Subtype.val (ss (i + 1))) ∈ [(0, ([3], []), 0)] at step
    exact congrArg (fun e => e.2.1.2) (List.mem_singleton.mp step)
  exact ωSequence.not_spells_empty y (he ▸ hout)

-- The first automaton accepts an input read after a silent input step.
example : ∃ project : BuchiTransducer ℕ ℕ → BuchiTable ℕ × BuchiTable ℕ, Computable project ∧
    ωAcceptor.Accepts (project machine).1.toBuchi (.const 3) := by
  obtain ⟨project, hc, h⟩ := computable_projections
  exact ⟨project, hc, ((h machine).1 _).2 ⟨_, machine_realizes⟩⟩

-- The second automaton accepts the output word and rejects a word that is never written.
example : ∃ project : BuchiTransducer ℕ ℕ → BuchiTable ℕ × BuchiTable ℕ, Computable project ∧
    ωAcceptor.Accepts (project machine).2.toBuchi (.const 7) ∧
      ¬ ωAcceptor.Accepts (project machine).2.toBuchi (.const 3) := by
  obtain ⟨project, hc, h⟩ := computable_projections
  refine ⟨project, hc, ((h machine).2 _).2 ⟨_, machine_realizes⟩, fun hacc => ?_⟩
  obtain ⟨x, hx⟩ := ((h machine).2 _).1 hacc
  have bad : (3 : ℕ) = 7 := congrArg (fun w : ωSequence ℕ => w 0) (machine_output hx)
  omega

-- An input consumed forever is not in the domain without infinite output, so the first
-- automaton for `silentOutput` accepts nothing, and neither does the second.
example : ∃ project : BuchiTransducer ℕ ℕ → BuchiTable ℕ × BuchiTable ℕ, Computable project ∧
    (∀ x, ¬ ωAcceptor.Accepts (project silentOutput).1.toBuchi x) ∧
      ∀ y, ¬ ωAcceptor.Accepts (project silentOutput).2.toBuchi y := by
  obtain ⟨project, hc, h⟩ := computable_projections
  refine ⟨project, hc, fun x hacc => ?_, fun y hacc => ?_⟩
  · obtain ⟨y, hy⟩ := ((h silentOutput).1 x).1 hacc
    exact silentOutput_not_realizes x y hy
  · obtain ⟨x, hx⟩ := ((h silentOutput).2 y).1 hacc
    exact silentOutput_not_realizes x y hx

-- Each projection on its own is a computable map from tables to tables.
example : ∃ domainAut imageAut : BuchiTransducer ℕ ℕ → BuchiTable ℕ,
    Computable domainAut ∧ Computable imageAut ∧
      ∀ t x y, (ωAcceptor.Accepts (domainAut t).toBuchi x ↔ x ∈ t.domain) ∧
        (ωAcceptor.Accepts (imageAut t).toBuchi y ↔ y ∈ t.image) := by
  obtain ⟨project, hc, h⟩ := computable_projections
  exact ⟨fun t => (project t).1, fun t => (project t).2, Computable.fst.comp hc,
    Computable.snd.comp hc, fun t x y => ⟨(h t).1 x, (h t).2 y⟩⟩

end Cslib.Automata.BuchiTransducerProjectionsTest
