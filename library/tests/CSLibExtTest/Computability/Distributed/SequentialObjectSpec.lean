/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.SequentialObjectSpec

/-! # Sequential-specification regressions for a FIFO queue -/

namespace Cslib.Distributed.Linearizability.Tests

open SequentialObjectSpec
open ConcurrentHistories (CompletedOp History)

private inductive QueueOp where
  | enqueue
  | dequeue

private def queue : LTS (List ℕ) (QueueOp × ℕ × ℕ) where
  Tr s l t := match l with
    | (.enqueue, a, r) => r = 0 ∧ t = s ++ [a]
    | (.dequeue, _, r) => s = r :: t

private abbrev enq (n : ℕ) : QueueOp × ℕ × ℕ := (.enqueue, n, 0)
private abbrev deq (n : ℕ) : QueueOp × ℕ × ℕ := (.dequeue, 0, n)

-- Enqueuing 4 then 7 leaves [4,7]; the two dequeues must return 4 then 7.
private theorem legal_fifo : (ofMachine queue []).legal [enq 4, enq 7, deq 4, deq 7] := by
  apply (ofMachine_legal_iff_mem_traces ..).2
  refine (LTS.mem_traces_cons_iff ..).2 ⟨[4], ⟨rfl, rfl⟩, ?_⟩
  refine (LTS.mem_traces_cons_iff ..).2 ⟨[4, 7], ⟨rfl, rfl⟩, ?_⟩
  refine (LTS.mem_traces_cons_iff ..).2 ⟨[7], rfl, ?_⟩
  exact (LTS.mem_traces_singleton_iff ..).2 ⟨[], rfl⟩

example (pre : List (QueueOp × ℕ × ℕ)) (h : pre <+: [enq 4, enq 7, deq 4, deq 7]) :
    (ofMachine queue []).legal pre :=
  (ofMachine queue []).prefix_closed h legal_fifo

-- A dequeue cannot be the first completed operation, even if it reports a result of zero.
example : ¬ (ofMachine queue []).legal [deq 0] := by
  intro h
  have ht' := (ofMachine_legal_iff_mem_traces ..).1 h
  obtain ⟨t, ht⟩ := (LTS.mem_traces_singleton_iff ..).1 ht'
  exact nomatch (show ([] : List ℕ) = 0 :: t from ht)

private theorem enqueue_total : IsTotalOperation queue .enqueue := by
  by_contra h
  obtain ⟨s, a, ha⟩ := (not_isTotalOperation_iff ..).1 h
  exact ha 0 (s ++ [a]) ⟨rfl, rfl⟩

example : ¬ IsTotalOperation queue .dequeue := by
  refine (not_isTotalOperation_iff ..).2 ⟨[], 0, ?_⟩
  intro r t h
  exact nomatch (show ([] : List ℕ) = r :: t from h)

example : ∃ r t, queue.MTr [] [(QueueOp.enqueue, 5, r)] t :=
  enqueue_total.extend 5 (.refl : queue.MTr [] [] [])

private abbrev events : History :=
  [⟨0, 7, .invocation 3 [2, 5]⟩, ⟨0, 7, .response 1 [9]⟩,
   ⟨1, 7, .invocation 4 []⟩, ⟨1, 7, .response 0 [6]⟩]

private def resultCode (term : ℕ) (rs : List ℕ) : ℕ := term + rs.sum

private abbrev specs : ℕ → SequentialObjectSpec ℕ ℕ ℕ := fun _ =>
  ⟨fun xs => xs <+: [(3, 7, 10), (4, 0, 6)], fun hp hl => hp.trans hl⟩

-- Matching is by process and object, and the second pair can use a different process.
-- The expected payloads come from the literal events, not from running the exporter.
example : ∃ a b : CompletedOp events,
    let records := [a.toOpRec List.sum resultCode, b.toOpRec List.sum resultCode]
    let spec : SeqSpec := fun o => (specs o).legal
    WellFormed records ∧ RespectsRT records ∧
      spec 7 ((proj records 7).map fun r => (r.op, r.arg, r.ret)) := by
  obtain ⟨a, ha⟩ := exists_completedOp_of_adjacent (H := events) (i := 0) (by decide)
    rfl rfl List.sum resultCode
  obtain ⟨b, hb⟩ := exists_completedOp_of_adjacent (H := events) (i := 2) (by decide)
    rfl rfl List.sum resultCode
  have hcover : ([a.toOpRec List.sum resultCode, b.toOpRec List.sum resultCode].flatMap
      fun r => [r.lo, r.hi]) = List.range events.length := by
    rw [ha, hb]
    decide
  have hobj : ∀ r ∈ [a.toOpRec List.sum resultCode, b.toOpRec List.sum resultCode],
      r.obj = 7 := by
    rw [ha, hb]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> rfl
  obtain ⟨hwf, hrt, hlegal⟩ := completeHistory_legal_iff specs 7 [a, b] List.sum resultCode
    hcover hobj
  refine ⟨a, b, hwf, hrt, hlegal.2 ?_⟩
  simp only [List.map_cons, List.map_nil, ha, hb]
  exact List.prefix_rfl

end Cslib.Distributed.Linearizability.Tests
