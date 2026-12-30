/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Networking.SlottedMultiaccess

/-!
# Idealized slotted multiaccess model: tests

* The feedback of slots with `0`, `1` and `3` packets.
* Slotted Aloha with three nodes: an idle slot, a collision between the arrivals of two nodes, a
  collision of an arrival with a retransmission, and a success; the arrival at a backlogged node is
  discarded.
  The run agrees with the closed form of `run_alohaRule`.
* A rule under which every node holding a packet, new or backlogged, sends exactly when its input is
  `1`: a new packet can wait, and a node holding a waiting packet discards a new arrival.
* With infinitely many nodes, the packets counted from `2` to `4` arrive at nodes `2`, `3`, `4`.
* The arrivals of counting processes are the nodes whose count increases.
-/

namespace CSLibExtTest.Algorithms.Networking.SlottedMultiaccess

open Cslib.Algorithms.Networking.SlottedMultiaccess
open scoped NNReal

example : (idealizedSlottedMultiaccessModel Unit Unit).1 0 = .idle ∧
    (idealizedSlottedMultiaccessModel Unit Unit).1 1 = .success ∧
    (idealizedSlottedMultiaccessModel Unit Unit).1 3 = .collision := by
  simp only [idealizedSlottedMultiaccessModel_eq, feedbackOf_eqns, and_self]

/-! ### Slotted Aloha with three nodes -/

-- Nodes `0` and `1` have an arrival during slot `0`, node `2` during slot `1` and node `1` during
-- slot `2`.
private def A : ℕ → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {2}
  | 2 => {1}
  | _ => ∅

-- In slot `2` only node `0`'s coin is `1`, in slot `3` only node `1`'s.
private def c : ℕ → Fin 3 → ℕ
  | 2 => fun i => if i = 0 then 1 else 0
  | 3 => fun i => if i = 1 then 1 else 0
  | _ => fun _ => 0

private theorem run_one : run alohaRule A c 1 = ⟨∅, ∅, [.idle]⟩ := by
  rw [(run_eqns alohaRule A c).2, sent_eq, (run_eqns alohaRule A c).1, senders_eq,
    (fresh_eqns A).1]
  simp [afterSlot_eq, feedbackOf_eqns]

private theorem sent_one : sent alohaRule A c 1 = {0, 1} := by
  rw [sent_eq, run_one, senders_eq, (fresh_eqns A).2]
  simp only [alohaRule_eq]
  decide

private theorem run_two : run alohaRule A c 2 = ⟨{0, 1}, {0, 1}, [.idle, .collision]⟩ := by
  rw [(run_eqns alohaRule A c).2, sent_one, run_one, (fresh_eqns A).2]
  simp only [State.mk.injEq, afterSlot_eq]
  refine ⟨by decide, by decide, ?_⟩
  rw [show ({0, 1} : Finset (Fin 3)).card = 0 + 2 by decide, feedbackOf_eqns.2.2]
  rfl

-- Node `2`'s new packet collides with node `0`'s retransmission.
private theorem sent_two : sent alohaRule A c 2 = {0, 2} := by
  rw [sent_eq, run_two, senders_eq, (fresh_eqns A).2]
  simp only [alohaRule_eq]
  decide

private theorem run_three :
    run alohaRule A c 3 = ⟨{0, 1, 2}, {0, 1, 2}, [.idle, .collision, .collision]⟩ := by
  rw [(run_eqns alohaRule A c).2, sent_two, run_two, (fresh_eqns A).2]
  simp only [State.mk.injEq, afterSlot_eq]
  refine ⟨by decide, by decide, ?_⟩
  rw [show ({0, 2} : Finset (Fin 3)).card = 0 + 2 by decide, feedbackOf_eqns.2.2]
  rfl

-- Node `1`'s arrival during slot `2` is discarded, since node `1` is backlogged; its
-- retransmission is the only packet sent in slot `3`.
private theorem sent_three : sent alohaRule A c 3 = {1} := by
  rw [sent_eq, run_three, senders_eq, (fresh_eqns A).2]
  simp only [alohaRule_eq]
  decide

example : (run alohaRule A c 4).back = {0, 2} ∧
    feedbackOf (sent alohaRule A c 3).card = .success := by
  rw [(run_eqns alohaRule A c).2, sent_three, run_three, (fresh_eqns A).2]
  simp only [afterSlot_eq]
  refine ⟨by decide, ?_⟩
  rw [show ({1} : Finset (Fin 3)).card = 1 by decide, feedbackOf_eqns.2.1]

-- The closed form: the senders of slot `2` are the unbacklogged nodes with an arrival during slot
-- `1` and the backlogged nodes whose coin is `1`.
example : sent alohaRule A c 2 =
    fresh A 2 \ (run alohaRule A c 2).back ∪ (run alohaRule A c 2).back.filter fun i => c 2 i = 1 :=
  (run_alohaRule A c 2).2

/-! ### A rule that lets new packets wait -/

-- Every node holding a packet sends exactly when its input is `1`.
private def coinRule : Rule ℕ := fun _ _ _ e => decide (e = 1)

-- Node `0` has an arrival during slot `0` and again during slot `1`.
private def A' : ℕ → Finset (Fin 2)
  | 0 => {0}
  | 1 => {0}
  | _ => ∅

-- Node `0`'s input is `0` in slot `1` and `1` in slot `2`.
private def c' : ℕ → Fin 2 → ℕ
  | 2 => fun _ => 1
  | _ => fun _ => 0

private theorem run_one' : run coinRule A' c' 1 = ⟨∅, ∅, [.idle]⟩ := by
  rw [(run_eqns coinRule A' c').2, sent_eq, (run_eqns coinRule A' c').1, senders_eq,
    (fresh_eqns A').1]
  simp [afterSlot_eq, feedbackOf_eqns]

-- In slot `1` node `0` holds its new packet but does not send it.
private theorem sent_one' : sent coinRule A' c' 1 = ∅ := by
  rw [sent_eq, run_one', senders_eq, (fresh_eqns A').2]
  decide

private theorem run_two' : run coinRule A' c' 2 = ⟨{0}, ∅, [.idle, .idle]⟩ := by
  rw [(run_eqns coinRule A' c').2, sent_one', run_one', (fresh_eqns A').2]
  simp only [State.mk.injEq, afterSlot_eq]
  refine ⟨by decide, by decide, ?_⟩
  rw [Finset.card_empty, feedbackOf_eqns.1]
  rfl

-- In slot `2` node `0` sends the waiting packet; the packet that arrived during slot `1` was
-- discarded.
private theorem sent_two' : sent coinRule A' c' 2 = {0} := by
  rw [sent_eq, run_two', senders_eq, (fresh_eqns A').2]
  decide

-- After the success node `0` holds no packet.
example : run coinRule A' c' 3 = ⟨∅, ∅, [.idle, .idle, .success]⟩ := by
  rw [(run_eqns coinRule A' c').2, sent_two', run_two', (fresh_eqns A').2]
  simp only [State.mk.injEq, afterSlot_eq]
  refine ⟨by decide, by decide, ?_⟩
  rw [Finset.card_singleton, feedbackOf_eqns.2.1]
  rfl

/-! ### Arrivals -/

-- The count is `2` up to time `3` and `5` from time `4` on.
private noncomputable def count (t : ℝ≥0) (_ : Unit) : ℕ := if t ≤ 3 then 2 else 5

example : arrivalsInf count 3 () = {2, 3, 4} := by
  rw [arrivalsInf_eq]
  norm_num [count]
  decide

-- Two counting processes: node `0` counts one arrival at time `1/2`, node `1` none.
private noncomputable def counts (i : Fin 2) (t : ℝ≥0) (_ : Unit) : ℕ :=
  if i = 0 ∧ 1 / 2 ≤ t then 1 else 0

example : arrivals counts 0 () = {0} := by
  ext i
  rw [mem_arrivals_iff]
  fin_cases i <;> norm_num [counts]

end CSLibExtTest.Algorithms.Networking.SlottedMultiaccess
