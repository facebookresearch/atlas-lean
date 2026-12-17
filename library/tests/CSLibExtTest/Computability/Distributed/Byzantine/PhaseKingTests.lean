/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.Byzantine.PhaseKing
public import CSLibExtTest.Computability.Distributed.Byzantine.AgreementTests
public meta import CSLibExt.Computability.Distributed.Byzantine.PhaseKing
public meta import CSLibExtTest.Computability.Distributed.Byzantine.AgreementTests

/-!
# Tests of phase king and the Turpin–Coan extension
-/

namespace Cslib.Distributed.Byzantine.AgreementBound.Tests

open AgreementProtocol

-- Distinct kings can be scheduled throughout the claimed range.
example {G : Type*} [Fintype G] {t : ℕ} (h : 4 * t < Fintype.card G) :
    Nonempty (Fin (t + 1) ↪ G) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  omega

-- At fault budget zero one exchange and a king's broadcast suffice. With no strict
-- majority, the king's own preference is its proposal, even for three distinct inputs.
#guard
  let q := phaseKing (V := ℕ) 0 (Fin.castLEEmb (by decide : 1 ≤ 3))
  [0, 1, 2].map (q.decision Fin.val ∅ (fun _ _ _ => 42) 2) = [0, 0, 0]

-- With six processes and one fault the strict threshold is four. In phase two
-- process 1 is king; its majority, not its previous preference, goes on the wire.
#guard
  let q := phaseKing (V := ℕ) 1 (Fin.castLEEmb (by decide : 2 ≤ 6))
  let s := q.recv 2 1 (5, 5, 0) fun j => if j.val < 4 then 8 else 5
  s = (5, 8, 4) ∧ q.send 3 1 s 2 = 8 ∧ q.send 3 2 s 1 = 5

#guard
  let q := phaseKing (V := ℕ) 1 (Fin.castLEEmb (by decide : 2 ≤ 6))
  let fromKing := fun j : Fin 6 => if j = 1 then 7 else 3
  (q.recv 3 2 (5, 8, 4) fromKing).1 = 7 ∧ (q.recv 3 2 (5, 8, 5) fromKing).1 = 8

-- The faulty first king splits the correct processes 3:1. The second king sees
-- only three copies of 7, while process 2 sees four; both routes give 7.
#guard
  let q := phaseKing (V := ℕ) 1 (Fin.castLEEmb (by decide : 2 ≤ 5))
  let adv := fun r (_ i : Fin 5) =>
    if r = 1 then (if i = 4 then 9 else 7) else (if i = 2 then 7 else 9)
  let trace := q.messageTrace Fin.val {0} adv 4
  let has := fun (r : Fin 4) (j i : Fin 5) (v : ℕ) => Decidable.decide (((r, j, i), v) ∈ trace)
  [1, 2, 3, 4].map (q.decision Fin.val {0} adv 4) == [7, 7, 7, 7] &&
    trace.card == 100 && has 1 0 4 9 && has 1 0 2 7 && has 2 4 1 9 && has 3 1 2 7 && has 3 1 4 7

-- At threshold 3/2 one dissent is insufficient but two suffice.
#guard perplexed 1 8 (fun j : Fin 4 => if j.val < 1 then 9 else 8) = false
#guard perplexed 1 8 (fun j : Fin 4 => if j.val < 2 then 9 else 8) = true

-- Exactly n - 2t reports set the alert bit. The two content senders supply the candidate.
#guard
  let q := (follow0 3).turpinCoan 1 (fun _ => (42 : ℕ))
  let s := q.recv 0 3 (q.init 3 9) fun j => .inl (if j.val < 2 then 8 else 9)
  q.send 1 3 s 0 = .inr (.inl true) ∧
    q.recv 1 3 s (fun j => .inr (.inl (Decidable.decide (2 ≤ j.val)))) = (8, .inr true)

-- Run the one-round binary protocol after the two prefix rounds. A single
-- perplexed process recovers 8; three distinct inputs trigger the common fallback.
#guard
  let q := (follow0 2).turpinCoan 0 (fun _ => (42 : ℕ))
  let run := fun x => [0, 1, 2].map (q.decision x ∅ (fun _ _ _ => .inl 0) 3)
  run (fun j => if j = 2 then 9 else 8) = [8, 8, 8] ∧ run Fin.val = [42, 42, 42]

end Cslib.Distributed.Byzantine.AgreementBound.Tests
