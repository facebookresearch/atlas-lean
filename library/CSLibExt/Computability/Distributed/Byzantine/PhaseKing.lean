/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.Byzantine.Agreement
public import CSLibExt.Computability.Distributed.Byzantine.OralMessages
public import Mathlib.Data.Fintype.Prod

/-!
# Phase kings and multivalued Byzantine agreement

Both constructions use `AgreementProtocol`, including its self-messages and its arbitrary
per-recipient messages from faulty senders. Round numbers start at zero.

## References

* [J. Aspnes, *Byzantine Agreement* (§2.2, attributing the algorithm to Berman, Garay and
  Perry)][aspnesByzantineAgreement].
* [R. Turpin and B. A. Coan, *Extending Binary Byzantine Agreement to Multivalued Byzantine
  Agreement* (Description of the Extension)][turpinCoan1984Extension].
-/

@[expose] public section

namespace Cslib.Distributed.Byzantine.AgreementBound.AgreementProtocol

open Cslib.Distributed.Byzantine.OralMessages (majority)

variable {G V σ M : Type*} [Fintype G] [DecidableEq V]

/-- **Two-round phase king.** The `t + 1` phases have distinct kings, in the order `kings`.
The state stores the current preference, initially the input, and a majority and its count.
In round `2 * k` each process sends its preference and counts the strict majority of the
received values, using its own preference if no strict majority exists. In round `2 * k + 1`
the king sends its majority. Only the king's message is read; the model requires a value in
every other slot, which we pad with the sender's preference. A process adopts its local
majority if its count exceeds half the population plus `t`, and the king's message otherwise.
The decision is the current preference. The schedule repeats if run past the last phase.

Source: [J. Aspnes, *Byzantine Agreement* (§2.2.1)][aspnesByzantineAgreement]. -/
def phaseKing [DecidableEq G] (t : ℕ) (kings : Fin (t + 1) ↪ G) :
    AgreementProtocol G V (V × V × ℕ) V :=
  let king := fun r : ℕ => kings (Fin.ofNat (t + 1) (r / 2))
  { init := fun _ x => (x, x, 0)
    send := fun r j s _ => if r % 2 = 1 ∧ j = king r then s.2.1 else s.1
    recv := fun r _ s msg =>
      if r % 2 = 0 then
        let votes := Finset.univ.val.map msg
        letI : Inhabited V := ⟨s.1⟩
        let m := majority votes
        (s.1, m, votes.count m)
      else
        let v := if Fintype.card G / 2 + t < s.2.2 then s.2.1 else msg (king r)
        (v, v, 0)
    decide := fun _ s => s.1 }

/-- **Messages of a synchronous agreement run.** Each entry pairs a round, sender and
recipient with the message delivered in that slot. The indices distinguish repeated payloads.
Correct senders use their state at the start of the round; faulty senders use `adv`. -/
def messageTrace [DecidableEq G] (Q : AgreementProtocol G V σ M) (x : G → V)
    (faulty : Finset G) (adv : ℕ → G → G → M) (T : ℕ) : Finset ((Fin T × G × G) × M) :=
  let delivered := fun slot : Fin T × G × G =>
    let (r, j, i) := slot
    if j ∈ faulty then adv r j i else Q.send r j (Q.state x faulty adv r j) i
  Finset.univ.map ⟨fun p => (p, delivered p), fun _ _ h => congrArg Prod.fst h⟩

/-- **Cubic communication bound for phase king.** For `n > 4 * t` processes and any schedule
of `t + 1` distinct kings, the first `2 * (t + 1)` rounds carry at most `2 * n ^ 3` values
of `V`, counting self-messages and padding. This bound, derived here, holds for all inputs,
fault sets and adversaries, even with more than `t` faults. -/
theorem card_messageTrace_phaseKing_le [DecidableEq G] {t : ℕ} (hn : 4 * t < Fintype.card G)
    (kings : Fin (t + 1) ↪ G) (x : G → V) (faulty : Finset G) (adv : ℕ → G → G → V) :
    ((phaseKing t kings).messageTrace x faulty adv (2 * (t + 1))).card ≤
      2 * Fintype.card G ^ 3 := by
  rw [messageTrace, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_prod]
  calc
    _ ≤ 2 * Fintype.card G * (Fintype.card G * Fintype.card G) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by simp [pow_succ, Nat.mul_assoc]

/-- **Perplexity in the Turpin–Coan reduction.** With `n` processes and fault budget `t`,
a process is perplexed if at least `(n - t) / 2` senders reported a value different from its
input. The comparison uses twice the count, so a half-integer threshold rounds up.

Source: [R. Turpin and B. A. Coan, *Extending Binary Byzantine Agreement to Multivalued
Byzantine Agreement* (Description of the Extension)][turpinCoan1984Extension]. -/
def perplexed (t : ℕ) (input : V) (values : G → V) : Bool :=
  Decidable.decide (Fintype.card G - t ≤ 2 * (Finset.univ.filter fun j => values j ≠ input).card)

/-- **Turpin–Coan extension of a binary protocol `Q`.** First exchange inputs, then exchange
perplexity bits. The input to `Q` is true if at least `n - 2 * t` of the `n` bits are true.
A true decision of `Q` selects a fixed fallback. Otherwise a content process keeps its input
and a perplexed one takes the majority among values from senders reporting no perplexity
(its own input if there is no strict majority). The fallback takes only a proof that a value
exists, so it is common to all processes without excluding the empty value type.

The state pairs the input with the first inbox, then the candidate with the state of `Q`.
A message of the wrong kind is read as the receiver's input, a false bit, or a message
computed from `Q`'s initial state for false, respectively.

Source: [R. Turpin and B. A. Coan, *Extending Binary Byzantine Agreement to Multivalued
Byzantine Agreement* (Description of the Extension)][turpinCoan1984Extension]. -/
def turpinCoan (Q : AgreementProtocol G Bool σ M) (t : ℕ) (fallback : Nonempty V → V) :
    AgreementProtocol G V (V × ((G → V) ⊕ σ)) (V ⊕ Bool ⊕ M) where
  init _ x := (x, .inl fun _ => x)
  send r j s i := match r, s.2 with
    | 1, .inl values => .inr (.inl (perplexed t s.1 values))
    | r + 2, .inr b => .inr (.inr (Q.send r j b i))
    | _, _ => .inl s.1
  recv r i s msg := match r, s.2 with
    | 0, _ => (s.1, .inl fun j => (msg j).elim id fun _ => s.1)
    | 1, .inl values =>
      let flag : G → Bool := fun j => match msg j with
        | .inr (.inl p) => p
        | _ => false
      let reports := Finset.univ.filter fun j => flag j
      let alert := Decidable.decide (Fintype.card G - 2 * t ≤ reports.card)
      let content := Finset.univ.filter fun j => !flag j
      letI : Inhabited V := ⟨s.1⟩
      let candidate := if perplexed t s.1 values then majority (content.val.map values) else s.1
      (candidate, .inr (Q.init i alert))
    | r + 2, .inr b =>
      (s.1, .inr (Q.recv r i b fun j => match msg j with
        | .inr (.inr m) => m
        | _ => Q.send r j (Q.init j false) i))
    | _, _ => s
  decide i s := match s.2 with
    | .inl _ => s.1
    | .inr b => if Q.decide i b then fallback ⟨s.1⟩ else s.1

end Cslib.Distributed.Byzantine.AgreementBound.AgreementProtocol
