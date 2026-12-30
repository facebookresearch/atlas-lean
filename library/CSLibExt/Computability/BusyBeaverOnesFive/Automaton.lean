/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Cycle
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import Mathlib.Tactic

/-!
# Regular sets of configurations closed under predecessors

The part of the tape to the left of the head is read by a deterministic automaton, starting at
the blank end. The part from the head on is read by a nondeterministic automaton that starts in a
state given by the state of the machine and the state of the first automaton. If the accepted
configurations contain every configuration at an undefined instruction and are closed under
predecessors, but the initial configuration is not accepted, then the machine never halts.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- A nondeterministic automaton accepts a word. -/
def Accepts {J : Type} (N : Bool → J → J → Prop) (acc : J → Prop) : List Bool → J → Prop
  | [], j => acc j
  | x :: v, j => ∃ k, N x j k ∧ Accepts N acc v k

/-- The state of the first automaton after reading a side, whose first entry is the cell nearest
to the head. -/
def sideState {S : Type} (δ : S → Bool → S) (s₀ : S) : List Bool → S
  | [] => s₀
  | b :: u => δ (sideState δ s₀ u) b

/-- The accepted configurations are closed under predecessors. -/
structure BackwardClosed {S J : Type} (T : Tab Bool) (δ : S → Bool → S) (s₀ : S)
    (st : S → Fin 5 → J) (N : Bool → J → J → Prop) (acc : J → Prop) (sink : J) :
    Prop where
  blank : δ s₀ false = s₀
  accBlank : ∀ j k, N false j k → acc k → acc j
  accSink : acc sink
  loop : ∀ x, N x sink sink
  undef : ∀ l q x, T.code q x = (false, false, false) → N x (st l q) sink
  right : ∀ l q x q', T.code q x = bitsOf q' → T.d.at q x = true →
    N x (st l q) (st (δ l (T.w.at q x)) q')
  left : ∀ l q x q' b, T.code q x = bitsOf q' → T.d.at q x = false →
    ∀ k j, N b (st l q') k → N (T.w.at q x) k j → N x (st (δ l b) q) j
  start : ¬ acc (st s₀ 0)

theorem BackwardClosed.not_halts {S J : Type} {T : Tab Bool} {M : Machine 5} (hT : TabFits T M)
    {δ : S → Bool → S} {s₀ : S} {st : S → Fin 5 → J} {N : Bool → J → J → Prop}
    {acc : J → Prop} {sink : J} (h : BackwardClosed T δ s₀ st N acc sink) : ¬ Halts M := by
  have hsink : ∀ v, Accepts N acc v sink := by
    intro v
    induction v with
    | nil => exact h.accSink
    | cons x v ih => exact ⟨sink, h.loop x, ih⟩
  have key : ∀ t, ∃ q u v, (run M t).state = some q ∧
      (∀ n : ℕ, (run M t).tape ((run M t).head - 1 - n) = sym (List.getD u n false)) ∧
      (∀ n : ℕ, (run M t).tape ((run M t).head + n) = sym (List.getD v n false)) ∧
      ¬ Accepts N acc v (st (sideState δ s₀ u) q) := by
    intro t
    induction t with
    | zero => exact ⟨0, [], [], rfl, fun _ => rfl, fun _ => rfl, h.start⟩
    | succ t ih =>
      obtain ⟨q, u, v, hq, hu, hv, hacc⟩ := ih
      obtain ⟨x, v', hv', hacc'⟩ : ∃ x v',
          (∀ n, List.getD v n false = List.getD (x :: v') n false) ∧
          ¬ Accepts N acc (x :: v') (st (sideState δ s₀ u) q) := by
        cases v with
        | cons x v' => exact ⟨x, v', fun _ => rfl, hacc⟩
        | nil =>
          refine ⟨false, [], fun n => by cases n <;> rfl, ?_⟩
          rintro ⟨k, hk, hk'⟩
          exact hacc (h.accBlank _ k hk hk')
      have hscan : (run M t).tape (run M t).head = sym x := by
        have := hv 0
        rwa [Nat.cast_zero, add_zero, hv'] at this
      have hv₁ : ∀ n : ℕ, (run M t).tape ((run M t).head + 1 + n) = sym (List.getD v' n false) := by
        intro n
        have := hv (n + 1)
        rw [hv'] at this
        rw [← List.getD_cons_succ (x := x), ← this]
        congr 1
        push_cast
        ring
      rcases hT q x with h0 | ⟨q', hq', hM⟩
      · exact absurd ⟨sink, h.undef _ q x h0, hsink v'⟩ hacc'
      · have hstep := step_of_state_some M hq
        rw [hscan, hM] at hstep
        rw [run_succ, hstep]
        cases hd : T.d.at q x with
        | true =>
          refine ⟨q', T.w.at q x :: u, v', rfl, fun n => ?_, fun n => ?_, fun ha =>
            hacc' ⟨_, h.right _ q x q' hq' hd, ha⟩⟩
          · change Function.update _ _ _ ((run M t).head + 1 - 1 - n) = _
            cases n with
            | zero => simp
            | succ n =>
              rw [Function.update_of_ne (by push_cast; omega), List.getD_cons_succ, ← hu]
              congr 1
              push_cast
              ring
          · change Function.update _ _ _ ((run M t).head + 1 + n) = _
            rw [Function.update_of_ne (by omega), hv₁]
        | false =>
          obtain ⟨b, u', hu', hside⟩ : ∃ b u', (∀ n, List.getD u n false =
              List.getD (b :: u') n false) ∧ sideState δ s₀ u = δ (sideState δ s₀ u') b := by
            cases u with
            | cons b u' => exact ⟨b, u', fun _ => rfl, rfl⟩
            | nil => exact ⟨false, [], fun n => by cases n <;> rfl, h.blank.symm⟩
          refine ⟨q', u', b :: T.w.at q x :: v', rfl, fun n => ?_, fun n => ?_, ?_⟩
          · change Function.update _ _ _ ((run M t).head + -1 - 1 - n) = _
            have := hu (n + 1)
            rw [hu', List.getD_cons_succ] at this
            rw [Function.update_of_ne (by omega), ← this]
            congr 1
            push_cast
            ring
          · change Function.update _ _ _ ((run M t).head + -1 + n) = _
            match n with
            | 0 =>
              have := hu 0
              rw [hu'] at this
              rw [Function.update_of_ne (by simp), List.getD_cons_zero]
              rw [List.getD_cons_zero] at this
              simpa [sub_eq_add_neg] using this
            | 1 => simp
            | n + 2 =>
              rw [Function.update_of_ne (by push_cast; omega), List.getD_cons_succ,
                List.getD_cons_succ, ← hv₁]
              congr 1
              push_cast
              ring
          · rintro ⟨k, hk, j, hj, ha⟩
            rw [hside] at hacc'
            exact hacc' ⟨j, h.left _ q x q' b hq' hd k j hk hj, ha⟩
  rintro ⟨t, ht⟩
  obtain ⟨q, _, _, hq, _⟩ := key t
  rw [HaltsWithin, hq] at ht
  exact Option.some_ne_none _ ht

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
