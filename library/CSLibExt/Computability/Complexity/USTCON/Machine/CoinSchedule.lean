/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Walk
import Mathlib.Tactic

/-! # Counting physical and consumed coins

A register guess consumes coins only while its head scans bit cells. The physical machine
gets a fresh coin at *every* transition. For a fixed horizon, prove that either convention
gives the same count for every event of the final configuration. No fixed spacing of guess
steps is assumed.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open Finset _root_.Turing Cslib.Complexity.Classes Cslib.Complexity.FOTC.Internal

/-- **Run with one coin per step.** Apply the selected successor at each of the $t$ steps,
using the successive bits of the word, beginning in $c$. -/
def physical {S : Type*} (next : S → Bool → S) (c : S) : (t : ℕ) → (Fin t → Bool) → S
  | 0, _ => c
  | t + 1, r => physical next (next c (r 0)) t (fun j => r j.succ)

/-- **Run consuming coins on demand.** When the current step reads a coin, consume the first
remaining bit; otherwise take the deterministic transition and leave that bit available for
the next step. In the latter case the last available bit cannot be needed before the horizon. -/
def onDemand {S : Type*} (read : S → Bool) (next : S → Bool → S) (c : S) :
    (t : ℕ) → (Fin t → Bool) → S
  | 0, _ => c
  | t + 1, r => if read c then onDemand read next (next c (r 0)) t (fun j => r j.succ)
    else onDemand read next (next c false) t (fun j => r j.castSucc)

private theorem splitFirst {n : ℕ} (f : (Fin (n + 1) → Bool) → ℕ) :
    ∑ r, f r = ∑ b : Bool, ∑ r : Fin n → Bool, f (Fin.cons b r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem splitLast {n : ℕ} (f : (Fin (n + 1) → Bool) → ℕ) :
    ∑ r, f r = ∑ b : Bool, ∑ r : Fin n → Bool, f (Fin.snoc r b) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem sum_demand {S : Type*} (read : S → Bool) (next : S → Bool → S)
    (idle : ∀ c, read c = false → ∀ b, next c b = next c false) (f : S → ℕ) (c : S) (t : ℕ) :
    ∑ r, f (physical next c t r) = ∑ r, f (onDemand read next c t r) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases h : read c with
    | true =>
      rw [splitFirst, splitFirst (fun r => f (onDemand read next c (t + 1) r))]
      simp only [physical, onDemand, h, ite_true, Fin.cons_zero, Fin.cons_succ, ih]
    | false =>
      rw [splitFirst, splitLast (fun r => f (onDemand read next c (t + 1) r))]
      simp only [physical, onDemand, h, Bool.false_eq_true, ite_false, Fin.cons_zero,
        Fin.cons_succ, Fin.snoc_castSucc, idle c h, ih]

private theorem physical_from {R : ℕ} {Q : Type} (q : Q)
    (δ : Bool → Q → Option Bool → (Fin R → Option Bool) → Action R Bool Q)
    (x : List Bool) (r : ℕ → Bool) (a t : ℕ) :
    physical (fun (c : Cfg R Bool Q x) b => Cslib.Turing.MultiTapeTM.stepWith (δ b) c)
      (coinRun q δ x r a) t (fun j => r (a + j)) = coinRun q δ x r (a + t) := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [physical]
    simpa [coinRun, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (a + 1)

/-- **Register coin-read predicate.** A fresh logical coin is consumed precisely during a
register-guess scan while the register head stands on a nonblank cell. -/
def readsCoin {R : ℕ} {L : Type} {x : List Bool} (c : Cfg R Bool (CompState R L) x) : Bool :=
  match c.state with
  | some (.guessRun i _) => (c.workTapeSymbols i).isSome
  | _ => false

private theorem idle_step {x : List Bool} (c : Cfg 48 Bool WalkState x)
    (h : readsCoin c = false) (b : Bool) :
    Cslib.Turing.MultiTapeTM.stepWith (walkTable b) c =
      Cslib.Turing.MultiTapeTM.stepWith (walkTable false) c := by
  cases hs : c.state with
  | none => simp [Cslib.Turing.MultiTapeTM.stepWith, hs]
  | some q =>
    rw [Cslib.Turing.MultiTapeTM.stepWith, Cslib.Turing.MultiTapeTM.stepWith, hs]
    cases q <;> try rfl
    case guessRun i next =>
      have hw : (c.workTapeSymbols i).isSome = false := by simpa only [readsCoin, hs] using h
      simp [walkTable, table, rawTable, hw]

/-- **On-demand walk-table run.** Run the same finite table for $T$ transitions, using the
next unread bit only when a guess bit is actually written. -/
def logicalRun (x : List Bool) (T : ℕ) (r : Fin T → Bool) : Cfg 48 Bool WalkState x :=
  onDemand readsCoin (fun c b => Cslib.Turing.MultiTapeTM.stepWith (walkTable b) c)
    (.init .initScan x) T r

/-- **Counting coin schedules of the walk table.** For every horizon and every property of
the final configuration, giving the machine a coin at every transition counts exactly as many
satisfying strings as giving it coins only at register-guess bit writes. This includes runs
that halt early and runs that have not halted by the horizon. -/
theorem logicalRun_count (x : List Bool) (T : ℕ) (p : Cfg 48 Bool WalkState x → Prop) :
    Set.ncard {r : Fin T → Bool | p (coinRun .initScan walkTable x
      (fun i => if h : i < T then r ⟨i, h⟩ else false) T)} =
      Set.ncard {r | p (logicalRun x T r)} := by
  classical
  let next (c : Cfg 48 Bool WalkState x) (b : Bool) := Cslib.Turing.MultiTapeTM.stepWith
    (walkTable b) c
  have eqn (r : Fin T → Bool) : physical next (.init .initScan x) T r =
      coinRun .initScan walkTable x (fun i => if h : i < T then r ⟨i, h⟩ else false) T := by
    simpa [next, coinRun] using physical_from .initScan walkTable x
      (fun i => if h : i < T then r ⟨i, h⟩ else false) 0 T
  have card (A : (Fin T → Bool) → Prop) : Set.ncard {r | A r} =
      ∑ r, if A r then 1 else 0 := by
    have h : {r | A r} = ↑(univ.filter A) := by ext; simp
    rw [h, Set.ncard_coe_finset, Finset.card_filter]
  rw [card, card]
  simp_rw [← eqn]
  exact sum_demand readsCoin next idle_step (fun c => if p c then 1 else 0) _ T

end Cslib.Complexity.USTCON.Machine
