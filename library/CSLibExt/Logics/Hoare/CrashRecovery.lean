/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Hoare.AsyncDisk

/-!
# Crash Hoare logic over the asynchronous disk model

Commands are modeled by their executions over disks: each execution starts from a disk
and either terminates in a final disk or crashes, recording the disk at the crash point
and the post-crash disk. Every crash outcome follows the reused asynchronous disk model.
`Logic` states validity of crash triples `{P} c {Q} {C}` and of recovery specifications,
constructed by `crashHoareLogic`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Hoare.CrashHoareLogicWanted

open Cslib.Hoare.AsyncDisk (Disk model)

/-- How one execution of a command over disks ends: it either terminates in a final disk,
or it crashes, recording both the disk at the crash point and the post-crash disk. -/
inductive Outcome (size : ℕ) (Value : Type*) where
  | terminated (final : Disk size Value)
  | crashed (atCrash postCrash : Disk size Value)

/-- An execution of a command: the disk it starts from and how it ends. -/
structure Execution (size : ℕ) (Value : Type*) where
  /-- **Starting disk of an execution.**
The command starts on this disk before its recorded return or crash.

Source: Chen et al., [§3.2](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=5),
for the execution semantics. -/
  start : Disk size Value
  /-- **Recorded outcome of a disk execution.**
A return records its final disk; a crash records the disk at the crash point and the reboot disk.

Source: Chen et al., [§§3.2–3.4](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=5),
for the execution semantics. -/
  outcome : Outcome size Value

/-- A command over the crash disk model: the set of its executions. Every recorded crash
outcome is a legal crash-model outcome of the disk at the crash point, so crashes follow
the reused asynchronous disk model. -/
structure Command (size : ℕ) (Value : Type*) where
  /-- **Possible executions of a disk command.**
The command is represented by its executions, retaining both disks for each crash.

Source: Chen et al., [§§3.2–3.4](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=5),
for the execution semantics. -/
  executions : Set (Execution size Value)
  crashLaw : ∀ e ∈ executions, ∀ atCrash postCrash : Disk size Value,
    e.outcome = .crashed atCrash postCrash → (model size Value).crash atCrash postCrash

/-- `Restarts r s d'` holds when running the recovery command `r` from disk `s` ends by
terminating in `d'` after crashing and being restarted after reboot any number of times:
either `r` terminates directly, or one of its executions crashes and the restart chain
continues from the post-crash disk. Only `r` runs here; the main command is never rerun. -/
inductive Restarts {size : ℕ} {Value : Type*} (r : Command size Value) :
    Disk size Value → Disk size Value → Prop where
  | done {s d' : Disk size Value} (e : Execution size Value) :
      e ∈ r.executions → e.start = s → e.outcome = .terminated d' → Restarts r s d'
  | crash {s d' : Disk size Value} (e : Execution size Value)
      (atCrash postCrash : Disk size Value) :
      e ∈ r.executions → e.start = s → e.outcome = .crashed atCrash postCrash →
      Restarts r postCrash d' → Restarts r s d'

/-- Crash Hoare logic over the asynchronous disk model: validity of crash triples
`{P} c {Q} {C}` and of recovery specifications, each pinned to its defining clause. -/
structure Logic (size : ℕ) (Value : Type*) where
  /-- **Crash-triple validity.**
A normal return must satisfy the postcondition; on a crash the disk at the crash point must satisfy
the crash condition.

Source: Chen et al., [§3.2, Fig. 3](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=5),
for the execution semantics. -/
  triple : Set (Disk size Value) → Command size Value →
    Set (Disk size Value) → Set (Disk size Value) → Prop
  triple_iff : ∀ (P : Set (Disk size Value)) (c : Command size Value)
    (Q C : Set (Disk size Value)),
    triple P c Q C ↔
      ∀ e ∈ c.executions, e.start ∈ P →
        (∃ d' : Disk size Value, e.outcome = .terminated d' ∧ d' ∈ Q) ∨
          ∃ atCrash postCrash : Disk size Value,
            e.outcome = .crashed atCrash postCrash ∧ atCrash ∈ C
  /-- **Partial validity with recovery.**
The main command runs once. After a crash, the recovery command restarts from the reboot disk;
the postcondition distinguishes normal returns from recovered returns.

Source: Chen et al., [§3.4, Figs. 6–7](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=7),
for the execution semantics. -/
  recovery : Set (Disk size Value) → Command size Value → Command size Value →
    (Bool → Set (Disk size Value)) → Prop
  recovery_iff : ∀ (P : Set (Disk size Value)) (c r : Command size Value)
    (Q : Bool → Set (Disk size Value)),
    recovery P c r Q ↔
      ∀ e ∈ c.executions, e.start ∈ P →
        (∃ d' : Disk size Value, e.outcome = .terminated d' ∧ d' ∈ Q false) ∨
          ∃ atCrash postCrash : Disk size Value,
            e.outcome = .crashed atCrash postCrash ∧
              ∀ d' : Disk size Value, Restarts r postCrash d' → d' ∈ Q true

/-- **Crash Hoare logic over the asynchronous disk model.** The wanted data is the logic
`Logic size Value`: validity of crash triples `{P} c {Q} {C}` (`Logic.triple`, pinned by
`Logic.triple_iff`: every execution of `c` from `P` either terminates in `Q` or crashes in a disk in
`C` at the crash point, while each post-crash disk follows the model's crash relation
(`Command.crashLaw`)) and validity of recovery specifications `{P} c ≫ r {Q}` (`Logic.recovery`,
pinned by `Logic.recovery_iff`: every execution of `c` from `P` either terminates in a disk in
`Q false`, or crashes, and then every run of `r` from the post-crash disk that terminates, after
crashing and restarting any number of times per `Restarts`, ends in a disk in `Q true`; the flag
says whether the run completed or recovered, the source's `ret`; `c` is never rerun). States are
disks of the reused `Cslib.Hoare.AsyncDisk.model`, and every crash outcome follows that model's
crash relation (`Command.crashLaw`). Recovery validity is partial: it constrains the executions in
which `r` eventually terminates.

Source: H. Chen, D. Ziegler, T. Chajed, A. Chlipala, M. F. Kaashoek and N. Zeldovich,
"Using Crash Hoare logic for certifying the FSCQ file system", SOSP 2015, Section 3. -/
def crashHoareLogic (size : ℕ) (Value : Type*) : Logic size Value where
  triple P c Q C := ∀ e ∈ c.executions, e.start ∈ P →
    (∃ d, e.outcome = .terminated d ∧ d ∈ Q) ∨
      ∃ a b, e.outcome = .crashed a b ∧ a ∈ C
  triple_iff _ _ _ _ := Iff.rfl
  recovery P c r Q := ∀ e ∈ c.executions, e.start ∈ P →
    (∃ d, e.outcome = .terminated d ∧ d ∈ Q false) ∨
      ∃ a b, e.outcome = .crashed a b ∧ ∀ d, Restarts r b d → d ∈ Q true
  recovery_iff _ _ _ _ := Iff.rfl

end Cslib.Hoare.CrashHoareLogicWanted

namespace Cslib.Hoare.CrashRecovery

open Cslib.Hoare.AsyncDisk (Disk model)
open Cslib.Hoare.CrashHoareLogicWanted

variable {size : ℕ} {Value : Type*}

/-- **Precondition for one attempt, with separate return and reboot assertions.** Every
recorded execution from the initial disk must return in `Q` or reboot in `I`. In the crash
case `I` is tested on the disk *after* reboot, not at the crash point.

Source: Chen et al., [§3.4, Fig. 7, p. 7](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=7),
for the distinction between normal completion and recovery. The one-attempt predicate is
defined here on executions with recorded crash outcomes. -/
def attemptPre (c : Command size Value) (Q I : Set (Disk size Value)) : Set (Disk size Value) :=
  {s | ∀ e ∈ c.executions, e.start = s → match e.outcome with
    | .terminated d => d ∈ Q
    | .crashed _ b => b ∈ I}

/-- **Safe starting disks for repeated recovery.** All final disks reachable by finitely
many crashes and a successful return of the recovery command must belong to `Q`. A disk
with no such return satisfies this partial-correctness precondition.

Source: Chen et al., [§3.4, Figs. 6–7, p. 7](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=7),
for rerunning recovery after each reboot. The precondition is defined here for the
terminating outcomes of the restart relation. -/
def restartPre (r : Command size Value) (Q : Set (Disk size Value)) : Set (Disk size Value) :=
  {s | ∀ d, Restarts r s d → d ∈ Q}

/-- **The recovery precondition unfolds by one attempt.** A disk satisfies partial recovery
correctness exactly when each immediate return satisfies `Q` and every recorded reboot
again satisfies the same recovery precondition. No bound on the number of restarts is needed.

Source: Chen et al., [§3.4, p. 7](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=7),
for the restart semantics; the fixed-point equality is derived here. -/
theorem restartPre_unfold (r : Command size Value) (Q : Set (Disk size Value)) :
    restartPre r Q = attemptPre r Q (restartPre r Q) := by
  ext s; constructor
  · intro safe e he hs
    cases ho : e.outcome with
    | terminated d => exact safe d (.done e he hs ho)
    | crashed a b => exact fun d rest => safe d (.crash e a b he hs ho rest)
  · intro step d path
    cases path with
    | done e he hs ho => simpa only [ho] using step e he hs
    | crash e a b he hs ho rest =>
      have next : b ∈ restartPre r Q := by simpa only [ho] using step e he hs
      exact next _ rest

/-- **The greatest restart-closed safety invariant.** Every disk in `I` is safe for `Q`
if each recovery attempt from `I` either returns in `Q` or reboots in `I`. Together with
the unfolding equality this characterizes `restartPre` as the greatest such set.

Source: Chen et al., [§3.4, Fig. 6, p. 7](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=7),
for the use of a recovery invariant; the maximality assertion is derived here. -/
theorem subset_restartPre (r : Command size Value) (Q I : Set (Disk size Value))
    (closed : I ⊆ attemptPre r Q I) : I ⊆ restartPre r Q := by
  intro s hs d path
  induction path with
  | done e he eq ho => simpa only [ho] using closed hs e he eq
  | crash e a b he eq ho _ ih =>
    apply ih; simpa only [ho] using closed hs e he eq

private theorem recovery_iff_pre (L : Logic size Value) (P : Set (Disk size Value))
    (c r : Command size Value) (Q : Bool → Set (Disk size Value)) :
    L.recovery P c r Q ↔ P ⊆ attemptPre c (Q false) (restartPre r (Q true)) := by
  rw [L.recovery_iff]; constructor
  · intro h s hs e he eq
    rcases h e he (eq ▸ hs) with ⟨d, ho, ok⟩ | ⟨a, b, ho, ok⟩ <;> rw [ho] <;> exact ok
  · intro h e he hs
    have ok := h hs e he rfl
    cases ho : e.outcome with
    | terminated d => exact Or.inl ⟨d, rfl, by simpa only [ho] using ok⟩
    | crashed a b =>
      exact Or.inr ⟨a, b, rfl, by simpa only [ho, restartPre, Set.mem_ofPred_eq] using ok⟩

/-- **Recovery validity is equivalent to a restart-invariant certificate.** There exists a
set of reboot disks `I` such that every recorded attempt of the main command from `P`
returns in `Q false` or reboots in `I`, and every recovery attempt from `I` returns in
`Q true` or reboots in `I` again. This is equivalent to partial recovery correctness
from `P`; it does not require recovery to terminate.

Source: Chen et al., [§3.4, Figs. 6–7, p. 7](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=7),
for the restart rule and separate recovered postcondition. Necessity and sufficiency for
recorded execution outcomes are proved here. -/
theorem recovery_iff_exists_invariant (L : Logic size Value) (P : Set (Disk size Value))
    (c r : Command size Value) (Q : Bool → Set (Disk size Value)) :
    L.recovery P c r Q ↔ ∃ I : Set (Disk size Value),
      P ⊆ attemptPre c (Q false) I ∧ I ⊆ attemptPre r (Q true) I := by
  rw [recovery_iff_pre]; constructor
  · intro h; exact ⟨_, h, (restartPre_unfold r (Q true)).le⟩
  · rintro ⟨I, main, closed⟩ s hs e he eq
    have ok := main hs e he eq
    cases ho : e.outcome with
    | terminated d => simpa only [ho] using ok
    | crashed a b => apply subset_restartPre r (Q true) I closed; simpa only [ho] using ok

/-- **A pair of crash triples suffices for recovery.** Assume that the main command from `P`
returns in `Q false` or crashes in `C`, and that recovery from `I` returns in `Q true`
or crashes in `C`. If every legal reboot from a crash-point disk in `C` lies in `I`, then
the recovery specification holds from `P`. This tests *all* legal reboots from `C`, not
only those recorded by the commands.

Source: Chen et al., [§§3.2–3.4, Figs. 3, 6–7, pp. 5–7](https://people.csail.mit.edu/nickolai/papers/chen-fscq.pdf#page=5),
for crash conditions and repeated recovery. The sufficient rule for the recorded-execution
model is derived here. -/
theorem recovery_of_crash_triples (L : Logic size Value) (P C I : Set (Disk size Value))
    (c r : Command size Value) (Q : Bool → Set (Disk size Value))
    (main : L.triple P c (Q false) C) (recover : L.triple I r (Q true) C)
    (reboot : ∀ a ∈ C, ∀ b, (model size Value).crash a b → b ∈ I) : L.recovery P c r Q := by
  have one (p q : Set (Disk size Value)) (k : Command size Value) (h : L.triple p k q C) :
      p ⊆ attemptPre k q I := by
    intro s hs e he eq
    rcases (L.triple_iff _ _ _ _).mp h e he (eq ▸ hs) with ⟨d, ho, ok⟩ | ⟨a, b, ho, ok⟩
    · rw [ho]; exact ok
    · rw [ho]; exact reboot a ok b (k.crashLaw e he a b ho)
  exact (recovery_iff_exists_invariant L P c r Q).mpr
    ⟨I, one _ _ c main, one _ _ r recover⟩

end Cslib.Hoare.CrashRecovery
