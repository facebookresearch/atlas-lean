/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Function.Basic

/-! # Mutual exclusion with an atomic test-and-set bit -/

@[expose] public section

namespace Cslib.Distributed.TestAndSetMutex

variable {n : ℕ}

/-- The four regions of a process in the test-and-set mutual exclusion algorithm.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§§18.1 and 18.3.1, Algorithm 18.1. -/
inductive Region
  | remainder | trying | critical | exiting
  deriving DecidableEq

/-- A configuration records the program region of each of the `n` processes and one shared bit.
There is no stored owner identity.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, Algorithm 18.1. -/
structure State (n : ℕ) where
  pc : Fin n → Region
  lock : Bool

/-- Atomic test-and-set, returning the old bit together with the new bit, in that order.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, test-and-set primitive on p. 152. -/
def testAndSet (old : Bool) : Bool × Bool := (old, true)

/-- A label schedules one process. Its Boolean component records whether the process finishes
its local work if it is in the remainder or critical region. The protocol ignores the component
in the trying and exit regions, where the step is an atomic test-and-set or reset.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.1 and Algorithm 18.1, lines 2–5.

The label representation is derived here. -/
abbrev Action (n : ℕ) := Fin n × Bool

/-- Initially all processes are in the remainder region and the lock is clear.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, Algorithm 18.1 and the progress argument on p. 152. -/
def initial : State n := ⟨fun _ => .remainder, false⟩

/-- Replace one program region and give the next shared bit.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
Algorithm 18.1.

Derived here as the common update for the atomic steps. -/
def update (s : State n) (i : Fin n) (r : Region) (b : Bool) : State n :=
  ⟨Function.update s.pc i r, b⟩

/-- A step is one scheduled process move: local work may finish, a trying process tests and sets
and enters only on a return of zero, and an exiting process resets and returns to remainder.
A test-and-set that returns one writes back the same bit, so the configuration is unchanged.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, Algorithm 18.1, lines 2–5. -/
def step (a : Action n) (s : State n) : State n :=
  match s.pc a.1 with
  | .remainder => if a.2 then update s a.1 .trying s.lock else s
  | .trying => if (testAndSet s.lock).1 then s
    else update s a.1 .critical (testAndSet s.lock).2
  | .critical => if a.2 then update s a.1 .exiting s.lock else s
  | .exiting => update s a.1 .remainder false

/-- Interleavings are paths in the labelled transition system of atomic process moves.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.1 and Algorithm 18.1.

The CSLib transition-system encoding is derived here. -/
def lts : LTS (State n) (Action n) where
  Tr s a t := step a s = t

/-- Scheduling another process leaves this process's region unchanged.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
Algorithm 18.1.

Derived here from the single-process updates. -/
theorem step_other (s : State n) {a : Action n} {j : Fin n} (hj : j ≠ a.1) :
    (step a s).pc j = s.pc j := by
  rcases a with ⟨i, b⟩
  change j ≠ i at hj
  cases b <;> cases hl : s.lock <;> cases hp : s.pc i <;>
    simp [step, hp, hl, testAndSet, update, Function.update_of_ne hj]

/-- An exiting process clears the bit and enters its remainder region in one move.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
Algorithm 18.1, line 4. -/
theorem step_exit (s : State n) (a : Action n) (hp : s.pc a.1 = .exiting) :
    (step a s).pc a.1 = .remainder ∧ (step a s).lock = false := by
  simp [step, hp, update]

/-- A trying process scheduled on a clear bit enters its critical region and sets the bit.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
Algorithm 18.1, line 2. -/
theorem step_acquire (s : State n) (a : Action n) (hp : s.pc a.1 = .trying)
    (hb : s.lock = false) : (step a s).pc a.1 = .critical ∧ (step a s).lock = true := by
  simp [step, hp, hb, testAndSet, update]

/-- A test-and-set attempt on a set bit leaves the trying process and the bit unchanged.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
Algorithm 18.1, line 2. -/
theorem step_busy (s : State n) (a : Action n) (hp : s.pc a.1 = .trying)
    (hb : s.lock = true) : step a s = s := by simp [step, hp, hb, testAndSet]

/-- If the bit is clear and the scheduled move is not a trying process's test-and-set, it stays
clear. Local work never writes the bit, and a reset writes zero.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
Algorithm 18.1.

Derived here from the four transition cases. -/
theorem step_clear (s : State n) (a : Action n) (hb : s.lock = false)
    (hp : s.pc a.1 ≠ .trying) : (step a s).lock = false := by
  rcases a with ⟨i, b⟩
  cases b <;> cases h : s.pc i <;> simp_all [step, update]

/-- A process holds the lock from the successful test-and-set through the exit region, until
it performs the reset.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, safety and progress arguments, pp. 152–153. -/
def Holds (s : State n) (i : Fin n) : Prop := s.pc i = .critical ∨ s.pc i = .exiting

private def Inv (s : State n) : Prop :=
  ∃ owner : Option (Fin n), s.lock = owner.isSome ∧ ∀ i, Holds s i ↔ owner = some i

private theorem holds_update (s : State n) (i j : Fin n) (r : Region) (b : Bool)
    (h : j ≠ i) : Holds (update s i r b) j ↔ Holds s j := by
  simp only [Holds, update, Function.update_of_ne h]

private theorem inv_change {s : State n} {o : Option (Fin n)} {i : Fin n} {r : Region}
    (h : ∀ j, Holds s j ↔ o = some j)
    (hi : (r = .critical ∨ r = .exiting) ↔ o = some i) :
    Inv (update s i r o.isSome) := by
  refine ⟨o, rfl, fun j => ?_⟩
  by_cases e : j = i
  · subst j
    simpa only [Holds, update, Function.update_self] using hi
  · exact (holds_update s i j r o.isSome e).trans (h j)

private theorem inv_step {s : State n} (a : Action n) (hs : Inv s) : Inv (step a s) := by
  obtain ⟨o, ho, hh⟩ := hs
  rcases a with ⟨i, b⟩
  cases hp : s.pc i with
  | remainder =>
    cases b
    · simpa [step, hp] using (show Inv s from ⟨o, ho, hh⟩)
    · simpa [step, hp, ho] using
        (inv_change (i := i) (r := .trying) hh (by simpa [Holds, hp] using hh i))
  | trying =>
    cases hb : s.lock
    · have hn : o = none := by cases o <;> simp_all
      have hstep : step (i, b) s = update s i .critical true := by
        simp [step, hp, testAndSet, hb]
      rw [hstep]
      refine ⟨some i, rfl, fun j => ?_⟩
      by_cases e : j = i
      · subst j; simp [Holds, update]
      · rw [holds_update s i j .critical true e, hh j, hn]
        simp [Ne.symm e]
    · simpa [step, hp, testAndSet, hb] using (show Inv s from ⟨o, ho, hh⟩)
  | critical =>
    cases b
    · simpa [step, hp] using (show Inv s from ⟨o, ho, hh⟩)
    · simpa [step, hp, ho] using
        (inv_change (i := i) (r := .exiting) hh (by simpa [Holds, hp] using hh i))
  | exiting =>
    have hi : o = some i := (hh i).mp (Or.inr hp)
    simp only [step, hp]
    refine ⟨none, rfl, fun j => ?_⟩
    by_cases e : j = i
    · subst j; simp [Holds, update]
    · rw [holds_update s i j .remainder false e, hh j, hi]
      simp [Ne.symm e]

private theorem inv_reachable {s : State n} (hs : lts.CanReach initial s) : Inv s := by
  obtain ⟨μ, hμ⟩ := hs
  refine LTS.mtrInv_of_trInv (lts := lts) (p := Inv) ?_ _ _ _ hμ ?_
  · intro u a v htr hi
    change step a u = v at htr
    exact htr ▸ inv_step a hi
  · exact ⟨none, rfl, fun i => by simp [initial, Holds]⟩

/-- In every reachable configuration, a set bit has exactly one holder and a clear bit has
none. The holder may be in the exit region as well as the critical region.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, safety and progress arguments, pp. 152–153.

The reachable-state invariant is derived here. -/
theorem lock_has_unique_holder {s : State n} (hs : lts.CanReach initial s) :
    (s.lock = true ↔ ∃ i, Holds s i) ∧ ∀ i j, Holds s i → Holds s j → i = j := by
  obtain ⟨o, ho, hh⟩ := inv_reachable hs
  refine ⟨?_, fun i j hi hj => Option.some.inj ((hh i).mp hi |>.symm.trans ((hh j).mp hj))⟩
  cases o with
  | none => simp [ho, hh]
  | some i => exact ⟨fun _ => ⟨i, (hh i).mpr rfl⟩, fun _ => ho⟩

/-- **Mutual exclusion.** For any number of processes and any finite interleaving, two
processes in the critical region of its reachable configuration must be the same process.
No fairness or termination hypothesis is needed for safety.

Source: J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6),
§18.3.1, Algorithm 18.1 and its safety proof. -/
theorem mutual_exclusion {s : State n} (hs : lts.CanReach initial s) {i j : Fin n}
    (hi : s.pc i = .critical) (hj : s.pc j = .critical) : i = j :=
  (lock_has_unique_holder hs).2 i j (Or.inl hi) (Or.inl hj)

end Cslib.Distributed.TestAndSetMutex
