/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Basic
public import Mathlib.Computability.NFA

/-!
# Register automata with simultaneous writes and an undefined value

Unlike `TransitionRule`, a `ParallelRule` may write several registers at once. Its guard can
also test for an undefined register: we use `QFFormula.evalTotal` on optional values rather than
requiring every mentioned register to be defined. `Config` still has exactly the physical
registers. The extra formula variable is a constant, not an additional storage location.

`ParallelRegisterAutomaton.toNFA` gives the configuration graph. Mathlib's `NFA.Path` records
runs and `NFA.accepts` gives the language, using the lists underlying `DataWord`.

## References

* [L. Clemente, S. Lasota and R. Piórkowski, *Determinisability of register and timed automata*
  (§§1.2, 2–3)][clemente2022determinisability] (not read; unverified).
-/

public section

namespace Cslib.Automata.Register

/-- A rule for $k$ registers and $n$ locations specifies a source, a letter, a Boolean combination
of equalities, a subset of the registers to overwrite with the input value and a destination.
The guard can compare the input, the old contents and the undefined value. The write set may be
empty, including when $k = 0$. -/
structure ParallelRule (S : Type*) (k n : ℕ) where
  /-- Location before the step. -/
  src : Fin n
  /-- Required input letter. -/
  label : S
  /-- Equality test with slot zero reserved for the undefined value. -/
  guard : QFFormula eqSig (k + 1)
  /-- Registers to be updated simultaneously. -/
  store : Finset (Fin k)
  /-- Location after the step. -/
  dst : Fin n

variable {S Atom : Type*} {k n : ℕ}

/-- Test a rule's guard on a valuation of $k$ registers and an input atom. Formula slot zero
always denotes $\bot$, slot $i+1$ denotes register $i$, and the input variable denotes the
present atom. Equality is ordinary equality on optional atoms: two undefined slots compare equal. -/
def ParallelRule.Holds (t : ParallelRule S k n) (μ : Fin k → Option Atom) (a : Atom) : Prop :=
  t.guard.evalTotal (eqStructure (Option Atom)) (Fin.cons none μ) (some a)

/-- A nondeterministic register automaton over a finite alphabet and countably infinite equality
atoms has $k$ registers, $n$ locations, sets of initial and final locations and finitely many
rules. Each rule reads one letter and atom and can store that atom in any subset of the registers.
There are no silent steps or guessed values. Both counts may be zero; either location set may be
empty.

Source: [L. Clemente, S. Lasota and R. Piórkowski,
*Determinisability of register and timed automata* (§§2–3)][clemente2022determinisability]
(not read; unverified). -/
structure ParallelRegisterAutomaton (S Atom : Type*) [Finite S] [Countable Atom] [Infinite Atom]
    (k n : ℕ) where
  /-- Possible starting locations. -/
  init : Set (Fin n)
  /-- Accepting locations. -/
  accept : Set (Fin n)
  /-- The finite transition table. -/
  rules : Finset (ParallelRule S k n)

namespace ParallelRegisterAutomaton

variable [Finite S] [Countable Atom] [Infinite Atom]

/-- Configuration graph of a register automaton with simultaneous writes. Start at an initial
location with every register undefined. From the source of a rule with the current letter and a
true guard, move to its destination, putting the current atom in just the selected registers.
A finite sequence of letter–atom pairs is accepted if a path reading it ends at a final location;
the empty word requires a location that is both initial and final. -/
def toNFA (A : ParallelRegisterAutomaton S Atom k n) : NFA (S × Atom) (Config (Fin n) Atom k) where
  start := Config.init '' A.init
  accept := {c | c.state ∈ A.accept}
  step c p := {d | ∃ t ∈ A.rules, t.src = c.state ∧ t.label = p.1 ∧ t.Holds c.regs p.2 ∧
    d = ⟨t.dst, fun i => if i ∈ t.store then some p.2 else c.regs i⟩}

/-- A register automaton with simultaneous writes is deterministic if exactly one location is
initial and rules with the same source and letter agree on both the write set and destination
whenever some valuation and input atom satisfy both guards. Even unreachable valuations count;
there need not be an enabled rule. -/
def IsDeterministic (A : ParallelRegisterAutomaton S Atom k n) : Prop :=
  (∃! q, q ∈ A.init) ∧ ∀ t ∈ A.rules, ∀ u ∈ A.rules, t.src = u.src → t.label = u.label →
    (∃ (μ : Fin k → Option Atom) (a : Atom), t.Holds μ a ∧ u.Holds μ a) →
    t.store = u.store ∧ t.dst = u.dst

/-- A language of finite words over a finite alphabet paired with countably infinite equality
atoms is an NRA language if some nondeterministic register automaton with simultaneous writes
accepts it. The finite numbers of registers and locations are unrestricted. -/
def IsNRALanguage (L : Language (S × Atom)) : Prop :=
  ∃ k n, ∃ A : ParallelRegisterAutomaton S Atom k n, A.toNFA.accepts = L

/-- A language of finite words over a finite alphabet paired with countably infinite equality
atoms is a $b$-DRA language if a deterministic automaton with simultaneous writes, at most $b$
registers and any finite number of locations accepts it. Applied to an NRA's language, this is
bounded DRA membership, including the case $b = 0$. -/
def IsDRALanguageWithAtMost (b : ℕ) (L : Language (S × Atom)) : Prop :=
  ∃ k ≤ b, ∃ n, ∃ A : ParallelRegisterAutomaton S Atom k n, A.IsDeterministic ∧ A.toNFA.accepts = L

/-- A language of finite words over a finite alphabet paired with countably infinite equality
atoms is a DRA language if a deterministic register automaton with simultaneous writes accepts it
for some finite register bound. Applied to an NRA's language, this is unbounded DRA membership. -/
def IsDRALanguage (L : Language (S × Atom)) : Prop :=
  ∃ b, IsDRALanguageWithAtMost b L

end ParallelRegisterAutomaton

end Cslib.Automata.Register
