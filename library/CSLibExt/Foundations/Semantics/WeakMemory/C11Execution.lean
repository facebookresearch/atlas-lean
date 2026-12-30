/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Rel
public import Mathlib.Order.Defs.Unbundled

/-!
# C11 executions and event labels

The executions of the C11 model of M. Batty, A. F. Donaldson and J. Wickerson, *Overhauling SC
Atomics in C11 and OpenCL*, POPL 2016, §§2.1–2.2, Definitions 1–6, for a fixed parallel
composition of sequential threads, without locks, consume ordering or unsequenced races.

Locations `L` are fixed together with the set `atomicLoc` of those declared atomic, and values `V`
together with a value `zero`. An execution has a set of events drawn from a type `Ev` of event
identifiers, a label for each event, one initial event per location, a thread equivalence on the
non-initial events and a sequenced-before relation inside it. A read-modify-write is a single
event, which both reads and writes.

## Main definitions

- `MemOrder`, `Label`, `Label.Legal`: memory orders, event labels and the orders allowed on them.
- `Execution`: a C11 execution.
- `Execution.reads`, `Execution.writes`, `Execution.fences`, `Execution.atomics`,
  `Execution.withOrder`: the events that read, write or fence, the atomic accesses together with
  the fences, and those carrying a given order.
- `BasicExecutions`: the set of executions a program supplies from its thread semantics.
-/

@[expose] public section

namespace Cslib.Semantics.WeakMemory.C11

/-- The memory orders of C11 atomic events: relaxed, acquire, release, acquire-release and
sequentially consistent. -/
inductive MemOrder where
  | rlx | acq | rel | acqRel | sc
  deriving DecidableEq

/-- The label of a C11 event over locations `L` and values `V`. A read or a write carries an order
(`none` for a non-atomic access), a location and the value read or written. An atomic
read-modify-write is a single event carrying an order, a location, the value read and the value
written. A fence carries only an order. -/
inductive Label (L V : Type*) where
  | read (order : Option MemOrder) (loc : L) (val : V)
  | write (order : Option MemOrder) (loc : L) (val : V)
  | rmw (order : MemOrder) (loc : L) (valRead valWritten : V)
  | fence (order : MemOrder)

namespace Label

variable {L V : Type*}

/-- The order of a label: `none` exactly for a non-atomic read or write. -/
def order : Label L V → Option MemOrder
  | .read o _ _ | .write o _ _ => o
  | .rmw o _ _ _ | .fence o => some o

/-- A label reads: it is a read or a read-modify-write. -/
def IsRead : Label L V → Prop
  | .read .. | .rmw .. => True
  | .write .. | .fence _ => False

/-- A label writes: it is a write or a read-modify-write. -/
def IsWrite : Label L V → Prop
  | .write .. | .rmw .. => True
  | .read .. | .fence _ => False

/-- A label is a fence. -/
def IsFence : Label L V → Prop
  | .fence _ => True
  | .read .. | .write .. | .rmw .. => False

/-- The order of a label is allowed. On memory accesses, acquire requires a read, release a write
and acquire-release a read-modify-write: a read-only access is neither release nor
acquire-release, and a write-only access is neither acquire nor acquire-release. A
read-modify-write and a fence may carry any order. -/
def Legal : Label L V → Prop
  | .read o _ _ => o ≠ some .rel ∧ o ≠ some .acqRel
  | .write o _ _ => o ≠ some .acq ∧ o ≠ some .acqRel
  | .rmw .. | .fence _ => True

end Label

/-- **A C11 execution.** Fix locations `L`, those in `atomicLoc` declared atomic, and values `V`
with a value `zero`. An execution consists of

- a set `events` of event identifiers from `Ev` and a label `lbl e` for each event `e`, whose order
  is allowed (`Label.Legal`); labels outside `events` are unconstrained and ignored by the
  conditions here and by `reads`, `writes`, `fences`, `atomics` and `withOrder`;
- for each location `x`, an initial event `init x`, a non-atomic write of `zero` to `x`, even when
  `x` is declared atomic; the initial events are the range of `init`, one per location;
- a relation `thd` on the non-initial events, an equivalence relation on them grouping events by
  thread;
- a relation `sb` (sequenced-before), an irreflexive and transitive subrelation of `thd`.

Source: M. Batty, A. F. Donaldson and J. Wickerson, *Overhauling SC Atomics in C11 and OpenCL*,
POPL 2016, §2 opening, §§2.1–2.2, Definitions 1–6. -/
structure Execution (Ev L V : Type*) (atomicLoc : Set L) (zero : V) where
  /-- The events. -/
  events : Set Ev
  /-- The label of each event. -/
  lbl : Ev → Label L V
  /-- Every event carries an allowed order. -/
  legal : ∀ e ∈ events, (lbl e).Legal
  /-- The initial event of each location. -/
  init : L → Ev
  /-- Initial events are events. -/
  init_mem : ∀ x, init x ∈ events
  /-- The initial event of `x` writes `zero` to `x` non-atomically. -/
  init_lbl : ∀ x, lbl (init x) = .write none x zero
  /-- The same-thread relation. -/
  thd : SetRel Ev Ev
  /-- Only non-initial events are related by `thd`. -/
  thd_subset : thd ⊆ (events \ Set.range init) ×ˢ (events \ Set.range init)
  /-- On the non-initial events, `thd` is an equivalence relation. -/
  thd_equiv : IsEquiv ↥(events \ Set.range init) fun a b => (a.1, b.1) ∈ thd
  /-- Sequenced-before. -/
  sb : SetRel Ev Ev
  /-- Sequenced events are in the same thread. -/
  sb_subset : sb ⊆ thd
  /-- No event is sequenced before itself. -/
  sb_irrefl : sb.IsIrrefl
  /-- Sequenced-before is transitive. -/
  sb_trans : sb.IsTrans

namespace Execution

variable {Ev L V : Type*} {atomicLoc : Set L} {zero : V} (X : Execution Ev L V atomicLoc zero)

/-- The initial events, one non-atomic write of `zero` per location. -/
def initEvents : Set Ev := Set.range X.init

/-- The events that read: reads and read-modify-writes. -/
def reads : Set Ev := {e | e ∈ X.events ∧ (X.lbl e).IsRead}

/-- The events that write: writes, including the initial ones, and read-modify-writes. -/
def writes : Set Ev := {e | e ∈ X.events ∧ (X.lbl e).IsWrite}

/-- The fences. -/
def fences : Set Ev := {e | e ∈ X.events ∧ (X.lbl e).IsFence}

/-- The atomic accesses together with the fences: the events whose label carries an order. -/
def atomics : Set Ev := {e | e ∈ X.events ∧ (X.lbl e).order.isSome}

/-- The events carrying the order `o`, a subset of `atomics`. -/
def withOrder (o : MemOrder) : Set Ev := {e | e ∈ X.events ∧ (X.lbl e).order = some o}

end Execution

/-- **Basic executions.** The set of executions that a program supplies from its thread semantics,
before shared memory constrains the values read. It is an input to the model, not defined by the
memory axioms. -/
abbrev BasicExecutions (Ev L V : Type*) (atomicLoc : Set L) (zero : V) :=
  Set (Execution Ev L V atomicLoc zero)

end Cslib.Semantics.WeakMemory.C11
