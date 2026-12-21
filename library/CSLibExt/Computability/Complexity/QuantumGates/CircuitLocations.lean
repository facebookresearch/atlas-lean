/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Insert

/-!
# Locations of a quantum circuit

A wire participates once per step from its preparation through its measurement, including both
endpoints. Idle time on a live wire is an explicit wait. Only the schedule and wire incidence are
modeled; gate labels may retain additional data, but no quantum evolution or noise law is assumed.

## Source

Daniel Gottesman, *An Introduction to Quantum Error Correction and Fault-Tolerant Quantum
Computation*, arXiv:0904.2557, §5.1, Definition 6 (circuit locations and consecutiveness), and
§5.2, Theorem 10 (size convention).
-/

@[expose] public section

namespace Cslib.Quantum

/-- The operation at a single location. A gate has a label and acts on a nonempty set of wires;
there is no bound of two on its arity. Each of the other operations involves a single wire. -/
inductive LocationOp (Wire Gate : Type*) where
  | prepare (wire : Wire)
  | gate (label : Gate) (wires : Finset Wire) (nonempty : wires.Nonempty)
  | wait (wire : Wire)
  | measure (wire : Wire)
  deriving DecidableEq

/-- The wires participating in an operation, including the wire of an explicit wait. -/
def LocationOp.support {Wire Gate : Type*} : LocationOp Wire Gate → Finset Wire
  | .prepare q | .wait q | .measure q => {q}
  | .gate _ wires _ => wires

/-- A finite schedule of location occurrences. The occurrences are indexed by
$\operatorname{Fin}(\mathrm{size})$, so a multiwire gate is counted once. Wire names designate
individual lifetimes, not reusable hardware slots. First and last occurrences are specified per
wire, not globally for the register. Each wire $q$ has exactly one preparation, at the occurrence
$\operatorname{first}(q)$, and exactly one measurement, at the occurrence $\operatorname{last}(q)$;
every occurrence $i$ whose operation involves $q$ has $\operatorname{time}(i)$ between
$\operatorname{time}(\operatorname{first}(q))$ and $\operatorname{time}(\operatorname{last}(q))$,
inclusive; each step $t$ in that range has exactly one occurrence whose operation involves $q$; and
every wire is used. -/
structure CircuitLocations (Wire Gate : Type*) where
  /-- Number of time steps in this division of the circuit. -/
  steps : ℕ
  /-- Number of location occurrences. -/
  size : ℕ
  /-- Time step of an occurrence. -/
  time : Fin size → Fin steps
  /-- Operation at an occurrence. -/
  op : Fin size → LocationOp Wire Gate
  /-- The preparation introducing each wire. -/
  first : Wire → Fin size
  /-- The measurement removing each wire. -/
  last : Wire → Fin size
  prepare_iff (i q) : op i = .prepare q ↔ i = first q
  measure_iff (i q) : op i = .measure q ↔ i = last q
  within_lifetime (i q) : q ∈ (op i).support → time (first q) ≤ time i ∧ time i ≤ time (last q)
  covers_once (q t) : time (first q) ≤ t → t ≤ time (last q) →
    ∃! i, time i = t ∧ q ∈ (op i).support

namespace CircuitLocations

variable {Wire Gate : Type*} (C : CircuitLocations Wire Gate)

/-- A wire is live from its preparation through its measurement, endpoints included. -/
def Live (q : Wire) (t : Fin C.steps) : Prop := C.time (C.first q) ≤ t ∧ t ≤ C.time (C.last q)

/-- An occurrence involving `q` exists at a step if and only if the wire is live there. -/
theorem occurs_iff_live (q : Wire) (t : Fin C.steps) :
    (∃ i, C.time i = t ∧ q ∈ (C.op i).support) ↔ C.Live q t := by
  constructor
  · rintro ⟨i, rfl, hi⟩
    exact C.within_lifetime i q hi
  · rintro ⟨hf, hl⟩
    exact (C.covers_once q t hf hl).exists

/-- Locations at the same step that share a wire are the same occurrence. -/
theorem eq_of_shared_wire_of_time_eq {i j : Fin C.size} {q : Wire}
    (hi : q ∈ (C.op i).support) (hj : q ∈ (C.op j).support) (ht : C.time i = C.time j) :
    i = j := by
  obtain ⟨hf, hl⟩ := C.within_lifetime i q hi
  exact (C.covers_once q (C.time i) hf hl).unique ⟨rfl, hi⟩ ⟨ht.symm, hj⟩

/-- A wire's preparation strictly precedes its measurement: the two distinct operations cannot
occupy the same live wire in one step. -/
theorem first_lt_last (q : Wire) : C.time (C.first q) < C.time (C.last q) := by
  have hf := (C.prepare_iff (C.first q) q).2 rfl
  have hl := (C.measure_iff (C.last q) q).2 rfl
  have hq : q ∈ (C.op (C.first q)).support := by simp [hf, LocationOp.support]
  have hq' : q ∈ (C.op (C.last q)).support := by simp [hl, LocationOp.support]
  refine Nat.lt_of_le_of_ne (C.within_lifetime _ q hq).2 fun he => ?_
  have hij := C.eq_of_shared_wire_of_time_eq hq hq' (Fin.ext he)
  rw [hij, hl] at hf
  contradiction

/-- At any nonfinal occurrence on a wire, that wire has a unique occurrence exactly one step
later. The successor belongs to the wire; a multiwire gate need not have a single successor. -/
theorem existsUnique_next_on_wire {i : Fin C.size} {q : Wire} (hi : q ∈ (C.op i).support)
    (hne : i ≠ C.last q) :
    ∃! j, (C.time j).val = (C.time i).val + 1 ∧ q ∈ (C.op j).support := by
  obtain ⟨hf, hl⟩ := C.within_lifetime i q hi
  have hq : q ∈ (C.op (C.last q)).support := by
    rw [(C.measure_iff _ q).2 rfl]
    exact Finset.mem_singleton_self q
  have hlt : (C.time i).val < (C.time (C.last q)).val :=
    Nat.lt_of_le_of_ne hl fun he => hne (C.eq_of_shared_wire_of_time_eq hi hq (Fin.ext he))
  let t : Fin C.steps := ⟨(C.time i).val + 1, Nat.lt_of_le_of_lt hlt (C.time (C.last q)).isLt⟩
  obtain ⟨j, ⟨ht, hj⟩, hu⟩ := C.covers_once q t (Nat.le_trans hf (Nat.le_succ _)) hlt
  exact ⟨j, ⟨congrArg Fin.val ht, hj⟩, fun k hk => hu k ⟨Fin.ext hk.1, hk.2⟩⟩

/-- Consecutive locations occur one time step apart, in either order, and share at least one wire.
In particular two multiwire gates need not have identical supports. -/
def Consecutive (i j : Fin C.size) : Prop :=
  ((C.time i).val + 1 = (C.time j).val ∨ (C.time j).val + 1 = (C.time i).val) ∧
    ∃ q, q ∈ (C.op i).support ∧ q ∈ (C.op j).support

/-- The undirected consecutive-location relation is symmetric. -/
theorem Consecutive.symm {i j : Fin C.size} (h : C.Consecutive i j) : C.Consecutive j i := by
  obtain ⟨ht, q, hi, hj⟩ := h
  exact ⟨ht.symm, q, hj, hi⟩

end CircuitLocations

end Cslib.Quantum
