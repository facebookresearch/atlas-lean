/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachineTerminal
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Set.Finite.Range
public import MathlibExt.Computability.ThreeCounterMachine
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SuccPred.Relation

/-!
# Repeated reachability for three-counter machines

The labels form a finite type. Each label except the halt label selects one instruction.
Configurations use `CounterMachine.Configuration Q 3`, and runs use infinite executions of
the resulting transition system with a single action label.
-/

@[expose] public section

open WantedExt.Logic.DeterministicThreeCounterMachinesWanted (Instruction)

namespace Cslib

/-- A deterministic machine with three natural-number counters. The entry label witnesses
nonemptiness. Finiteness restricts the label type to the machine model even though instruction
selection itself does not require enumerating the labels.

Source: Arnaud Sangnier, Nathalie Sznajder, Maria Potop-Butucaru and Sébastien Tixeuil,
"Parameterized Verification of Algorithms for Oblivious Robots on a Ring", Formal Methods in
Computer-Aided Design (FMCAD), 2017, doi:10.23919/FMCAD.2017.8102262; arXiv:1706.05193v1,
Section 3, counter-machine model, pp. 8–9, and Theorem 3 proof sketch, p. 11; Appendix C,
p. 22, for the return to the all-zero entry configuration (not read; unverified). -/
structure ThreeCounterMachine (Q : Type*) [_finite : Finite Q] where
  /-- The entry label. -/
  entry : Q
  /-- The only label without an instruction. -/
  halt : Q
  /-- The unique instruction selected at each nonhalt label. -/
  instruction : ∀ q, q ≠ halt → Instruction Q

namespace ThreeCounterMachine

open CounterMachine (Configuration)

variable {Q : Type*}

/-- Increment the selected counter and jump, or branch on zero, decrementing only in the
positive case. All other counters retain their values. -/
def execute (v : Fin 3 → ℕ) : Instruction Q → Configuration Q 3
  | .inc i q => (q, Function.update v i (v i + 1))
  | .jzdec i q₀ q₁ => if v i = 0 then (q₀, v) else (q₁, Function.update v i (v i - 1))

variable [Finite Q] (M : ThreeCounterMachine Q)

/-- A step executes the instruction at the current label. There is no step from halt. -/
def Step (x y : Configuration Q 3) : Prop :=
  ∃ h : x.1 ≠ M.halt, y = execute x.2 (M.instruction x.1 h)

/-- The finite instruction table, with one pair for each label other than halt. -/
noncomputable def program : Finset (Q × Instruction Q) :=
  (Set.finite_range fun q : {q // q ≠ M.halt} ↦ (q.val, M.instruction q.val q.property)).toFinset

/-- Dispatch by label agrees with selecting an instruction from the finite program and
updating the three counters pointwise. -/
theorem step_iff_mem_program (x y : Configuration Q 3) :
    M.Step x y ↔ ∃ i : Instruction Q, (x.1, i) ∈ M.program ∧
      y = match i with
        | .inc r q => (q, fun j ↦ if j = r then x.2 r + 1 else x.2 j)
        | .jzdec r q₀ q₁ =>
          if x.2 r = 0 then (q₀, x.2) else (q₁, fun j ↦ if j = r then x.2 r - 1 else x.2 j) := by
  have upd (r : Fin 3) (a : ℕ) :
      Function.update x.2 r a = fun j ↦ if j = r then a else x.2 j :=
    funext (Function.update_apply _ _ _)
  simp only [program, Set.Finite.mem_toFinset, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨M.instruction x.1 h, ⟨⟨x.1, h⟩, rfl, rfl⟩, ?_⟩
    cases M.instruction x.1 h <;> simp only [execute, upd]
  · rintro ⟨i, ⟨⟨q, hq⟩, he, rfl⟩, rfl⟩
    change q = x.1 at he
    subst q
    refine ⟨hq, ?_⟩
    cases M.instruction x.1 hq <;> simp only [execute, upd]

/-- An infinite run starts at any configuration and takes one machine step at each time. -/
def IsRun (u : ℕ → Configuration Q 3) : Prop :=
  (LTS.mk fun x (_ : Unit) ↦ M.Step x).OmegaExecution ⟨u⟩ (ωSequence.const ())

/-- A single natural number strictly bounds all three counters at every time. -/
def IsSpaceBounded (u : ℕ → Configuration Q 3) : Prop :=
  ∃ K : ℕ, ∀ t i, (u t).2 i < K

/-- Every infinite space-bounded run, from any configuration, visits the entry label
infinitely often. -/
def IsBoundedStronglyCyclic : Prop :=
  ∀ u, M.IsRun u → IsSpaceBounded u → Set.Infinite {t | (u t).1 = M.entry}

/-- From the entry label with any three counter values, finitely many steps, possibly zero,
reach the entry label with all counters zero. -/
def IsZeroInitializing : Prop :=
  ∀ v : Fin 3 → ℕ, Relation.ReflTransGen M.Step (M.entry, v) (M.entry, 0)

variable (C : {M : ThreeCounterMachine Q // M.IsBoundedStronglyCyclic ∧ M.IsZeroInitializing})

/-- On bounded-strongly-cyclic, zero-initializing machines, repeated reachability asks for an
infinite space-bounded run from the entry label with all three counters zero.

Source: Arnaud Sangnier, Nathalie Sznajder, Maria Potop-Butucaru and Sébastien Tixeuil,
"Parameterized Verification of Algorithms for Oblivious Robots on a Ring", Formal Methods in
Computer-Aided Design (FMCAD), 2017, doi:10.23919/FMCAD.2017.8102262; arXiv:1706.05193v1,
Section 3, counter-machine model, pp. 8–9, and Theorem 3 proof sketch, p. 11; Appendix C,
p. 22, for the return to the all-zero entry configuration (not read; unverified). -/
def RepeatedReachability : Prop :=
  ∃ u, u 0 = (C.val.entry, 0) ∧ C.val.IsRun u ∧ IsSpaceBounded u

/-- If a bounded-strongly-cyclic, zero-initializing machine has an infinite space-bounded run
from the all-zero entry configuration, it can return there in a positive number of steps. -/
theorem RepeatedReachability.returns (h : RepeatedReachability C) :
    Relation.TransGen C.val.Step (C.val.entry, 0) (C.val.entry, 0) := by
  obtain ⟨u, start, run, bound⟩ := h
  obtain ⟨t, visit, ht⟩ := (C.property.1 u run bound).exists_gt 0
  have segment := transGen_of_succ_of_lt (fun i j ↦ C.val.Step (u i) (u j))
    (fun i _ ↦ run i) ht
  have reach : Relation.TransGen C.val.Step (u 0) (u t) :=
    Relation.TransGen.lift u (p := C.val.Step) (fun _ _ h ↦ h) 0 t segment
  rw [start] at reach
  apply Relation.TransGen.trans_left reach
  change (u t).1 = C.val.entry at visit
  change Relation.ReflTransGen _ ((u t).1, (u t).2) _
  rw [visit]
  exact C.property.2 _

end ThreeCounterMachine

end Cslib
