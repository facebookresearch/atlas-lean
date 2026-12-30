/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.SingleStep
public import CSLibExt.Computability.Complexity.USTCON.Machine.Layout
import Mathlib.Tactic

/-! # Composition of timed boundary executions

A bound $B$ on reachable configuration cores gives a clock unit of $B+m+3$ transitions, where
$m$ is the register width. Budgets add across a normal instruction boundary; uniform branches
reach the selected continuation, and an explicit reject halts with output false.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal

/-- **Environment for a timed boundary execution.** A fixed compiler, input and logical stream,
together with an upper bound on the number of cores reachable on that input. -/
structure ClockEnv (R : ℕ) (L : Type) (x : List Bool) where
  /-- At least one register is available to the compiler. -/
  positive : 0 < R
  /-- Program whose labels occur at the boundaries. -/
  prog : RegProg R L
  /-- Logical stream read by guess instructions. -/
  coins : ℕ → Bool
  /-- Bound on the number of reachable readable configurations. -/
  cores : ℕ
  /-- The bound covers the ends of every computation path on this input. -/
  bounded : (Set.range fun p : (compile positive prog).ComputationPath x => p.last.core).encard ≤
    (cores : ℕ∞)

variable {R : ℕ} {L : Type} {x : List Bool}
local notation "RC" => Cfg R Bool (CompState R L) x

/-- **Continuation label on a block outcome.** A normal block exit goes to the designated
label with its resulting frame; a halting verdict has no continuation. -/
def atLabel (q : L) : Exit (Frame R x) → Exit (L × Frame R x)
  | .error b => .error b
  | .ok s => .ok (q, s)

namespace ClockEnv

/-- **Machine clock units.** One boundary instruction costs no more than the reachable-core
bound plus the input's binary width plus three physical transitions. -/
def unit (C : ClockEnv R L x) := C.cores + x.length.size + 3

/-- **Execution to an outcome within a budget.** Starting from a machine configuration and
logical cursor, the number of transitions to the represented outcome is at most the supplied
number of clock units times the cost of one unit. -/
def Done (C : ClockEnv R L x) (start : RC × ℕ) (units : ℕ) (z : Exit (L × Frame R x)) : Prop :=
  ∃ k ≤ units * C.unit, AtExit C.positive C.prog z
    ((machineStep C.positive C.prog C.coins)^[k] start)

/-- **Increasing an instruction budget preserves a witnessed execution.** -/
theorem Done.mono {C : ClockEnv R L x} {start : RC × ℕ} {i j : ℕ} {z}
    (h : C.Done start i z) (hij : i ≤ j) : C.Done start j z := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k, hk.trans (Nat.mul_le_mul_right _ hij), e⟩

/-- **Two clock budgets add when the first segment normally reaches the second entry.** -/
theorem Done.thenDo {C : ClockEnv R L x} {start : RC × ℕ} {i j : ℕ} {q : L} {s : Frame R x} {z}
    (first : C.Done start i (.ok (q, s)))
    (cont : ∀ c, AtFrame C.positive C.prog q s c → C.Done (c, s.used) j z) :
    C.Done start (i + j) z := by
  let f := machineStep C.positive C.prog C.coins (x := x)
  obtain ⟨a, ha, ea⟩ := first
  let mid := f^[a] start
  change AtFrame C.positive C.prog q s mid.1 ∧ mid.2 = s.used at ea
  obtain ⟨b, hb, eb⟩ := cont _ ea.1
  refine ⟨b + a, by rw [Nat.add_mul]; omega, ?_⟩
  change AtExit _ _ _ (f^[b + a] start)
  rw [Function.iterate_add_apply]
  change AtExit _ _ _ (f^[b] mid)
  have ep : mid = (mid.1, s.used) := Prod.ext rfl ea.2
  rw [ep]
  exact eb

/-- **A represented register instruction costs at most one clock unit.** -/
theorem one (C : ClockEnv R L x) {q : L} {c : RC} {s : Frame R x} {z}
    (hs : AtFrame C.positive C.prog q s c) (h : tick C.coins s (C.prog.inst q) = some z) :
    C.Done (c, s.used) 1 z := by
  simpa only [Done, unit, Nat.one_mul] using timed_tick C.positive C.prog C.coins hs C.bounded h

/-- **A two-exit template selects the same continuation before and after relabeling.** -/
theorem select (C : ClockEnv R L x) {op : Op R} {q yes no : L} {c : RC} {s : Frame R x} {z}
    (hs : AtFrame C.positive C.prog q s c) (inst : C.prog.inst q = op yes no) (hu : UniformOp (@op))
    (h : tick C.coins s (op true false) = some z) :
    C.Done (c, s.used) 1 (renameExit (fun b : Bool => if b then yes else no) z) := by
  apply C.one hs
  rw [inst, hu, tick_relabel, h]; rfl

/-- **A rejecting instruction emits false and halts within one unit.** -/
theorem rejectAt (C : ClockEnv R L x) {q : L} {c : RC} {s : Frame R x}
    (hs : AtFrame C.positive C.prog q s c) (inst : C.prog.inst q = .reject) :
    C.Done (c, s.used) 1 (.error false) := by
  apply C.one hs
  rw [inst]; rfl

end ClockEnv
end Cslib.Complexity.USTCON.Machine
