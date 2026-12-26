/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.SpeculativeNoninterference.MuASM
import Mathlib.Data.Set.Finite.Basic

/-! Single steps and complete runs of μASM programs. -/

namespace Cslib.Security.MuASM.Tests

private def single (i : Instr ℕ) (ok : ∀ x, i ≠ .beqz x (some 1) := by simp) :
    Program ℕ where
  lookup | 0 => some i | _ => none
  finite := by
    apply (Set.finite_singleton 0).subset
    rintro (_ | n) h
    · exact Set.mem_singleton 0
    · exact (h rfl).elim
  entry := by simp
  branch := by
    rintro (_ | n) x
    · exact fun h => ok x (Option.some.inj h)
    · exact nofun

private def start : Config ℕ := ⟨fun n => some (n + 10), id, some 0⟩

example : (single .skip).step? start = some (none, { start with pc := some 1 }) := rfl

-- Read the old counter and ordinary register, not their updated values.
private def rhs : Expr ℕ :=
  .binary (fun u v => u.bind fun a => v.map (a + ·)) (.reg (.data 2))
    (.unary (Option.map Nat.succ) (.reg .pc))

example : ((single (.assign (.data 2) rhs)).step? start).map
    (fun (o, s) => (o, s.regs 2, s.regs 4, s.pc)) = some (none, 3, 4, some 1) := by
  simp [single, Program.step?, start, rhs, Expr.eval, Config.read]

example : ((single (.condAssign (.data 2) (.reg .pc) (.lit (some 8)))).step? start).map
    (fun (o, s) => (o, s.regs 2, s.pc)) = some (none, 8, some 1) := by
  simp [single, Program.step?, start, Expr.eval, Config.read]

example : (single (.condAssign (.data 2) (.lit (some 1)) (.lit none))).step? start =
    some (none, { start with pc := some 1 }) := rfl

example : ((single (.load (.data 2) (.reg (.data 2)))).step? start).map
    (fun (o, s) => (o, s.regs 2, s.pc)) = some (some (.load 2), 12, some 1) := by
  simp [single, Program.step?, start, Expr.eval, Config.read]

-- No destination writes to pc, even if the conditional write would have been skipped.
example : (single (.assign .pc rhs)).step? start = none := rfl
example : (single (.condAssign .pc (.lit (some 1)) rhs)).step? start = none := rfl
example : (single (.load .pc rhs)).step? start = none := rfl

-- Addresses and ordinary registers must be natural numbers.
example : (single (.store .pc (.lit none))).step? start = none := rfl
example : (single (.load (.data 1) (.lit none))).step? start = none := rfl
example : (single (.load (.data 1) rhs)).step? { start with mem := fun _ => none } = none := rfl
example : (single (.assign (.data 1) (.lit none))).step? start = none := rfl

-- The counter, unlike a data register, may receive bottom directly and visibly.
example : (single (.beqz (.data 0) none)).lts.Tr start (some (.pc none))
    { start with pc := none } := rfl
example : (single (.jmp (.reg (.data 7)))).lts.Tr start (some (.pc (some 7)))
    { start with pc := some 7 } := rfl
example : (single (.jmp (.lit none))).lts.Tr start (some (.pc none))
    { start with pc := none } := rfl

-- Store the old pc, cross a barrier, fall through a branch and reach a missing label.
private def demo : Program ℕ where
  lookup
    | 0 => some (.store .pc (.lit (some 4)))
    | 1 => some .spbarr
    | 2 => some (.beqz .pc none)
    | _ => none
  finite := by
    apply (((Set.finite_singleton 2).insert 1).insert 0).subset
    rintro (_ | _ | _ | n) h
    · simp
    · simp
    · simp
    · exact (h rfl).elim
  entry := by simp
  branch := by rintro (_ | _ | _ | n) x <;> simp

private theorem demo_run (m : ℕ → Value) (a : ℕ → ℕ) :
    (⟨m, a, some 0⟩, [.store 4, .pc (some 3)], ⟨Function.update m 4 (some 0), a, none⟩) ∈
      demo.runs := by
  let m' := Function.update m 4 (some 0)
  refine ⟨rfl, rfl, [some (.store 4), none, some (.pc (some 3)), none], ?_, rfl⟩
  refine .stepL (s2 := ⟨m', a, some 1⟩) (by rfl) ?_
  refine .stepL (s2 := ⟨m', a, some 2⟩) (by rfl) ?_
  refine .stepL (s2 := ⟨m', a, some 3⟩) (by rfl) ?_
  exact .stepL (s2 := ⟨m', a, none⟩) (by rfl) .refl

private theorem demo_terminates : demo.Terminates := by
  rintro ⟨m, a, pc⟩ h
  change pc = some 0 at h
  subst pc
  exact ⟨_, _, demo_run m a⟩

example : demo.trace demo_terminates start rfl = [.store 4, .pc (some 3)] := by
  apply (demo.trace_eq_iff demo_terminates start rfl _).mpr
  exact ⟨_, demo_run start.mem start.regs⟩

example (p : Program ℕ) : p.step? { start with pc := none } = none := rfl

end Cslib.Security.MuASM.Tests
