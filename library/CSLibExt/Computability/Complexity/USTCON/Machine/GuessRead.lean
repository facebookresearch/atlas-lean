/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.InstructionBoundary
import Mathlib.Tactic

/-! # Filling a port register from a logical coin word

The work head advances one cell for each bit actually written. The cell at index $j$ receives
bit $j$ of the port, least significant first; the blank after the register consumes no bit.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal

variable {R : ℕ} {L : Type} {x : List Bool}
local notation "RC" => Cfg R Bool (CompState R L) x

/-- **Bits of a binary port.** The bit at any position below the word width in the interpreted
port index is exactly the supplied bit at that position. -/
theorem binaryPort_bit {m : ℕ} (w : Fin m → Bool) (j : Fin m) :
    (binaryPort m w).val.testBit j.val = w j := by
  have h := congrFun ((binaryPort m).symm_apply_apply w) j
  change finTwoEquiv ((finFunctionFinEquiv.symm (binaryPort m w)) j) = w j at h
  rw [← h, Nat.testBit_eq_decide_div_mod_eq]
  rfl

/-- **Partially filled guess register.** The low $j$ cells on tape $i$ contain the low $j$
bits of $v$, and its head is at $j$. Its higher cells and all other tapes keep their contents
from the entry configuration. Control remains in the guess scan. -/
def filling (c : RC) (i : Fin R) (next : L) (v j : ℕ) : RC :=
  { c with
    state := some (.guessRun i next)
    workTapePos := Function.update c.workTapePos i (j : ℤ)
    workTapes := Function.update c.workTapes i (fun z => if 0 ≤ z ∧ z < (j : ℤ) then
      some (v.testBit z.toNat) else c.workTapes i z) }

private theorem write_fill (c : RC) (i : Fin R) (next : L) (v j : ℕ) :
    (Action.mk 0 (workOne i (some (some (v.testBit j)), .pos)) none
      (some (.guessRun i next))).apply (filling c i next v j) = filling c i next v (j + 1) := by
  apply Cfg.ext <;> try rfl
  · simp [Action.apply, filling]
  · funext a z
    by_cases h : a = i
    · subst a
      simp only [Action.apply, filling, workOne, Function.update_self]
      by_cases hz : z = (j : ℤ)
      · subst z; simp
      · rw [Function.update_of_ne hz]
        have eq : (0 ≤ z ∧ z < (j : ℤ)) ↔ (0 ≤ z ∧ z < ((j + 1 : ℕ) : ℤ)) := by omega
        simp only [eq]
    · simp [Action.apply, filling, workOne, workStay, Function.update_of_ne h]
  · funext a
    by_cases h : a = i
    · subst a; simp [Action.apply, filling, workOne]
    · simp [Action.apply, filling, workOne, workStay, Function.update_of_ne h]
  · simp [Action.apply, filling]

private theorem filling_read (c : RC) (i : Fin R) (next : L) (v j : ℕ) :
    (filling c i next v j).workTapeSymbols i = c.workTapes i j := by
  simp [filling, Cfg.workTapeSymbols]

private theorem filling_zero {c : RC} {i : Fin R} (next : L) (v : ℕ) (hp : c.workTapePos i = 0) :
    filling c i next v 0 = {c with state := some (.guessRun i next)} := by
  apply Cfg.ext <;> try rfl
  · funext a z
    by_cases h : a = i
    · subst a; simp [filling]
    · simp [filling, Function.update_of_ne h]
  · funext a
    by_cases h : a = i
    · subst a; simp [filling, hp]
    · simp [filling, Function.update_of_ne h]

/-- **Exact logical cost of filling a register prefix.** Starting on the first bit cell of
a ready tape in the guess-scan state, $j$ transitions fill its first $j$ cells and consume
precisely $j$ logical coins. This holds for every prefix up to the full register width. -/
theorem fill_prefix (hR : 0 < R) (P : RegProg R L) (c : RC) (i : Fin R) (next : L)
    (a : Fin R → Fin (2 ^ x.length.size)) (hr : ReadyCfg a c) (r : ℕ → Bool) (off j : ℕ)
    (hj : j ≤ x.length.size) :
    let v := (binaryPort x.length.size (fun k => r (off + k))).val
    (machineStep hR P r)^[j] ({c with state := some (.guessRun i next)}, off) =
      (filling c i next v j, off + j) := by
  let v := (binaryPort x.length.size (fun k => r (off + k))).val
  change _ = (filling c i next v j, _)
  induction j with
  | zero => simp [filling_zero next v (hr.1 i).2]
  | succ j ih =>
    have lt : j < x.length.size := by omega
    rw [Function.iterate_succ_apply', ih lt.le]
    have sym : (filling c i next v j).workTapeSymbols i = some ((a i).val.testBit j) := by
      rw [filling_read, (hr.1 i).1]
      simp [lt]
    have rd : readsCoin (filling c i next v j) = true := by
      change (Cfg.workTapeSymbols (filling c i next v j) i).isSome = true
      rw [sym]; rfl
    have hb : v.testBit j = r (off + j) := binaryPort_bit (fun k => r (off + k)) ⟨j, lt⟩
    simp only [machineStep, streamStep, rd, ite_true]
    apply Prod.ext
    · change Cslib.Turing.MultiTapeTM.stepWith (table hR P (r (off + j)))
        (filling c i next v j) = filling c i next v (j + 1)
      rw [Cslib.Turing.MultiTapeTM.stepWith]
      change (boolHalt (rawTable hR P (r (off + j)) (.guessRun i next) _ _)).apply _ = _
      simp only [rawTable, sym, Option.isSome_some, ite_true, boolHalt, Option.isNone_some,
        Bool.false_eq_true, ite_false, ← hb]
      exact write_fill c i next v j
    · simp [Nat.add_assoc]

private theorem after_raw {hR : 0 < R} {P : RegProg R L} {c d : RC} (ha : Accessible hR P c)
    (b : Bool) (h : Cslib.Turing.MultiTapeTM.stepWith (rawTable hR P b) c = d) :
    Accessible hR P d := by
  obtain ⟨path, e⟩ := ha
  have hs := e ▸ raw_step hR P b path.last
  let path' := path.toRunPath.snoc d (e ▸ h ▸ hs)
  exact ⟨⟨path', by simp [path', path.head_eq]⟩, by simp [path']⟩

/-- **Timed simulation of a whole guess instruction.** From a ready register boundary the
machine reaches the next label with precisely the selected port stored, consuming exactly
the binary width $m$ of the input length. The entry and scan take $m+2$ transitions up to
the rewind; the deterministic rewind costs at most the reachable-core bound. -/
theorem guess_tick (hR : 0 < R) (P : RegProg R L) (r : ℕ → Bool) {q next : L} (i : Fin R)
    {s : Frame R x} {c : RC} {B : ℕ} (hs : AtFrame hR P q s c) (hi : P.inst q = .guess i next)
    (hc : (Set.range fun p : (compile hR P).ComputationPath x => p.last.core).encard ≤ (B : ℕ∞)) :
    let m := x.length.size
    let v := binaryPort m (fun j => r (s.used + j))
    ∃ t ≤ B + m + 2, AtExit hR P (.ok (next, {s.put i v.val with used := s.used + m}))
      ((machineStep hR P r)^[t] (c, s.used)) := by
  let m := x.length.size
  let v := binaryPort m (fun j => r (s.used + j))
  let f := machineStep hR P (x := x) r
  let c₀ := {c with state := some (CompState.guessRun i next)}
  let st (j : ℕ) := filling c i next v.val j
  obtain ⟨a, hval, hr⟩ := hs.data
  have init : Cslib.Turing.MultiTapeTM.stepWith (rawTable hR P false) c = c₀ := by
    simp [Cslib.Turing.MultiTapeTM.stepWith, hs.state, rawTable, compileDet, hi, stayAct,
      Action.apply, workStay, c₀]
  have first : f (c, s.used) = (c₀, s.used) := by
    simp [f, machineStep, streamStep, readsCoin, hs.state, Cslib.Turing.MultiTapeTM.stepWith,
      table, boolHalt, rawTable, compileDet, hi, stayAct, Action.apply, workStay, c₀]
  have pre : f^[1 + m] (c, s.used) = (st m, s.used + m) := by
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, first]
    exact fill_prefix hR P c i next a hr r s.used m le_rfl
  have reachable (j : ℕ) (hj : j ≤ m) : Accessible hR P (st j) := by
    induction j with
    | zero =>
      simpa [st, filling_zero next v.val (hr.1 i).2, c₀] using after_raw hs.accessible false init
    | succ j ih =>
      have lt : j < x.length.size := by omega
      have sym : (st j).workTapeSymbols i = some ((a i).val.testBit j) := by
        rw [show (st j).workTapeSymbols i = _ from filling_read c i next v.val j, (hr.1 i).1]
        simp [lt]
      apply after_raw (ih lt.le) (v.val.testBit j)
      simp only [Cslib.Turing.MultiTapeTM.stepWith, show (st j).state = _ from rfl
        (a := some (CompState.guessRun i next)), rawTable, sym, Option.isSome_some, ite_true]
      exact write_fill c i next v.val j
  let full := st m
  let back : Action R Bool (CompState R L) := ⟨0, workOne i (none, .neg), none, some (.rew1 i next)⟩
  let d := back.apply full
  have hq : full.state = some (.guessRun i next) := rfl
  have hblank : full.workTapeSymbols i = none := by
    rw [show full.workTapeSymbols i = _ from filling_read c i next v.val m, (hr.1 i).1]
    simp [m]
  have rawBack : Cslib.Turing.MultiTapeTM.stepWith (rawTable hR P false) full = d := by
    simp [Cslib.Turing.MultiTapeTM.stepWith, hq, rawTable, hblank, d, back]
  have slide : f (full, s.used + m) = (d, s.used + m) := by
    simp [f, machineStep, streamStep, readsCoin, hq, hblank, Cslib.Turing.MultiTapeTM.stepWith,
      table, rawTable, boolHalt, d, back]
  let a' := Function.update a i v
  have tape (k : Fin R) : TapeHolds m (a' k) (full.workTapes k) := by
    intro z
    by_cases h : k = i
    · subst k
      change (Function.update c.workTapes i _ i) z = _
      rw [Function.update_self]
      by_cases hz : 0 ≤ z ∧ z < (m : ℤ)
      · simp [a', hz]
      · simp [hz, (hr.1 i).1 z, m] at *
    · simpa only [full, st, filling, a', Function.update_of_ne h] using (hr.1 k).1 z
  have afterTape (k : Fin R) : TapeHolds m (a' k) (d.workTapes k) := by
    simpa only [d, back, Action.apply, workOne_fst_none] using tape k
  have pos : d.workTapePos i = (m : ℤ) - 1 := by
    simp [d, back, Action.apply, full, st, filling, workOne]; omega
  have others (k : Fin R) (h : k ≠ i) : d.workTapePos k = 0 := by
    simp [d, back, Action.apply, full, st, filling, workOne, workStay, Function.update_of_ne h,
      (hr.1 k).2]
  have ho : d.output = [] := by simpa [d, back, Action.apply, full, st, filling] using hr.2
  obtain ⟨k, endCfg, _, path, eq, hp, ready⟩ := detPath_rew1 hR P i next a' m le_rfl d rfl ho
    afterTape pos others
  have hd := after_raw (reachable m le_rfl) false rawBack
  have hn : ¬ endCfg.Halted := by simp [Cfg.Halted, eq]
  obtain ⟨j, hj, rewind⟩ := forced_phase_bound hR P hd path hn ready.2 hc
  refine ⟨j + (1 + (1 + m)), by omega, ?_⟩
  change AtExit hR P _ (f^[j + (1 + (1 + m))] (c, s.used))
  rw [Function.iterate_add_apply, Function.iterate_add_apply, pre, Function.iterate_one, slide,
    rewind r (s.used + m)]
  refine ⟨⟨hd.after_forced hR P path hn ready.2, eq, ?_, a', ?_, ready⟩, rfl⟩
  · change endCfg.inputPos = s.pos
    simpa [d, back, Action.apply, full, st, filling, hs.head] using hp
  · intro k
    by_cases h : k = i <;> simp [a', Frame.put, h, Function.update_of_ne, hval, v, m]

end Cslib.Complexity.USTCON.Machine
