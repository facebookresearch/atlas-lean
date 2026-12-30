/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.GuessRead
import Mathlib.Tactic

/-! # A single transition budget for every walker instruction

If a register instruction has an evaluator outcome at a reachable ready boundary, the tape
machine realizes it within $B+m+3$ transitions, for a reachable-core bound $B$ and register
width $m$. A guess consumes its $m$ logical bits; deterministic instructions preserve the
cursor.
-/

public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal

variable {R : ℕ} {L : Type} {x : List Bool}
local notation "RC" => Cfg R Bool (CompState R L) x

private theorem input_transfer (hR : 0 < R) (P : RegProg R L) (r : ℕ → Bool) {s : Frame R x}
    {q : L} {c : RC} {B : ℕ} (hs : AtFrame hR P q s c)
    (hc : (Set.range fun p : (compile hR P).ComputationPath x => p.last.core).encard ≤ (B : ℕ∞))
    (dst : L) (dir : SignType) (eq : compileDet hR P (.exec q) c.inputSymbol c.workTapeSymbols =
      ⟨dir, workStay, none, some (.exec dst)⟩) :
    ∃ t ≤ B, AtExit hR P (.ok (dst, {s with pos := moveInputPos s.pos dir}))
      ((machineStep hR P r)^[t] (c, s.used)) := by
  obtain ⟨a, ha, hr⟩ := hs.data
  have path := detPath_one (detStep_of_ne_guess hR P hs.state (by simp))
    (by simp [Cfg.Halted, hs.state]) hr.2
  rw [eq] at path
  apply lift_ready_phase hR P r (u := {s with pos := moveInputPos s.pos dir}) hs hc path rfl
    (by simp [Action.apply, hs.head]) rfl a ha
  exact ⟨fun i => by simp [Action.apply, workStay, (hr.1 i).1, (hr.1 i).2], by simp [hr.2]⟩

/-- **Costed execution of walker instructions.** From a ready frame, each instruction with an
outcome in the boundary evaluator reaches exactly that outcome, in at most $B+m+3$ actual
transitions, where $B$ bounds reachable cores and $m$ is the input's binary width. Only a
guess advances the logical cursor. -/
theorem timed_tick (hR : 0 < R) (P : RegProg R L) (r : ℕ → Bool) {s : Frame R x}
    {q : L} {c : RC} {B : ℕ} (hs : AtFrame hR P q s c)
    (hc : (Set.range fun p : (compile hR P).ComputationPath x => p.last.core).encard ≤ (B : ℕ∞))
    {z : Exit (L × Frame R x)} (hz : tick r s (P.inst q) = some z) :
    ∃ t ≤ B + x.length.size + 3, AtExit hR P z ((machineStep hR P r)^[t] (c, s.used)) := by
  have mono {z : Exit (L × Frame R x)}
      (h : ∃ t ≤ B, AtExit hR P z ((machineStep hR P r)^[t] (c, s.used))) :
      ∃ t ≤ B + x.length.size + 3, AtExit hR P z ((machineStep hR P r)^[t] (c, s.used)) := by
    obtain ⟨t, ht, e⟩ := h
    exact ⟨t, by omega, e⟩
  have arith (h : match P.inst q with
      | .zero .. | .inc .. | .copy .. | .eq .. | .lt .. => True | _ => False) :
      ∃ t ≤ B + x.length.size + 3, AtExit hR P z ((machineStep hR P r)^[t] (c, s.used)) := by
    obtain ⟨_, eq, reach⟩ := arithmetic_tick hR P r hs hc h
    obtain rfl := Option.some.inj (eq.symm.trans hz)
    exact mono reach
  cases hi : P.inst q
  case zero | inc | copy | eq | lt => exact arith (by simp [hi])
  all_goals simp only [hi, tick] at hz
  case accept =>
    obtain rfl := Option.some.inj hz
    obtain ⟨a, _, hr⟩ := hs.data
    exact ⟨1, by omega, by simp [AtExit, machineStep, streamStep, readsCoin, hs.state,
      Cslib.Turing.MultiTapeTM.stepWith, table, rawTable, compileDet, hi, boolHalt,
      Action.apply, hr.2, Cfg.Halted]⟩
  case reject =>
    obtain rfl := Option.some.inj hz
    obtain ⟨a, _, hr⟩ := hs.data
    exact ⟨1, by omega, by simp [AtExit, machineStep, streamStep, readsCoin, hs.state,
      Cslib.Turing.MultiTapeTM.stepWith, table, rawTable, compileDet, hi, boolHalt,
      Action.apply, hr.2, stayAct, Cfg.Halted]⟩
  case inMoveLeft next =>
    obtain rfl := Option.some.inj hz
    exact mono (input_transfer hR P r hs hc next .neg (by simp [compileDet, hi]))
  case inMoveRight next =>
    obtain rfl := Option.some.inj hz
    exact mono (input_transfer hR P r hs hc next .pos (by simp [compileDet, hi]))
  case inBranch nil lo hi' =>
    obtain rfl := Option.some.inj hz
    have sym : c.inputSymbol = inputTapeAt x s.pos.val := by
      rw [← inputTapeAt_eq_inputSymbol, hs.head]
    apply mono
    simpa only [moveInputPos_zero] using input_transfer hR P r hs hc _ 0 (by
      cases h : inputTapeAt x s.pos.val with
      | none => simp [compileDet, hi, sym, h, stayAct]
      | some b => cases b <;> simp [compileDet, hi, sym, h, stayAct])
  case guess i next =>
    obtain rfl := Option.some.inj hz
    obtain ⟨t, ht, e⟩ := guess_tick hR P r i hs hi hc
    exact ⟨t, by omega, e⟩
  case parseN => contradiction

end Cslib.Complexity.USTCON.Machine
