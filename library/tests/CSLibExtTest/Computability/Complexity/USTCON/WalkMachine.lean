/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.USTCON.Machine.CoinSchedule
meta import CSLibExt.Computability.Complexity.USTCON.Machine.CoinSchedule
import CSLibExt.Computability.Machines.Turing.MultiTape.Code
meta import CSLibExt.Computability.Machines.Turing.MultiTape.Code
import MathlibExt.Computability.BinaryNatEncoding
meta import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Tactic

/-! # Executing the walk's actual local transitions on finite tape snapshots

Finite tape snapshots implement the compiled walk table on concrete inputs. A simulation lemma
relates every reported snapshot verdict and transition count to the actual coin-selected run;
the tests cover malformed inputs, immediate visits and selection of a nonzero port.
-/

namespace Cslib.Complexity.USTCON.Tests

open _root_.Turing Machine Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding

private abbrev Tape := Cslib.Turing.MultiTapeTM.Code.Tape

private structure Snapshot (k : ℕ) (Q : Type) (x : List Bool) where
  state : Option Q
  inputPos : Fin (x.length + 2)
  tapes : Vector (ℤ × Tape) k
  output : List Bool

variable {k : ℕ} {Q : Type} {x : List Bool}

private def Snapshot.cfg (e : Snapshot k Q x) : Cfg k Bool Q x where
  state := e.state
  inputPos := e.inputPos
  workTapePos i := e.tapes[i.val].1
  workTapes i z := e.tapes[i.val].2.cell (z - e.tapes[i.val].1)
  output := e.output

private def moveNumber : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

private theorem decode_moveNumber (a : SignType) :
    Cslib.Turing.MultiTapeTM.decodeMove (moveNumber a) = a := by cases a <;> rfl

private def nextTape (a : Option (Option Bool) × SignType) (p : ℤ × Tape) : ℤ × Tape :=
  (p.1 + a.2, (p.2.write a.1).move (moveNumber a.2))

private theorem next_cell (a : Option (Option Bool) × SignType) (p : ℤ × Tape) (z : ℤ) :
    (nextTape a p).2.cell (z - (nextTape a p).1) = match a.1 with
      | none => p.2.cell (z - p.1)
      | some s => Function.update (fun j => p.2.cell (j - p.1)) p.1 s z := by
  simp only [nextTape, Cslib.Turing.MultiTapeTM.Code.Tape.cell_move, decode_moveNumber,
    Cslib.Turing.MultiTapeTM.Code.Tape.cell_write]
  have d : z - (p.1 + (a.2 : ℤ)) + (a.2 : ℤ) = z - p.1 := by omega
  rw [d]
  cases a.1 <;> simp [Function.update_apply, sub_eq_zero]

private def Snapshot.apply (a : Action k Bool Q) (e : Snapshot k Q x) : Snapshot k Q x :=
  ⟨a.state, moveInputPos e.inputPos a.inputTape,
    Vector.ofFn (fun i => nextTape (a.workTapes i) e.tapes[i.val]), e.output ++ a.output.toList⟩

private theorem cfg_apply (a : Action k Bool Q) (e : Snapshot k Q x) :
    (e.apply a).cfg = a.apply e.cfg := by
  apply Cfg.ext <;> try rfl
  · funext i z
    simp only [Snapshot.cfg, Snapshot.apply, Vector.getElem_ofFn, next_cell, Action.apply_workTapes]
    cases hw : (a.workTapes i).1 <;> rfl
  · funext i
    simp [Snapshot.apply, Snapshot.cfg, nextTape, Action.apply]

private abbrev Table (k : ℕ) (Q : Type) :=
  Bool → Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q

private def Snapshot.step (δ : Table k Q) (b : Bool) (e : Snapshot k Q x) : Snapshot k Q x :=
  match e.state with
  | none => e
  | some q => e.apply (δ b q e.cfg.inputSymbol (fun i => e.tapes[i.val].2.read))

private theorem cfg_step (δ : Table k Q) (b : Bool) (e : Snapshot k Q x) :
    (e.step δ b).cfg = Cslib.Turing.MultiTapeTM.stepWith (δ b) e.cfg := by
  have read_eq : (fun i : Fin k => e.tapes[i.val].2.read) = e.cfg.workTapeSymbols := by
    funext i
    simp [Snapshot.cfg, Cfg.workTapeSymbols, Cslib.Turing.MultiTapeTM.Code.Tape.read_eq_cell_zero]
  cases h : e.state with
  | none => simp only [Cslib.Turing.MultiTapeTM.stepWith, show e.cfg.state = none from h,
      Snapshot.step, h]
  | some q => simp only [Cslib.Turing.MultiTapeTM.stepWith, show e.cfg.state = some q from h,
      Snapshot.step, h, read_eq, cfg_apply]

private def start (q : Q) (x : List Bool) : Snapshot k Q x := ⟨some q, 1,
  Vector.replicate k (0, [], []), []⟩

private theorem cfg_start (q : Q) (x : List Bool) : (start (k := k) q x).cfg = Cfg.init q x := by
  apply Cfg.ext <;> try rfl
  · funext i z
    simp only [Snapshot.cfg, start, Vector.getElem_replicate, sub_zero, Cfg.init]
    cases z <;> rfl
  · funext i
    simp [start, Snapshot.cfg, Cfg.init]

-- Return a halting time and verdict, not the fuel as a claimed running time.
private def trace (δ : Table k Q) (coins : ℕ → Bool) :
    ℕ → ℕ → Snapshot k Q x → Option (ℕ × List Bool)
  | 0, t, e => if e.state.isNone then some (t, e.output) else none
  | fuel + 1, t, e => if e.state.isNone then some (t, e.output)
      else trace δ coins fuel (t + 1) (e.step δ (coins t))

private theorem trace_sound (q : Q) (δ : Table k Q) (coins : ℕ → Bool) (fuel t j : ℕ)
    (e : Snapshot k Q x) (out : List Bool) (he : e.cfg = coinRun q δ x coins t)
    (h : trace δ coins fuel t e = some (j, out)) :
    (coinRun q δ x coins j).Halted ∧ (coinRun q δ x coins j).output = out := by
  induction fuel generalizing t e with
  | zero =>
    unfold trace at h
    split at h
    · rename_i hh
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← he]
      exact ⟨Option.isNone_iff_eq_none.mp hh, rfl⟩
    · contradiction
  | succ fuel ih =>
    unfold trace at h
    split at h
    · rename_i hh
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← he]
      exact ⟨Option.isNone_iff_eq_none.mp hh, rfl⟩
    · exact ih _ _ ((cfg_step _ _ _).trans (congrArg _ he)) h

private def sample (x : List Bool) (fuel : ℕ) : Option (ℕ × List Bool) :=
  trace walkTable (fun _ => false) fuel 0 (start .initScan x)

private def encoded (n : ℕ) (E : List (ℕ × ℕ)) (s t : ℕ) := bitEncode (n, E, s, t)

-- Run microsteps of the compiled 48-tape table. Short inputs include a malformed frame,
-- an immediate visit, and a visit that requires taking the only edge backwards.
#guard (sample [] 2).map Prod.snd == some [false]
#guard (sample [true] 500).map Prod.snd == some [false]
#guard (sample (encoded 1 [] 0 0) 2500).map Prod.snd == some [true]
#guard (sample (encoded 2 [(1, 0)] 0 1) 25000).map Prod.snd == some [true]
#guard (sample (encoded 2 [] 0 1) 12000).map Prod.snd == some [false]
#guard (sample (encoded 2 [] 2 2) 12000).map Prod.snd == some [false]
#guard (sample (encoded 2 [(0, 1)] 2 1) 12000).map Prod.snd == some [false]
#guard (sample (delimit (bitEncode (3 : ℕ)) ++ delimit [] ++
  delimit [false] ++ [false, true]) 6000).map Prod.snd == some [true]

-- Locate the first requested bit, then replay with that single physical bit set. This must
-- take port one (not the self-loop at port zero) to visit the target.
private def firstGuess {x : List Bool} : ℕ → ℕ → Snapshot 48 WalkState x → Option ℕ
  | 0, _, _ => none
  | fuel + 1, t, e => if readsCoin e.cfg then some t else
      if e.state.isNone then none else firstGuess fuel (t + 1) (e.step walkTable false)

private def secondPort : Option (ℕ × List Bool) := do
  let x := encoded 3 [(0, 0), (2, 0)] 0 2
  let ini := start .initScan x
  let t ← firstGuess 75000 0 ini
  trace walkTable (fun i => i == t) 90000 0 ini

#guard secondPort.map Prod.snd == some [true]

example {w : List Bool} {fuel t : ℕ} {out : List Bool} (h : sample w fuel = some (t, out)) :
    let c := coinRun .initScan walkTable w (fun _ => false) t
    c.Halted ∧ c.output = out := trace_sound _ _ _ _ 0 _ _ _ (cfg_start _ _) h

end Cslib.Complexity.USTCON.Tests
