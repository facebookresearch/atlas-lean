/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.SeekPort
import Mathlib.Tactic

/-! # Simulation of one complete random walk step

From a represented slot on a well-formed input, one step reads an edge-list index from the
logical coin stream, applies the slot transition and tests the target. An unused index stays
put. A continuing step advances the cursor by exactly one register width and preserves all clock
registers.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan

/-- **One logical edge choice.** From a slot and a position in the random stream, read a full
binary port, advance the stream and apply the input-slot transition. Visiting the target
returns true; a verdict already reached is unchanged. -/
def logicalEdge (x : List Bool) (r : ℕ → Bool) : Exit (Slot × ℕ) → Exit (Slot × ℕ)
  | .error b => .error b
  | .ok (v, off) =>
    let a := binaryPort x.length.size (fun j => r (off + j))
    let w := nextSlot x v a.val
    if fieldEq x (slotSpan x w) (targetSpan x) then .error true else .ok (w, off + x.length.size)

/-- **Walk-boundary model.** The static layout is intact, the given slot is current, and
the cursor counts the logical bits consumed. -/
structure WalkRep {x : List Bool} (s : Frame 48 x) (w : Slot × ℕ) : Prop where
  /-- Stable input fields. -/
  stable : Stable s
  /-- Current label slot. -/
  cur : Current s w.1
  /-- Coin cursor. -/
  off : s.used = w.2

/-- **Agreement of a block with a walk outcome.** A halted outcome has exactly the named
verdict. A continuing outcome represents the slot and coin cursor, and preserves the
registers in the protected set. -/
def Agrees {x : List Bool} (s : Frame 48 x) (save : Finset Reg) (m : Exit (Slot × ℕ))
    (o : Option (Exit (Frame 48 x))) : Prop := match m with
  | .error b => o = some (.error b)
  | .ok w => ∃ u, o = some (.ok u) ∧ WalkRep u w ∧ ∀ i ∈ save, u.reg i = s.reg i

/-- **Implementation of a run of walk steps.** A block simulates $k$ successive logical
steps from each represented slot, preserving the specified counters on every normal exit.
Register 45 supplies the six-way factor used by the clock. -/
def Simulates {x : List Bool} (r : ℕ → Bool) (F : ℕ) (code : Block) (k : ℕ) (save : Finset Reg) :=
  ∀ (s : Frame 48 x) (w : Slot × ℕ), WalkRep s w → s.reg 45 = 6 →
    Agrees s save ((logicalEdge x r)^[k] (.ok w)) (code.eval r F s)

/-- **Clock registers protected by the edge step.** The step does not modify the ten clock
and constant registers numbered 36 through 45. -/
def clockRegs : Finset Reg := {36,37,38,39,40,41,42,43,44,45}

/-- **One sampled step agrees with the frozen walk.** An in-range port scans and exchanges
the indicated endpoints, an unused port does not move, and exactly one full word of fair
bits is consumed on a continuing step. The target is checked in both cases. -/
theorem sim_walkStep {x : List Bool} (r : ℕ → Bool) {F : ℕ} (hw : wellFormed x = true)
    (hf : x.length + 3 ≤ F) : Simulates (x := x) r F walkStep 1 clockRegs := by
  rintro s ⟨v, off⟩ ⟨st, rep, used⟩ _
  let m := x.length.size
  let J := (binaryPort m (fun i => r (off + i))).val
  let u : Frame 48 x := {s.put 5 J with used := off + m}
  have input (i : Reg) (h : i ≠ 5) : u.reg i = s.reg i := Frame.put_reg_ne _ h _
  have stable : Stable u := st.of_agree rfl fun i hi =>
    input i (fun e => (by decide : (5 : Reg) ∉ staticRegs) (e ▸ hi))
  have current : Current u v := rep.of_agree (input _ (by decide)) (input _ (by decide))
    (input _ (by decide))
  let w := nextSlot x v J
  let update := Code.branch (ltR 5 4) seekCross nop
  have stage : Returns r F u update (fun t => Preserves u t (seekTouched ∪ crossScratch) ∧
      Current t w) := by
    have port : u.reg 5 = J := by simp [u]
    by_cases h : J < edgeCount x
    · obtain ⟨t, e, keep, pos⟩ := eval_seekCross r u v hw stable current hf (port ▸ h)
      exact ⟨t, by simp [update, Code.eval, ltR, tick, port, stable.count, h, thenExit, e],
        keep, by simpa only [w, port] using pos⟩
    · have eq : w = v := by simp [w, nextSlot, h]
      refine ⟨u, ?_, ⟨rfl, rfl, fun _ _ => rfl⟩, eq ▸ current⟩
      simp only [update, Code.eval, ltR, tick, port, stable.count, h, ite_false, thenExit,
        Bool.false_eq_true, eval_nop]
  obtain ⟨t, et, keep, pos⟩ := stage
  have static : Stable t := stable.of_agree keep.1 fun i hi => keep.2.2 i
    ((by decide : Disjoint staticRegs (seekTouched ∪ crossScratch)).notMem_of_mem_left_finset hi)
  have test := eval_checkTarget r t w pos static hf
  have guessEq : (guess 5).eval r F s = some (.ok u) := by
    simp [guess, Code.eval, tick, thenExit, used, u, J, m]
  have ew : walkStep.eval r F s = checkTarget.eval r F t := by
    change (Code.seq (guess 5) (.seq update checkTarget)).eval r F s = _
    simp only [Code.eval_seq, guessEq, thenExit, et]
  change Agrees s clockRegs (if fieldEq x (slotSpan x w) (targetSpan x) then .error true
    else .ok (w, off+m)) (walkStep.eval r F s)
  rw [ew]
  cases hit : fieldEq x (slotSpan x w) (targetSpan x) with
  | true => simpa only [hit, ite_true, Agrees] using test
  | false =>
    simp only [hit, Bool.false_eq_true, ite_false] at test
    obtain ⟨z, ez, kz⟩ := test
    refine ⟨z, ez, ⟨stable_cmp static kz, current_cmp pos kz, kz.2.1.trans keep.2.1⟩,
      fun i hi => ?_⟩
    have disj : Disjoint clockRegs (seekTouched ∪ crossScratch) := by decide
    have hk := disj.notMem_of_mem_left_finset hi
    have hc := (by decide : Disjoint clockRegs cmpScratch).notMem_of_mem_left_finset hi
    exact (kz.2.2 i hc).trans ((keep.2.2 i hk).trans
      (input i (fun e => (by decide : (5 : Reg) ∉ clockRegs) (e ▸ hi))))

end Cslib.Complexity.USTCON.Machine.Blocks
