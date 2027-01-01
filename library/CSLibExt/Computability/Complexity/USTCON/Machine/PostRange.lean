/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.WalkEntry
import Mathlib.Tactic

/-! # Finishing the validated walk, including the zero-edge cases

After validation and successful range checks with a fresh coin cursor, the machine accepts an
initial visit before testing whether the edge list is empty. Distinct labels and an empty list
reject without sampling; otherwise the clock produces the bounded walk's verdict.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan MetaMathlibExt.BitstringEncoding

private def finalBlocks := [guardR (ltR 0 4), bump 6 45, clockedWalk, stop false]

private theorem missed_empty {x : List Bool} (h : edgeCount x = 0)
    (ne : fieldEq x (sourceSpan x) (targetSpan x) = false) (r : ℕ → Bool) :
    runWalk x (fun i => r i) = false := by
  have miss (n : ℕ) (w : Fin n → Fin x.length.size → Bool) : slotHits x .source n w = false := by
    induction n with
    | zero => exact ne
    | succ n ih => simp [slotHits, nextSlot, h, slotSpan, ne, ih]
  simp [runWalk, walkAnswer, miss]

private theorem matched_initial {x : List Bool} (hw : wellFormed x = true)
    (hs : fieldLt x (sourceSpan x) (vertexCountSpan x) = true)
    (ht : fieldLt x (targetSpan x) (vertexCountSpan x) = true)
    (eq : fieldEq x (sourceSpan x) (targetSpan x) = true) (r : ℕ → Bool) :
    runWalk x (fun i => r i) = true := by
  have hit (n : ℕ) (w : Fin n → Fin x.length.size → Bool) : slotHits x .source n w = true := by
    cases n <;> simp [slotHits, slotSpan, eq]
  simp [runWalk, walkAnswer, slotSpan, hw, hs, ht, hit]

private theorem after_miss {x : List Bool} (r : ℕ → Bool) {s : Frame 48 x}
    (rep : WalkRep s (.source, 0)) (zero : s.reg 45 = 0) (hw : wellFormed x = true)
    (hs : fieldLt x (sourceSpan x) (vertexCountSpan x) = true)
    (ht : fieldLt x (targetSpan x) (vertexCountSpan x) = true)
    (ne : fieldEq x (sourceSpan x) (targetSpan x) = false) :
    (series finalBlocks).eval r (2 * x.length + 4) s =
      some (.error (runWalk x (fun i => r i))) := by
  let F := 2*x.length+4
  change (series ([guardR (ltR 0 4), bump 6 45] ++ [clockedWalk, stop false])).eval r F s = _
  rw [eval_series_append]
  have gate := eval_guard_bit r F s (ltR 0 4) (decide (0 < edgeCount x)) (by
    simp [tick, ltR, rep.stable.cs.2.1, rep.stable.count])
  by_cases has : 0 < edgeCount x
  · have cap := (six_le_input_of_edges hw has).trans_lt (Nat.lt_size_self _)
    let u := s.put 45 6
    have static : Stable u := rep.stable.of_agree rfl (fun i hi => Frame.put_reg_ne s
      (a := 45) (b := i) (fun e => (by decide : (45 : Reg) ∉ staticRegs) (e ▸ hi)) _)
    have ru : WalkRep u (.source, 0) := ⟨static, rep.cur.of_agree (Frame.put_reg_ne _ (by decide) _)
      (Frame.put_reg_ne _ (by decide) _) (Frame.put_reg_ne _ (by decide) _), rep.off⟩
    have done := eval_clock_verdict r ru hw hs ht ne has (Frame.put_reg ..)
    have bu : (bump 6 45).eval r F s = some (.ok u) := by
      simpa [u, zero] using eval_bump r F s 45 6 (by simpa [zero] using cap)
    change (series [clockedWalk, stop false]).eval r F u = _ at done
    simp only [show series [guardR (ltR 0 4), bump 6 45] = Code.seq (guardR (ltR 0 4)) (bump 6 45)
      from rfl, Code.eval_seq, gate, has, decide_true, ite_true, thenExit, bu, done]
  · have he : edgeCount x = 0 := by omega
    simp only [series, Code.eval_seq, gate, has, decide_false, Bool.false_eq_true, ite_false,
      thenExit, missed_empty he ne]

/-- **Verdict after the range tests.** On a well-formed input with both distinguished labels
in range and a fresh logical stream, initialize the current slot at the source and carry the
walk to its final verdict. A visit at time zero takes precedence over an empty edge list. -/
theorem eval_after_ranges {x : List Bool} (r : ℕ → Bool) {s : Frame 48 x} (st : Stable s)
    (off : s.used = 0) (zero : s.reg 45 = 0) (hw : wellFormed x = true)
    (hs : fieldLt x (sourceSpan x) (vertexCountSpan x) = true)
    (ht : fieldLt x (targetSpan x) (vertexCountSpan x) = true) :
    (series [copy 13 17, copy 14 18, clear 19, checkTarget, guardR (ltR 0 4), bump 6 45,
      clockedWalk, stop false]).eval r (2 * x.length + 4) s =
        some (.error (runWalk x (fun i => r i))) := by
  let F := 2*x.length+4
  obtain ⟨u, e, stable, cur, unused, co⟩ := eval_beginSource r F st
  change (series ([copy 13 17, copy 14 18, clear 19] ++ [checkTarget] ++
    finalBlocks)).eval r F s = _
  rw [eval_series_append, eval_series_append]
  change beginSource.eval r F s = _ at e
  rw [show series [copy 13 17, copy 14 18, clear 19] = beginSource from rfl, e]
  have tv := eval_checkTarget r (F := F) u .source cur stable (by dsimp [F]; omega)
  change (if fieldEq x (sourceSpan x) (targetSpan x) then _ else _) at tv
  cases hit : fieldEq x (sourceSpan x) (targetSpan x) with
  | true =>
    simp only [hit, ite_true] at tv
    simp only [series, thenExit, tv, matched_initial hw hs ht hit]
  | false =>
    simp only [hit, Bool.false_eq_true, ite_false] at tv
    obtain ⟨t, test, keep⟩ := tv
    have done := after_miss r ⟨stable_cmp stable keep, current_cmp cur keep,
      keep.2.1.trans (unused.trans off)⟩ ((keep.2.2 45 (by decide)).trans (co.trans zero))
      hw hs ht hit
    change (series finalBlocks).eval r F t = _ at done
    simp only [series, thenExit, test, done]

end Cslib.Complexity.USTCON.Machine.Blocks
