/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.PostRange
import Mathlib.Tactic

/-! # Output refinement for every nonempty input and every logical stream

For every nonempty input and every logical bit stream, the full register program halts under
local loop fuel $2N+4$ with the bounded edge-list walk's verdict. Structural validity and the
distinguished label bounds are checked before the initial visit test or any coin sampling.
-/

public section

namespace Cslib.Complexity.USTCON.Machine

open Blocks Cslib.Complexity.BitstringSpan

private def tailBlocks := [copy 13 17, copy 14 18, clear 19, checkTarget, guardR (ltR 0 4),
  bump 6 45, clockedWalk, stop false]

private theorem parsed_stable {x : List Bool} {s : Frame 48 x} (h : Parsed s) : Stable s :=
  ⟨h.constants, h.length, h.count, h.vertices, h.edges, h.source, h.target⟩

private theorem whole_eval (r : ℕ → Bool) (F : ℕ) {x : List Bool} (s : Frame 48 x) :
    walkCode.eval r F s = thenExit (parsePrefix.eval r F s) fun u =>
      thenExit ((rangeGate 13 14 2).eval r F u) fun v =>
        thenExit ((rangeGate 15 16 1).eval r F v) fun w => (series tailBlocks).eval r F w := by
  let p := [measureInput, outerFields, validateEdges]
  let a := [compareSpans 13 14 9 10 (bump 2) (bump 2), guardR (eqR 35 1)]
  let b := [compareSpans 15 16 9 10 (bump 1) (bump 2), guardR (eqR 35 1)]
  change (series (p ++ (a ++ (b ++ tailBlocks)))).eval r F s = _
  have app (a b : List Block) : (series (a ++ b)).eval r F (x := x) =
      fun u => thenExit ((series a).eval r F u) ((series b).eval r F) :=
    funext (eval_series_append r (F := F) a b)
  rw [eval_series_append, app a (b ++ tailBlocks), app b tailBlocks]
  rfl

/-- **Output refinement of the edge-list register program.** For every nonempty input of length
$N$ and every infinite logical bit stream, evaluation with $2N+4$ guard tests per local loop
halts with exactly the bit of the bounded port walk on the required coin prefix. -/
theorem walkCode_correct {x : List Bool} (hx : x ≠ []) (r : ℕ → Bool) :
    walkCode.eval r (2 * x.length + 4) (startFrame x) =
      some (.error (runWalk x (fun i => r i))) := by
  let F := 2*x.length+4
  have hf : x.length + 3 ≤ F := by dsimp [F]; omega
  change walkCode.eval r F (startFrame x) = _
  rw [whole_eval]
  have parse := parsePrefix_spec hx r
  cases hw : wellFormed x with
  | false =>
    simp only [hw, Bool.false_eq_true, ite_false] at parse
    change parsePrefix.eval r F _ = _ at parse
    simp [parse, thenExit, runWalk, walkAnswer, hw]
  | true =>
    simp only [hw, ite_true] at parse
    obtain ⟨u, eu, h⟩ := parse
    change parsePrefix.eval r F _ = _ at eu
    rw [eu]
    have st := parsed_stable h
    have gateS := eval_rangeGate r st (sourceSpan x) (fits_sourceSpan x) 13 14 (by decide) st.src hf
    rw [stride_sourceSpan] at gateS
    cases hs : fieldLt x (sourceSpan x) (vertexCountSpan x) with
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at gateS
      simp [thenExit, gateS, runWalk, walkAnswer, slotSpan, hs]
    | true =>
      simp only [hs, ite_true] at gateS
      obtain ⟨v, ev, kv⟩ := gateS
      have sv := stable_cmp st kv
      have gateT := eval_rangeGate r sv (targetSpan x) (fits_targetSpan x) 15 16
        (by decide) sv.dst hf
      rw [stride_targetSpan] at gateT
      cases ht : fieldLt x (targetSpan x) (vertexCountSpan x) with
      | false =>
        simp only [ht, Bool.false_eq_true, ite_false] at gateT
        simp [thenExit, ev, gateT, runWalk, walkAnswer, slotSpan, ht]
      | true =>
        simp only [ht, ite_true] at gateT
        obtain ⟨w, ew, kw⟩ := gateT
        have res := eval_after_ranges r (stable_cmp sv kw) (kw.2.1.trans (kv.2.1.trans h.unused))
          ((kw.2.2 45 (by decide)).trans ((kv.2.2 45 (by decide)).trans h.six)) hw hs ht
        change (series tailBlocks).eval r F w = _ at res
        simp only [thenExit, ev, ew, res]

end Cslib.Complexity.USTCON.Machine
