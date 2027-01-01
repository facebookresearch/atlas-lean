/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.OuterLayout
import Mathlib.Tactic

/-! # Parsing one edge and advancing the edge-list cursor

Given the scanner constants and the remaining edge-list span, $N+2$ local guard tests suffice to
read the next framed pair. A malformed frame rejects; success returns both endpoint spans and
advances the edge cursor without consuming a coin.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan

variable {x : List Bool}

/-- **Validity of an edge frame.** The remaining edge list must have an initial frame, and
its payload must begin with another frame for the first endpoint. The second endpoint is the
remaining payload and need not itself contain a delimiter. -/
def edgeOK (x : List Bool) (j : ℕ) : Bool := (blockLen? x (edgeRest x j)).isSome &&
  (blockLen? x (edgeBlock x j)).isSome

/-- **Registers changed by one edge read.** The cursor and the edge- and endpoint-offset
registers may change, as can the scratch registers of the frame scanner. -/
def edgeTouched : Finset Reg := splitTouched 20 21 ∪ splitTouched 22 23 ∪ {24, 25, 6}

/-- **Correctness of one edge read.** From the span of the remaining edge list, failure of
either nested parse rejects. A valid pair yields both endpoint spans and advances the cursor
to the next edge remainder. Other registers and the coin cursor are preserved. -/
theorem eval_readEdge (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (j : ℕ) (h : Constants s)
    (cursor : HasSpan s 6 12 (edgeRest x j)) (fuel : x.length + 2 ≤ F) :
    if edgeOK x j then ∃ u, readEdge.eval r F s = some (.ok u) ∧ Preserves s u edgeTouched ∧
        HasSpan u 6 12 (edgeRest x (j+1)) ∧ HasSpan u 22 23 (endpointSpan x j false) ∧
        HasSpan u 24 25 (endpointSpan x j true)
    else readEdge.eval r F s = some (.error false) := by
  have outer := eval_splitFrame r s _ (fits_edgeRest x j) 6 12 20 21 fuel h.1 h.2.1 h.2.2.1
    cursor.1 cursor.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  rw [stride_edgeRest] at outer
  cases he : blockLen? x (edgeRest x j) with
  | none => simp [edgeOK, he, readEdge, series, Code.eval_seq, split_failure outer he, thenExit]
  | some k =>
    obtain ⟨u, eu, ku, ub, next, rend⟩ := split_success outer he
    have hu := h.transport ku (by decide) (by decide) (by decide)
    have inner := eval_splitFrame r u _ (fits_edgeBlock x j) 20 21 22 23 fuel hu.1 hu.2.1 hu.2.2.1
      ub.1 ub.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [stride_edgeBlock] at inner
    cases hi : blockLen? x (edgeBlock x j) with
    | none => simp [edgeOK, he, hi, readEdge, series, Code.eval_seq, eu, split_failure inner hi,
        thenExit]
    | some k' =>
      obtain ⟨v, ev, kv, va, rest, end₂⟩ := split_success inner hi
      let w := ((v.put 24 (v.reg 23)).put 25 (v.reg 21)).put 6 (v.reg 21)
      have kw : Preserves v w {24, 25, 6} := by
        refine ⟨rfl, rfl, fun i hi => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [w, Frame.put, Function.update_of_ne, hi]
      have keep : Preserves s w edgeTouched := (ku.trans kv).trans kw
      have ve := kv.2.2 21 (by decide)
      simp only [edgeOK, he, hi, Option.isSome_some, Bool.and_self, ite_true]
      refine ⟨w, ?_, keep, ⟨?_, ?_⟩, va.transport kw (by decide) (by decide), ⟨?_, ?_⟩⟩
      · simp [readEdge, series, Code.eval_seq, eu, ev, thenExit, w, Frame.put,
          Function.update_of_ne]
      · change w.reg 6 = (BitstringSpan.rest x (edgeRest x j)).start
        simpa [w] using ve.trans next
      · change w.reg 12 = (BitstringSpan.rest x (edgeRest x j)).stop
        exact (keep.2.2 12 (by decide)).trans (cursor.2.trans rend.symm)
      · simpa [w, Frame.put, Function.update_of_ne, endpointSpan] using rest
      · simpa [w, Frame.put, Function.update_of_ne, endpointSpan] using
          ve.trans (ub.2.trans end₂.symm)

end Cslib.Complexity.USTCON.Machine.Blocks
