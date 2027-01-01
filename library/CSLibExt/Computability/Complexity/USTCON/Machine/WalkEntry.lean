/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.WalkClock
public import CSLibExt.Computability.Complexity.USTCON.Machine.StreamVerdict
public import CSLibExt.Computability.Complexity.USTCON.EmptyEdges
import Mathlib.Tactic

/-! # Range checks, initial slot and clock entry

The distinguished labels are tested against the vertex count and the source span initializes the
current slot. A well-formed list containing an edge requires at least six input bits, enough to
represent six; for valid unequal labels, the initialized clock followed by rejection on expiry
gives the walk verdict.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal MetaMathlibExt.BitstringEncoding

variable {x : List Bool}

/-- **Range gate for a distinguished label.** Compare its span, of the indicated stride,
with the span of the vertex count. Reject unless the label is strictly smaller. -/
def rangeGate (a b : Reg) (stride : ℕ) : Block :=
  series [compareSpans a b 9 10 (bump stride) (bump 2), guardR (eqR 35 1)]

/-- **Range gate agreement.** On a parsed layout the gate rejects exactly the out-of-range
labels. Passing it changes only comparison scratch. -/
theorem eval_rangeGate (r : ℕ → Bool) {F : ℕ} {s : Frame 48 x} (st : Stable s) (f : Span)
    (fit : f.Fits x) (a b : Reg) (bFree : b ∉ cmpScratch) (span : HasSpan s a b f)
    (hf : x.length + 3 ≤ F) :
    if fieldLt x f (vertexCountSpan x) then Returns r F s (rangeGate a b f.stride)
      (fun u => Preserves s u cmpScratch) else
      (rangeGate a b f.stride).eval r F s = some (.error false) := by
  have op := eval_compareSpans r s f _ fit (fits_vertexCountSpan x) a b 9 10 _ (bump 2)
    (advances_bump _ _ _ _) (by
      simpa [stride_vertexCountSpan] using advances_bump (x := x) r F 2 (s.reg 19))
    bFree (by decide) (by decide) st.cs span st.n hf
  obtain ⟨u, ev, keep, code⟩ := cmp_lt_test r s _ _ a b 9 10 (bump f.stride) (bump 2) st.cs op
  have gate := eval_guard_bit r F u (eqR 35 1) (fieldLt x f (vertexCountSpan x)) (by
    rw [← code]; simp [eqR, tick])
  cases valid : fieldLt x f (vertexCountSpan x) with
  | true =>
    refine ⟨u, ?_, keep⟩
    simp only [rangeGate, series, Code.eval_seq, ev, thenExit, gate, valid, ite_true]
  | false =>
    simp only [rangeGate, series, Code.eval_seq, ev, thenExit, gate, valid, Bool.false_eq_true,
      ite_false]

/-- **Installing the initial slot.** Copy the source span into the current registers and set
the tag to zero. -/
def beginSource : Block := series [copy 13 17, copy 14 18, clear 19]

/-- **Initialized source configuration.** At the end of the source copies, the source is the
current slot, and the logical cursor and the constant-six register have not changed. -/
theorem eval_beginSource (r : ℕ → Bool) (F : ℕ) {s : Frame 48 x} (h : Stable s) :
    ∃ u, beginSource.eval r F s = some (.ok u) ∧ Stable u ∧ Current u .source ∧
      u.used = s.used ∧ u.reg 45 = s.reg 45 := by
  let u := ((s.put 17 (s.reg 13)).put 18 (s.reg 14)).put 19 0
  have keep : Preserves s u {17,18,19} := by
    refine ⟨rfl,rfl,fun i hi => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [u, Frame.put, Function.update_of_ne, hi]
  refine ⟨u, ?_, h.of_agree keep.1 (fun i hi => keep.2.2 _
    ((by decide : Disjoint staticRegs ({17,18,19} : Finset Reg)).notMem_of_mem_left_finset hi)),
    ?_, keep.2.1, keep.2.2 _ (by decide)⟩
  · simp [beginSource, series, Code.eval_seq, thenExit, u, Frame.put, Function.update_of_ne]
  · simpa [Current, slotSpan, stride_sourceSpan, HasSpan, u, Frame.put, Function.update_of_ne,
      tagStride] using h.src

/-- **The constant six fits on every walk instance containing an edge.** Even a pair of empty
numerals needs a framed first endpoint. Its enclosing edge frame thus has at least three
logical bits at stride two, so the whole input has at least six bits. -/
theorem six_le_input_of_edges (hw : wellFormed x = true) (h : 0 < edgeCount x) : 6 ≤ x.length := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hw
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hw.2 0 h).1
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hw.2 0 h).2
  have inner := blockLen?_lt hl
  have outer := blockLen?_lt hk
  simp only [edgeBlock, payload, hk, Span.sub] at inner
  have size := (fits_edgesSpan x).stop_le
  change 2*k < (edgesSpan x).len at outer
  simp only [Span.stop, stride_edgesSpan] at size
  omega

/-- **Verdict from the walk clock.** Once the machine has validated and tested the initial
slot, initialized register 45, and entered the clock with unequal labels, the clock followed
by rejection on expiry produces the frozen walk bit. -/
theorem eval_clock_verdict (r : ℕ → Bool) {s : Frame 48 x} (rep : WalkRep s (.source, 0))
    (hw : wellFormed x = true) (hs : fieldLt x (sourceSpan x) (vertexCountSpan x) = true)
    (ht : fieldLt x (targetSpan x) (vertexCountSpan x) = true)
    (ne : fieldEq x (sourceSpan x) (targetSpan x) = false) (edges : 0 < edgeCount x)
    (six : s.reg 45 = 6) :
    (series [clockedWalk, stop false]).eval r (2*x.length+4) s =
      some (.error (runWalk x (fun i => r i))) := by
  have hn := six_le_input_of_edges hw edges
  have sim := sim_clockedWalk r hw (by omega) (hn.trans_lt (Nat.lt_size_self _)) (by omega)
    s (.source, 0) rep six
  rw [← expired_eq_walk x r hw hs ht ne]
  cases e : (logicalEdge x r)^[walkHorizon x.length] (.ok (.source,0)) with
  | error b =>
    rw [e] at sim
    change clockedWalk.eval _ _ s = some (.error b) at sim
    simp only [series, Code.eval_seq, sim, thenExit, expired]
  | ok w =>
    rw [e] at sim
    obtain ⟨t, out, -, -⟩ := sim
    simp only [series, Code.eval_seq, out, thenExit, eval_stop, expired]

end Cslib.Complexity.USTCON.Machine.Blocks
