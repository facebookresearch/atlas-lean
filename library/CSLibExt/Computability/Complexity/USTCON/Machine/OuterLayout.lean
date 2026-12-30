/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.FrameSplit
import Mathlib.Tactic

/-! # Decoding the outer fields of an input in place

With scanner constants and input length initialized, $N+2$ local guard tests suffice to split
the vertex-count, edge-list and source frames. A missing frame rejects; success also identifies
the target suffix without changing the input head, length or coin cursor.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan

variable {x : List Bool}

/-- **Scan constants at an input boundary.** The head is on the first input cell and the
three constant registers contain zero, one and two. -/
def Constants (s : Frame 48 x) : Prop := s.pos.val = 1 ∧ s.reg 0 = 0 ∧ s.reg 1 = 1 ∧ s.reg 2 = 2

/-- **A span in registers.** The first register holds the span's start and the second its
exclusive physical end, not its logical length. -/
def HasSpan (s : Frame 48 x) (a b : Reg) (f : Span) : Prop := s.reg a = f.start ∧ s.reg b = f.stop

/-- **Preservation of scanner constants.** If no constant register is touched, the constants
and the first-cell head position are preserved. -/
theorem Constants.transport {s t : Frame 48 x} {touch : Finset Reg} (h : Constants s)
    (keep : Preserves s t touch) (hz : (0 : Reg) ∉ touch) (ho : (1 : Reg) ∉ touch)
    (ht : (2 : Reg) ∉ touch) : Constants t :=
  ⟨(congrArg Fin.val keep.1).trans h.1, (keep.2.2 _ hz).trans h.2.1, (keep.2.2 _ ho).trans h.2.2.1,
    (keep.2.2 _ ht).trans h.2.2.2⟩

/-- **Preservation of a stored span.** A frame change not touching either offset register
preserves the represented span. -/
theorem HasSpan.transport {s t : Frame 48 x} {touch : Finset Reg} {a b : Reg} {f : Span}
    (h : HasSpan s a b f) (keep : Preserves s t touch) (ha : a ∉ touch) (hb : b ∉ touch) :
    HasSpan t a b f := ⟨(keep.2.2 _ ha).trans h.1, (keep.2.2 _ hb).trans h.2⟩

private theorem payload_offsets {f : Span} {k : ℕ} (h : blockLen? x f = some k) :
    (payload x f).start = f.start + f.stride ∧
      (payload x f).stop = f.start + f.stride * (2*k+1) ∧
      (rest x f).start = (payload x f).stop ∧ (rest x f).stop = f.stop := by
  have hl := blockLen?_lt h
  simp only [payload, rest, h, Span.sub, Span.stop]
  constructor
  · simp
  constructor
  · ring
  constructor
  · ring
  · rw [Nat.mul_one, Nat.add_assoc, ← Nat.mul_add]
    congr 2; omega

/-- **Reading a successful frame.** The returned bounds are the payload span and the start
of the remaining span. Registers 0, 1 and 2, the input length and other untouched registers
can be carried forward using the preservation clause. -/
theorem split_success {s : Frame 48 x} {f : Span} {a b : Reg}
    {result : Option (Exit (Frame 48 x))} (spec : SplitResult s f a b result) {k : ℕ}
    (ok : blockLen? x f = some k) : ∃ u, result = some (.ok u) ∧
      Preserves s u (splitTouched a b) ∧ HasSpan u a b (payload x f) ∧
      u.reg b = (rest x f).start ∧ (rest x f).stop = f.stop := by
  unfold SplitResult at spec
  rw [ok] at spec
  obtain ⟨u, e, keep, start, last⟩ := spec
  obtain ⟨lo, hi, rem, eq⟩ := payload_offsets ok
  exact ⟨u, e, keep, ⟨start.trans lo.symm, last.trans hi.symm⟩,
    last.trans (rem.trans hi).symm, eq⟩

/-- **Reading a malformed frame.** Failure of the span parser forces the rejecting verdict
before normal continuation. -/
theorem split_failure {s : Frame 48 x} {f : Span} {a b : Reg}
    {result : Option (Exit (Frame 48 x))} (spec : SplitResult s f a b result)
    (bad : blockLen? x f = none) : result = some (.error false) := by
  simpa only [SplitResult, bad] using spec

/-- **Outer layout tests.** The three nested fields of an encoded instance exist exactly when
the frame scans for the vertex count, edge list and source all find a terminator. -/
def outerOK (x : List Bool) : Bool := (blockLen? x (Span.whole x)).isSome &&
  (blockLen? x (afterVertexCount x)).isSome && (blockLen? x (afterEdges x)).isSome

/-- **Outer parser correctness.** The first three frames either reject on a missing field or
return the bounds of all four outer spans. Registers 0 through 3, the input head and the coin
cursor survive unchanged. -/
theorem eval_outerFields (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (h : Constants s)
    (length : s.reg 3 = x.length) (fuel : x.length + 2 ≤ F) :
    if outerOK x then ∃ u, outerFields.eval r F s = some (.ok u) ∧ Constants u ∧
      u.reg 3 = x.length ∧ u.used = s.used ∧ HasSpan u 9 10 (vertexCountSpan x) ∧
      HasSpan u 11 12 (edgesSpan x) ∧ HasSpan u 13 14 (sourceSpan x) ∧
      HasSpan u 15 16 (targetSpan x) ∧ u.reg 45 = s.reg 45
    else outerFields.eval r F s = some (.error false) := by
  have first := eval_splitFrame r s (Span.whole x) (Span.fits_whole x) 0 3 9 10 fuel
    h.1 h.2.1 h.2.2.1 h.2.1 (by simpa [Span.stop, Span.whole] using length)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change SplitResult s (Span.whole x) 9 10 ((splitFrame 0 3 9 10 1).eval r F s) at first
  cases hf : blockLen? x (Span.whole x) with
  | none => simp [outerOK, hf, outerFields, series, Code.eval_seq, split_failure first hf, thenExit]
  | some k =>
    obtain ⟨u, eu, ku, vn, back, stop⟩ := split_success first hf
    have hu := h.transport ku (by decide) (by decide) (by decide)
    have ul := (ku.2.2 3 (by decide)).trans length
    change u.reg 10 = (afterVertexCount x).start at back
    have two := eval_splitFrame r u (afterVertexCount x) (fits_afterVertexCount x) 10 3 11 12 fuel
      hu.1 hu.2.1 hu.2.2.1 back
      (ul.trans (by simpa [afterVertexCount, Span.stop, Span.whole] using stop.symm))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have stride₂ : (afterVertexCount x).stride = 1 := by
      simp [afterVertexCount, stride_rest, Span.whole]
    rw [stride₂] at two
    cases hg : blockLen? x (afterVertexCount x) with
    | none => simp [outerOK, hf, hg, outerFields, series, Code.eval_seq, eu,
        split_failure two hg, thenExit]
    | some k' =>
      obtain ⟨v, ev, kv, ed, after, stop₂⟩ := split_success two hg
      have hv := hu.transport kv (by decide) (by decide) (by decide)
      have vl := (kv.2.2 3 (by decide)).trans ul
      have stop₃ : (afterEdges x).stop = x.length := by
        simpa only [Span.stop, Span.whole, Nat.one_mul, Nat.zero_add] using
          (show (afterEdges x).stop = (Span.whole x).stop from stop₂.trans stop)
      have three := eval_splitFrame r v (afterEdges x) (fits_afterEdges x) 12 3 13 14 fuel
        hv.1 hv.2.1 hv.2.2.1 after (vl.trans stop₃.symm)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have stride₃ : (afterEdges x).stride = 1 := by simp [afterEdges, stride_rest, stride₂]
      rw [stride₃] at three
      cases hh : blockLen? x (afterEdges x) with
      | none => simp [outerOK, hf, hg, hh, outerFields, series, Code.eval_seq, eu, ev,
          split_failure three hh, thenExit]
      | some k'' =>
        obtain ⟨w, ew, kw, src, dst, stop₄⟩ := split_success three hh
        have wH := hv.transport kw (by decide) (by decide) (by decide)
        have wl := (kw.2.2 3 (by decide)).trans vl
        let final := (w.put 15 (w.reg 14)).put 16 (w.reg 3)
        have finalKeep : Preserves w final {15,16} := by
          refine ⟨rfl, rfl, fun i hi => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [final, Frame.put, Function.update_of_ne, hi]
        simp only [outerOK, hf, hg, hh, Option.isSome_some, Bool.and_self, ite_true]
        refine ⟨final, ?_, wH.transport
            finalKeep (by decide) (by decide) (by decide),
          (finalKeep.2.2 3 (by decide)).trans wl, finalKeep.2.1.trans
            (kw.2.1.trans (kv.2.1.trans ku.2.1)), ?_, ?_, ?_, ?_, ?_⟩
        · simp only [outerFields, series, Code.eval_seq, eu, thenExit, ev, ew, eval_copy]
          rfl
        · have vn₂ := vn.transport kv (by decide) (by decide)
          exact (vn₂.transport kw (by decide) (by decide)).transport
            finalKeep (by decide) (by decide)
        · exact (ed.transport kw (by decide) (by decide)).transport
            finalKeep (by decide) (by decide)
        · exact src.transport
            finalKeep (by decide) (by decide)
        · exact ⟨by simpa [final, Frame.put, Function.update_of_ne, targetSpan] using dst,
            by simpa [final, targetSpan] using wl.trans (stop₄.trans stop₃).symm⟩
        · exact (finalKeep.2.2 45 (by decide)).trans ((kw.2.2 _ (by decide)).trans
            ((kv.2.2 _ (by decide)).trans (ku.2.2 _ (by decide))))

end Cslib.Complexity.USTCON.Machine.Blocks
