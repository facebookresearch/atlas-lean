/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Dispatch
import Mathlib.Tactic

/-! # Reading and testing the two endpoints of a selected pair

Once both endpoints of a selected edge are in their registers, the range and equality tests
compare decoded labels, not bit strings or offsets. Copying one endpoint into the current slot
transfers its span and stride tag without altering the clock.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan

variable {x : List Bool}

/-- **Inputs to an edge comparison.** The stable layout, current slot, and the decoded edge's
two endpoint spans are simultaneously present in their designated registers. -/
structure EdgeContext (s : Frame 48 x) (v : Slot) (j : ℕ) : Prop where
  /-- Stable outer fields of the encoded instance. -/
  stable : Stable s
  /-- Slot prior to trying the edge. -/
  current : Current s v
  /-- The first endpoint is in registers 22 and 23. -/
  first : HasSpan s 22 23 (endpointSpan x j false)
  /-- The second endpoint is in registers 24 and 25. -/
  second : HasSpan s 24 25 (endpointSpan x j true)

/-- **Comparison scratch does not destroy edge context.** -/
theorem EdgeContext.after_cmp {s t : Frame 48 x} {v : Slot} {j : ℕ} (h : EdgeContext s v j)
    (p : Preserves s t cmpScratch) : EdgeContext t v j := ⟨stable_cmp h.stable p,
  current_cmp h.current p, h.first.transport p (by decide) (by decide),
  h.second.transport p (by decide) (by decide)⟩

/-- **Edge-update scratch.** An edge transposition can alter the current slot, its tag,
and comparison scratch, but cannot change the walk clock, port, or parsed layout. -/
def crossScratch : Finset Reg := cmpScratch ∪ {17,18,19}

/-- **Endpoint bound comparison.** Comparing the selected endpoint against the encoded vertex
count and testing for order code one gives the exact decoded range test. -/
theorem endpoint_bound (r : ℕ → Bool) {F : ℕ} {s : Frame 48 x} {v : Slot} {j : ℕ}
    (ctx : EdgeContext s v j) (side : Bool) (hf : x.length + 3 ≤ F) :
    let a : Reg := if side then 24 else 22
    let b : Reg := if side then 25 else 23
    let stride := if side then 4 else 8
    ∃ t, (compareSpans a b 9 10 (bump stride) (bump 2)).eval r F s = some (.ok t) ∧
      Preserves s t cmpScratch ∧ decide (t.reg 35 = t.reg 1) =
        fieldLt x (endpointSpan x j side) (vertexCountSpan x) := by
  cases side <;> apply cmp_lt_test _ _ _ _ _ _ _ _ _ _ ctx.stable.cs
  · apply eval_compareSpans _ _ _ _ (fits_endpointSpan ..) (fits_vertexCountSpan _) _ _ _ _ _ _
      _ _ (by decide) (by decide) (by decide) ctx.stable.cs ctx.first ctx.stable.n hf
    · simpa [stride_endpointSpan] using advances_bump (x := x) r F 8 (s.reg 19)
    · simpa [stride_vertexCountSpan] using advances_bump (x := x) r F 2 (s.reg 19)
  · apply eval_compareSpans _ _ _ _ (fits_endpointSpan ..) (fits_vertexCountSpan _) _ _ _ _ _ _
      _ _ (by decide) (by decide) (by decide) ctx.stable.cs ctx.second ctx.stable.n hf
    · simpa [stride_endpointSpan] using advances_bump (x := x) r F 4 (s.reg 19)
    · simpa [stride_vertexCountSpan] using advances_bump (x := x) r F 2 (s.reg 19)

/-- **Current-to-endpoint equality comparison.** The comparison with an endpoint tests
numeric equality of the slots, not equality of their encodings or positions. -/
theorem endpoint_match (r : ℕ → Bool) {F : ℕ} {s : Frame 48 x} {v : Slot} {j : ℕ}
    (ctx : EdgeContext s v j) (side : Bool) (hf : x.length + 3 ≤ F) :
    let a : Reg := if side then 24 else 22
    let b : Reg := if side then 25 else 23
    let stride := if side then 4 else 8
    ∃ t, (compareSpans 17 18 a b advanceCurrent (bump stride)).eval r F s = some (.ok t) ∧
      Preserves s t cmpScratch ∧ decide (t.reg 35 = t.reg 0) =
        fieldEq x (slotSpan x v) (endpointSpan x j side) := by
  have adv := advances_current (x := x) r F (s.reg 19)
  rw [ctx.current.2] at adv
  cases side <;> apply cmp_eq_test _ _ _ _ _ _ _ _ _ _ ctx.stable.cs
  · apply eval_compareSpans _ _ _ _ (fits_slotSpan ..) (fits_endpointSpan ..) _ _ _ _ _ _
      adv _ (by decide) (by decide) (by decide) ctx.stable.cs ctx.current.1 ctx.first hf
    simpa [stride_endpointSpan] using advances_bump (x := x) r F 8 (s.reg 19)
  · apply eval_compareSpans _ _ _ _ (fits_slotSpan ..) (fits_endpointSpan ..) _ _ _ _ _ _
      adv _ (by decide) (by decide) (by decide) ctx.stable.cs ctx.current.1 ctx.second hf
    simpa [stride_endpointSpan] using advances_bump (x := x) r F 4 (s.reg 19)

/-- **Copy one endpoint into the current slot.** Copy its physical offsets and stride tag,
leaving the layout and clock unchanged. -/
theorem select_endpoint (r : ℕ → Bool) (F : ℕ) {s : Frame 48 x} {v : Slot} {j : ℕ}
    (h : EdgeContext s v j) (side : Bool) :
    let a : Reg := if side then 24 else 22
    let b : Reg := if side then 25 else 23
    let tag : Reg := if side then 2 else 1
    Returns r F s (series [copy a 17, copy b 18, copy tag 19]) (fun u =>
      Preserves s u crossScratch ∧ Current u (.endpoint j side)) := by
  have applyCopy (a b tag : Reg) (h₁ : b ≠ 17) (h₂ : tag ≠ 17) (h₃ : tag ≠ 18) :
      let u := ((s.put 17 (s.reg a)).put 18 (s.reg b)).put 19 (s.reg tag)
      (series [copy a 17, copy b 18, copy tag 19]).eval r F s = some (.ok u) ∧
        Preserves s u crossScratch := by
    refine ⟨by simp [series, Code.eval_seq, thenExit, Frame.put, Function.update_of_ne, h₁, h₂, h₃],
      rfl, rfl, fun i hi => ?_⟩
    simp only [crossScratch, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hi
    simp [Frame.put, Function.update_of_ne, hi]
  cases side with
  | false =>
    obtain ⟨eval, keep⟩ := applyCopy 22 23 1 (by decide) (by decide) (by decide)
    refine ⟨_, eval, keep, ?_⟩
    simpa [Current, HasSpan, Frame.put, Function.update_of_ne, slotSpan, tagStride,
      stride_endpointSpan, h.stable.cs.2.2.1] using h.first
  | true =>
    obtain ⟨eval, keep⟩ := applyCopy 24 25 2 (by decide) (by decide) (by decide)
    refine ⟨_, eval, keep, ?_⟩
    simpa [Current, HasSpan, Frame.put, Function.update_of_ne, slotSpan, tagStride,
      stride_endpointSpan, h.stable.cs.2.2.2] using h.second

end Cslib.Complexity.USTCON.Machine.Blocks
