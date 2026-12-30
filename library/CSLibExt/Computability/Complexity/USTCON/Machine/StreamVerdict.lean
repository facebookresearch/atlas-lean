/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.SampleStep
import Mathlib.Tactic

/-! # Matching the logical stream to the frozen walk word

On a well-formed input with valid, unequal distinguished labels, successive stream reads use the
same bit blocks as the finite walk word. At the horizon, retaining an earlier visit and
rejecting a still-running walk gives exactly the finite word's verdict.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan

/-- **Verdict on clock expiry.** Keep a verdict already reached; reject a still-running walk. -/
def expired : Exit (Slot × ℕ) → Bool
  | .error b => b
  | .ok _ => false

private def streamWords (x : List Bool) (r : ℕ → Bool) (off t : ℕ) :
    Fin t → Fin x.length.size → Bool := fun j i => r (off + j.val * x.length.size + i.val)

private theorem after_start (x : List Bool) (v : Slot)
    (h : fieldEq x (slotSpan x v) (targetSpan x) = true) (t : ℕ)
    (r : Fin t → Fin x.length.size → Bool) : slotHits x v t r = true := by
  change fieldEq x (slotSpan x v) (slotSpan x .target) = true at h
  cases t <;> simp only [slotHits, h, Bool.true_or]

private theorem hit_stream (x : List Bool) (r : ℕ → Bool) (v : Slot) (off t : ℕ)
    (no : fieldEq x (slotSpan x v) (targetSpan x) = false) :
    slotHits x v t (streamWords x r off t) = expired ((logicalEdge x r)^[t] (.ok (v,off))) := by
  induction t generalizing v off with
  | zero => exact no
  | succ t ih =>
    let m := x.length.size
    let w := nextSlot x v (binaryPort m (fun i => r (off + i)))
    have first : streamWords x r off (t+1) 0 = fun i : Fin m => r (off + i.val) := by
      funext i; simp [streamWords]
    have tail : (fun j : Fin t => streamWords x r off (t+1) j.succ) =
        streamWords x r (off + m) t := by
      funext j i; simp [streamWords, m, Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    have eq₀ : fieldEq x (slotSpan x v) (slotSpan x .target) = false := no
    simp only [slotHits, eq₀, Bool.false_or, first, tail, Function.iterate_succ_apply]
    change slotHits x w t _ = expired ((logicalEdge x r)^[t] (if fieldEq x (slotSpan x w)
      (targetSpan x) then .error true else .ok (w,off+m)))
    cases visit : fieldEq x (slotSpan x w) (targetSpan x) with
    | false => exact ih w (off+m) visit
    | true =>
      rw [ite_eq_left rfl, Function.iterate_fixed (f := logicalEdge x r) (x := .error true) rfl]
      exact after_start x w visit ..

/-- **Expiry equals the bitstring walk on a validated input.** When the distinguished labels
are valid and unequal, the visit verdict after exactly the walk horizon equals the frozen
walk's answer on the required prefix of the supplied stream. -/
theorem expired_eq_walk (x : List Bool) (r : ℕ → Bool) (hw : wellFormed x = true)
    (hs : fieldLt x (sourceSpan x) (vertexCountSpan x) = true)
    (ht : fieldLt x (targetSpan x) (vertexCountSpan x) = true)
    (ne : fieldEq x (sourceSpan x) (targetSpan x) = false) :
    expired ((logicalEdge x r)^[walkHorizon x.length] (.ok (.source,0))) =
      runWalk x (fun i => r i) := by
  have blocks : coinBlocks (walkHorizon x.length) x.length.size (fun i => r i) =
      streamWords x r 0 (walkHorizon x.length) := by
    funext j i
    change r (i.val + x.length.size * j.val) = r (0 + j.val * x.length.size + i.val)
    congr 1; ring
  simp only [runWalk, walkAnswer, hw, slotSpan, hs, ht, Bool.true_and, blocks]
  exact (hit_stream x r .source 0 _ ne).symm

end Cslib.Complexity.USTCON.Machine.Blocks
