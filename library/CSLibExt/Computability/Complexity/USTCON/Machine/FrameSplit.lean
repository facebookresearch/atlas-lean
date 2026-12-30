/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.FrameLoop
import Mathlib.Tactic

/-! # Whole-frame splitting on every fitting input span

For a fitting span and separated input, output and scratch registers as specified, $N+2$ guard
tests per loop suffice. The splitter rejects a malformed frame or returns the first payload
offset and the position after its terminator.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan

variable {x : List Bool}

/-- **Registers changed by splitting a frame.** These are the two result registers and
the scratch registers of the frame loop. -/
def splitTouched (a b : Reg) := insert a (insert b scanScratch)

/-- **Frame-split result.** On a parse failure return the rejecting verdict. On success the
two result registers contain the first payload offset and the exclusive payload end; the
latter is the position after the terminator. -/
def SplitResult (s : Frame 48 x) (f : Span) (a b : Reg) (result : Option (Exit (Frame 48 x))) :
    Prop := match blockLen? x f with
  | none => result = some (.error false)
  | some k => ∃ u, result = some (.ok u) ∧ Preserves s u (splitTouched a b) ∧
      u.reg a = f.start + f.stride ∧ u.reg b = f.start + f.stride * (2*k+1)

/-- **Correctness of the frame splitter.** The two output registers must be distinct, lie
outside scratch, and not overwrite the parser constants; the end-of-span register must
survive until the loop finishes. With $|x|+2$ guard tests available, the block agrees with
the self-delimiting parser, for malformed inputs as well as successful ones. -/
theorem eval_splitFrame (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (f : Span) (fit : f.Fits x)
    (start limit a b : Reg) (sz : x.length + 2 ≤ F) (hp : s.pos.val = 1)
    (zero : s.reg 0 = 0) (one : s.reg 1 = 1)
    (hs : s.reg start = f.start) (hl : s.reg limit = f.stop)
    (start26 : start ≠ 26) (al : limit ≠ a) (lhs : limit ∉ scanScratch)
    (ha : a ∉ scanScratch) (ha₀ : (0 : Reg) ≠ a) (ha₁ : (1 : Reg) ≠ a) (ab : a ≠ b) :
    SplitResult s f a b ((splitFrame start limit a b f.stride).eval r F s) := by
  let u := (s.put 26 f.start).put a f.start
  have h26a : (26 : Reg) ≠ a := fun e => ha (e ▸ (by decide : (26 : Reg) ∈ scanScratch))
  have h27a : (27 : Reg) ≠ a := fun e => ha (e ▸ (by decide : (27 : Reg) ∈ scanScratch))
  have hla : limit ≠ 26 ∧ limit ≠ 27 := by
    simp only [scanScratch, Finset.mem_insert, Finset.mem_singleton, not_or] at lhs
    exact lhs.2.2
  have save : (s.put 26 f.start).reg start = f.start := by simp [start26, hs]
  have uv : u.reg a = f.start := by simp [u]
  have short : f.start < 2 ^ x.length.size := lt_of_le_of_lt fit.start_le (Nat.lt_size_self _)
  let loop := Code.loop (eqR 27 0) (scanBody limit f.stride)
  change SplitResult s f a b ((series [copy start 26, copy start a, bump f.stride a, clear 27,
    loop, copy 26 b]).eval r F s)
  simp only [series, Code.eval_seq, eval_copy, hs, save, thenExit]
  rw [show (s.put 26 f.start).put a f.start = u from rfl]
  by_cases cap : f.start + f.stride < 2 ^ x.length.size
  · let t := (u.put a (f.start + f.stride)).put 27 0
    have step := eval_bump r F u a f.stride (uv ▸ cap)
    have same : Preserves s t (splitTouched a b) := by
      refine ⟨rfl, rfl, fun i h => ?_⟩
      simp only [splitTouched, scanScratch, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp [t, u, Frame.put, Function.update_of_ne, h]
    have inputs : t.reg 0 = 0 ∧ t.reg 1 = 1 ∧ t.reg 26 = f.start ∧ t.reg limit = f.stop := by
      simp [t, u, Frame.put, Function.update_of_ne, hl, zero, one, ha₀, ha₁, h26a, hla, al]
    have sa : t.reg a = f.start + f.stride := by simp [t, Ne.symm h27a]
    have lspec := scanLoop_spec r (F := F) f fit limit lhs (by omega) f.len 0 F t hp
      inputs.1 inputs.2.1
      (by simp [t]) (by simpa [tagAt] using inputs.2.2.1) inputs.2.2.2 (by omega)
      (by have len := fit.len_le; omega)
    change ScanExit t f (blockLen? x f) (loop.eval r F t) at lspec
    unfold SplitResult
    cases h : blockLen? x f with
    | none =>
      rw [h] at lspec
      change loop.eval r F t = some (.error false) at lspec
      dsimp only [t] at lspec
      simp only [step, uv, eval_clear, lspec]
    | some k =>
      rw [h] at lspec
      obtain ⟨v, heq, keep, hc, _⟩ := lspec
      refine ⟨v.put b (v.reg 26), ?_, ?_, ?_, ?_⟩
      · dsimp only [t] at heq
        simp only [step, uv, eval_clear, heq]
      · refine ⟨keep.1.trans same.1, keep.2.1.trans same.2.1, fun i h => ?_⟩
        simp only [splitTouched, Finset.mem_insert, not_or] at h
        exact (Frame.put_reg_ne _ h.2.1 _).trans ((keep.2.2 _ h.2.2).trans
          (same.2.2 _ (by simpa [splitTouched] using h)))
      · exact (Frame.put_reg_ne _ ab _).trans ((keep.2.2 _ ha).trans sa)
      · simpa using hc
  · have len : f.len = 0 := by
      by_contra ne
      have le := Nat.mul_le_mul_left f.stride (show 1 ≤ f.len by omega)
      have lim := fit.stop_le
      unfold Span.stop at lim
      have hpow := Nat.lt_size_self x.length
      simp only [Nat.mul_one] at le; omega
    have fail : blockLen? x f = none := by simp [blockLen?, len, blockLenAux]
    have ov := eval_bump_overflow r F u a f.stride (uv ▸ short) (by rw [uv]; omega)
    simp only [SplitResult, fail, ov]

end Cslib.Complexity.USTCON.Machine.Blocks
