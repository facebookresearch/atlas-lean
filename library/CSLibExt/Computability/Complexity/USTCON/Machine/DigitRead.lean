/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.DigitStream
import Mathlib.Tactic

/-! # One physical-cursor digit operation of the register comparator

For a fitting span in either initialized comparison lane, a valid cursor advance and sufficient
scan fuel yield the next zero-padded canonical digit. After the raw input ends, the saved high
bit can contribute once; padding does not set the shared activity flag.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal

variable {x : List Bool}

/-- **Stride operation for a comparison.** Under the fixed current-slot tag, advancing a
cursor adds the requested stride whenever the offset fits the register. No other register,
head or random bit is affected. -/
def Advances (r : ℕ → Bool) (F stride tag : ℕ) (adv : Reg → Block) (x : List Bool) : Prop :=
  ∀ (s : Frame 48 x) (i : Reg), s.reg 0 = 0 → s.reg 1 = 1 → s.reg 19 = tag →
    s.reg i + stride < 2 ^ x.length.size →
    (adv i).eval r F s = some (.ok (s.put i (s.reg i + stride)))

/-- **A fixed increment block implements its stride.** -/
theorem advances_bump (r : ℕ → Bool) (F stride tag : ℕ) : Advances r F stride tag (bump stride) x :=
  fun s i _ _ _ cap => eval_bump r F s i stride cap

/-- **Scratch for one comparison digit.** Besides the individual cursor, extra bit and digit
registers, the input reader and activity flag may change. -/
def digitScratch (c e d : Reg) : Finset Reg := {c, e, d, 7, 8, 34}

private def rawUpdate (s : Frame 48 x) (c e d : Reg) (stride : ℕ) (b : Bool) : Frame 48 x :=
  let u := ((s.put 7 (s.reg c)).put 8 b.toNat).put d b.toNat
  ((u.put e (!b).toNat).put c (s.reg c + stride)).put 34 1

private def padUpdate (s : Frame 48 x) (e d : Reg) (b : Bool) : Frame 48 x :=
  ((if b then (s.put d b.toNat).put 34 1 else s.put d b.toNat).put e 0)

private theorem raw_keep (s : Frame 48 x) (c e d : Reg) (n : ℕ) (b : Bool) :
    Preserves s (rawUpdate s c e d n b) (digitScratch c e d) := by
  refine ⟨rfl, rfl, fun i h => ?_⟩
  simp only [digitScratch, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [rawUpdate, Frame.put, Function.update_of_ne, h]

private theorem pad_keep (s : Frame 48 x) (c e d : Reg) (b : Bool) :
    Preserves s (padUpdate s e d b) (digitScratch c e d) := by
  cases b <;> refine ⟨rfl, rfl, fun i h => ?_⟩ <;>
    simp only [digitScratch, Finset.mem_insert, Finset.mem_singleton, not_or] at h <;>
    simp [padUpdate, Frame.put, Function.update_of_ne, h]

/-- **Correctness of one raw or padded digit read.** For either comparator lane, the output
is the canonical digit, the cursor and extra-bit flag advance to the next prefix, and the
activity flag is set precisely when this lane consumed a real or implicit bit, preserving
its previous value otherwise. -/
theorem eval_numeralBit (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (f : Span) (fit : f.Fits x)
    (j : ℕ) (c limit e d : Reg) (lanes : (c = 28 ∧ e = 30 ∧ d = 32) ∨ (c = 29 ∧ e = 31 ∧ d = 33))
    (adv : Reg → Block) (ha : Advances r F f.stride (s.reg 19) adv x) (cs : Constants s)
    (cur : s.reg c = digitPos f j) (endp : s.reg limit = f.stop)
    (extra : s.reg e = (pending x f j).toNat) (hf : x.length < F) :
    ∃ u, (numeralBit c limit e d adv).eval r F s = some (.ok u) ∧
      Preserves s u (digitScratch c e d) ∧ u.reg c = digitPos f (j+1) ∧
      u.reg e = (pending x f (j+1)).toNat ∧ u.reg d = (digit x f j).toNat ∧
      u.reg 34 = if j < canonLen x f then 1 else s.reg 34 := by
  have sep : c ≠ 7 ∧ c ≠ 8 ∧ c ≠ d ∧ c ≠ e ∧ c ≠ 34 ∧ e ≠ d ∧ e ≠ 34 ∧ d ≠ 34 ∧
      (0 : Reg) ≠ d ∧ (1 : Reg) ≠ d ∧ (19 : Reg) ≠ d ∧ (19 : Reg) ≠ e ∧ (1 : Reg) ≠ c ∧
      (1 : Reg) ≠ e ∧ e ≠ c ∧ d ≠ c ∧ d ≠ e ∧ (1 : Reg) ≠ 7 ∧ (1 : Reg) ≠ 8 := by
    rcases lanes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  by_cases raw : j < f.len
  · have test : s.reg c < s.reg limit := by rw [cur, endp]; exact (digitPos_lt_stop fit).mpr raw
    have atPos : s.reg c = f.start + f.stride*j := by simpa [digitPos, raw.le] using cur
    have addr : s.reg c < x.length := test.trans_le (endp ▸ fit.stop_le)
    let b := x[s.reg c]'addr
    have hb : b = f.bit x j := by
      rw [Span.bit, ← atPos, List.getD_eq_getElem _ _ addr]
    have next : digitPos f (j+1) = s.reg c + f.stride := by
      rw [digitPos, Nat.min_eq_left raw, atPos]; simp [Nat.mul_add, Nat.add_assoc]
    have cap : s.reg c + f.stride < 2 ^ x.length.size := by
      have le := Nat.mul_le_mul_left f.stride raw
      have lim := fit.stop_le
      unfold Span.stop at lim; rw [atPos]; nlinarith only [le, lim, Nat.lt_size_self x.length]
    let t := ((s.put 7 (s.reg c)).put 8 b.toNat).put d b.toNat
    let k := t.put e (!b).toNat
    have hc : k.reg c = s.reg c := by simp [k, t, Frame.put, Function.update_of_ne, sep]
    have htag : k.reg 19 = s.reg 19 := by simp [k, t, Frame.put, Function.update_of_ne, sep]
    have z₀ : k.reg 0 = 0 := by
      rcases lanes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
        simp [k, t, Frame.put, Function.update_of_ne, cs.2.1]
    have z₁ : k.reg 1 = 1 := by simp [k, t, Frame.put, Function.update_of_ne, sep, cs.2.2.1]
    have advance := ha k c z₀ z₁ htag (hc ▸ cap)
    have active := (digit_active (x := x) (f := f) (j := j)).mpr (Or.inl raw)
    refine ⟨rawUpdate s c e d f.stride b, ?_, raw_keep .., ?_, ?_, ?_, ?_⟩
    · have read := eval_readAt r s c sep.1 cs.1 cs.2.2.1 addr hf
      have const := cs.2.2.1
      have zero := cs.2.1
      simp only [numeralBit, Code.eval, ltR, tick, test, ite_true, thenExit, series,
        read, eval_copy]
      cases bb : b <;> simp_all [rawUpdate, b, t, k, Frame.put, Function.update_of_ne, Code.eval,
        clear, eqR, tick, thenExit]
    · simp [rawUpdate, Frame.put, Function.update_of_ne, sep, next]
    · simp [rawUpdate, Frame.put, Function.update_of_ne, sep, pending_succ, raw, hb]
    · simp [rawUpdate, Frame.put, Function.update_of_ne, sep, digit_read, raw, hb]
    · simp [rawUpdate, active]
  · have test : ¬s.reg c < s.reg limit := by rw [cur, endp]; exact raw ∘ (digitPos_lt_stop fit).mp
    let b := pending x f j
    have same : digitPos f (j+1) = digitPos f j := by
      simp [digitPos, Nat.min_eq_right (Nat.le_of_not_lt raw),
        Nat.min_eq_right (show f.len ≤ j+1 by omega)]
    have ce := cs.2.2.1
    refine ⟨padUpdate s e d b, ?_, pad_keep .., ?_, ?_, ?_, ?_⟩
    · change s.reg e = b.toNat at extra
      unfold numeralBit
      rw [Code.eval]
      simp only [ltR, tick, test, ite_false, thenExit]
      simp only [series, Code.eval_seq, eval_copy, extra, thenExit]
      let v := s.put d b.toNat
      have sameE : v.reg e = b.toNat := by simp [v, sep, extra]
      have o : v.reg 1 = 1 := by simp [v, sep, ce]
      have step : (Code.branch (eqR e 1) (copy 1 34) nop).eval r F v =
          some (.ok (if b then v.put 34 1 else v)) := by
        rw [Code.eval]
        cases hb : b <;> simp [eqR, tick, sameE, hb, o, thenExit]
      dsimp only [v] at step
      simp only [step, eval_clear]
      rfl
    · cases b <;> simp [padUpdate, Frame.put, Function.update_of_ne, sep, cur, same]
    · cases b <;> simp [padUpdate, pending_succ, raw]
    · rw [digit_read, ite_eq_right raw]
      change _ = b.toNat
      cases b <;> simp [padUpdate, Frame.put, Function.update_of_ne, sep]
    · have he : (34 : Reg) ≠ e := by rcases lanes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
      have hd : (34 : Reg) ≠ d := by rcases lanes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
      simp only [digit_active]
      change _ = if j < f.len ∨ b = true then 1 else _
      cases b <;> simp [padUpdate, Frame.put, Function.update_of_ne, he, hd, raw]

end Cslib.Complexity.USTCON.Machine.Blocks
