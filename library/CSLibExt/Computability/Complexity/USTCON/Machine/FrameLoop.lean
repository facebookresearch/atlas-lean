/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.FrameIteration
import Mathlib.Tactic

/-! # The tag loop implements bounded block parsing

From a tag position in a fitting span, the register loop has the same success or failure as the
bounded frame parser, including truncated payloads. The parser fuel must cover the remaining
span, with two additional guard tests for the loop and enough fuel for each input read.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal

variable {x : List Bool}

/-- **Specification of the frame loop's exit.** A failed block parse must halt with false.
For payload length $k$, the loop finishes exactly after the terminator, at physical offset
$\mathrm{start}+\mathrm{stride}(2k+1)$, with the done flag set and only its scratch changed. -/
def ScanExit (s : Frame 48 x) (f : Span) : Option ℕ → Option (Exit (Frame 48 x)) → Prop
  | none, o => o = some (.error false)
  | some k, o => ∃ t, o = some (.ok t) ∧ Preserves s t scanScratch ∧
    t.reg 26 = f.start + f.stride * (2*k+1) ∧ t.reg 27 = 1

/-- **Tag position.** Tag $j$ of the scanned frame lies at offset $2j$ inside the span. -/
def tagAt (f : Span) (j : ℕ) := f.start + f.stride * (2*j)

private theorem after_preserve (s : Frame 48 x) (p d : ℕ) (b : Bool) (k : Reg)
    (hk : k ∈ scanScratch) (v : ℕ) : Preserves s ((afterTag s p d b).put k v) scanScratch := by
  refine ⟨rfl, rfl, fun i hi => ?_⟩
  have hki : i ≠ k := fun h => hi (h ▸ hk)
  simp only [scanScratch, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  simp [Frame.put, afterTag, Function.update_of_ne, hki, hi]

private theorem ScanExit.pre {s t : Frame 48 x} (h : Preserves s t scanScratch) (f : Span)
    (k : Option ℕ) (o : Option (Exit (Frame 48 x))) (v : ScanExit t f k o) : ScanExit s f k o := by
  cases k with
  | none => exact v
  | some j =>
    obtain ⟨u, he, hp, hcur, hdone⟩ := v
    exact ⟨u, he, (h.trans hp).mono (by simp), hcur, hdone⟩

private theorem tag_limits (f : Span) (fit : f.Fits x) (j : ℕ) :
    (tagAt f j < f.stop ↔ 2*j < f.len) ∧
    (tagAt f j + f.stride < f.stop ↔ 2*j+1 < f.len) ∧
    tagAt f j + 2*f.stride = tagAt f (j+1) := by
  have hd := fit.stride_pos
  simp only [tagAt, Span.stop, Nat.add_lt_add_iff_left]
  constructor
  · exact Nat.mul_lt_mul_left hd
  constructor
  · rw [Nat.add_assoc, show f.stride*(2*j)+f.stride = f.stride*(2*j+1) by ring,
      Nat.add_lt_add_iff_left]
    exact Nat.mul_lt_mul_left hd
  · ring

/-- **Correctness of the body loop on every fitting span.** From the tag at logical position
$2j$, compare the loop to the bounded parser on that same span. The parser fuel must cover
the remaining logical length. Two more guard tests than parser fuel suffice, and every
nested input read has more guard tests than the input length. This includes truncated tags. -/
theorem scanLoop_spec (r : ℕ → Bool) {F : ℕ} (f : Span) (fit : f.Fits x) (limit : Reg)
    (hl : limit ∉ scanScratch) (hf : x.length < F) (fuel j loops : ℕ)
    (s : Frame 48 x) (hp : s.pos.val = 1) (hz : s.reg 0 = 0) (ho : s.reg 1 = 1)
    (hflag : s.reg 27 = 0) (hcur : s.reg 26 = tagAt f j) (hend : s.reg limit = f.stop)
    (enough : f.len ≤ 2 * j + fuel) (room : fuel + 2 ≤ loops) :
    ScanExit s f (blockLenAux x f fuel j)
      (whileEval (fun t => tick r t (eqR 27 0 true false)) ((scanBody limit f.stride).eval r F)
        loops s) := by
  induction fuel generalizing j loops s with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show loops ≠ 0 by omega)
    have bad : s.reg limit ≤ s.reg 26 := by
      rw [hcur, hend]
      exact le_of_not_gt (fun h => by have hlt := (tag_limits f fit j).1.mp h; omega)
    simp [blockLenAux, ScanExit, whileEval, eqR, tick, hz, hflag, eval_scanBody_out _ _ _ _ _ bad,
      thenExit]
  | succ fuel ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show loops ≠ 0 by omega)
    have hlt := tag_limits f fit j
    simp only [whileEval, tick, eqR, hz, hflag, ite_true, thenExit, blockLenAux]
    by_cases inside : 2*j < f.len
    · have hnext : tagAt f j + f.stride ≤ f.stop := by
        have hx := Nat.mul_le_mul_left f.stride inside
        unfold tagAt Span.stop; nlinarith only [hx]
      have hcell : tagAt f j + f.stride < f.stop → tagAt f j + 2*f.stride ≤ f.stop := by
        intro h
        have hh := (hlt.2.1.mp h)
        have hx := Nat.mul_le_mul_left f.stride hh
        unfold tagAt Span.stop; nlinarith only [hx]
      have hread : s.reg 26 < s.reg limit := by rw [hcur, hend]; exact hlt.1.mpr inside
      have body := eval_scanBody_in r s limit f.stride hl hp hz ho hread
        (by rw [hcur, hend]; exact hnext) (hend ▸ fit.stop_le) hf (by rw [hcur, hend]; exact hcell)
      have addr : tagAt f j < x.length := (hlt.1.mpr inside).trans_le fit.stop_le
      have hb : x[tagAt f j]'addr = f.bit x (2*j) := by
        exact (List.getD_eq_getElem x false addr).symm
      simp only [inside, ite_true, body, hcur, hend, hb]
      cases bit : f.bit x (2*j) with
      | false =>
        let t := (afterTag s (tagAt f j) f.stride false).put 27 1
        have preserved := after_preserve s (tagAt f j) f.stride false 27 (by decide) 1
        have z : t.reg 0 = 0 := (preserved.2.2 0 (by decide)).trans hz
        have flag : t.reg 27 = 1 := by simp [t]
        have cur : t.reg 26 = f.start + f.stride*(2*j+1) := by
          simp [t, afterTag, Frame.put, Function.update_of_ne, tagAt]; ring
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
        refine ⟨t, ?_, preserved, cur, flag⟩
        change whileEval _ _ (l'+1) t = some (.ok t)
        simp [whileEval, flag, z, thenExit]
      | true =>
        by_cases payload : 2*j+1 < f.len
        · have more := hlt.2.1.mpr payload
          let t := (afterTag s (tagAt f j) f.stride true).put 26 (tagAt f j + 2*f.stride)
          have preserve := after_preserve s (tagAt f j) f.stride true 26 (by decide)
            (tagAt f j + 2*f.stride)
          have unchanged (i : Reg) (hi : i ∉ scanScratch) : t.reg i = s.reg i := preserve.2.2 i hi
          have recur := ih (j+1) l t (preserve.1 ▸ hp) ((unchanged 0 (by decide)).trans hz)
            ((unchanged 1 (by decide)).trans ho) (by
              simp [t, afterTag, Frame.put, Function.update_of_ne, hflag])
            (by simp [t, hlt.2.2]) ((unchanged limit hl).trans hend) (by omega) (by omega)
          simp only [ite_true, more, payload]
          exact ScanExit.pre preserve _ _ _ recur
        · have noPayload : ¬tagAt f j + f.stride < f.stop := payload ∘ hlt.2.1.mp
          simp only [payload, noPayload, ite_false, ite_true, ScanExit]
    · have bad : s.reg limit ≤ s.reg 26 := by
        rw [hcur, hend]; exact le_of_not_gt (inside ∘ hlt.1.mp)
      simp [inside, eval_scanBody_out _ _ _ _ _ bad, ScanExit]

end Cslib.Complexity.USTCON.Machine.Blocks
