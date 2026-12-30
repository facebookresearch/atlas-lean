/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.CmpBody
import Mathlib.Tactic

/-! # Correctness of the complete input-span comparator

For two fitting spans with valid cursor advances, the stored ends and the second start must
survive scratch writes. With the scanner constants initialized, $N+3$ local guard tests suffice:
register 35 reports the order of the decoded labels and only registers 7, 8 and 28 through 35
may change.
-/

public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal

variable {x : List Bool}

private theorem finish_cmp (r : ℕ → Bool) {F : ℕ} (f g : Span) (fa : f.Fits x) (fg : g.Fits x)
    (b d : Reg) (advA advB : Reg → Block) (bf : b ∉ cmpScratch) (df : d ∉ cmpScratch)
    (j rem loops : ℕ) (s : Frame 48 x) (ha : Advances r F f.stride (s.reg 19) advA x)
    (hb : Advances r F g.stride (s.reg 19) advB x) (cs : Constants s) (inv : CmpInv s f g j)
    (act : s.reg 34 = 1) (eb : s.reg b = f.stop) (ed : s.reg d = g.stop)
    (hf : x.length < F) (left : j + rem = max (canonLen x f) (canonLen x g))
    (room : rem + 2 ≤ loops) :
    ∃ u, whileEval (fun t => tick r t (eqR 34 1 true false))
      ((cmpBody b d advA advB).eval r F) loops s = some (.ok u) ∧ Preserves s u cmpScratch ∧
      u.reg 35 = cmpCode (fieldVal x f) (fieldVal x g) := by
  induction rem generalizing j loops s with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show loops ≠ 0 by omega)
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    obtain ⟨u, e, keep, inv', flag⟩ := eval_cmpBody r s f g fa fg j b d advA advB ha hb cs inv hf
      bf df eb ed
    have k : j = max (canonLen x f) (canonLen x g) := by omega
    have inactive : u.reg 34 = 0 := by simpa only [← k, lt_self_iff_false, ite_false] using flag
    have one := (keep.2.2 1 (by decide)).trans cs.2.2.1
    refine ⟨u, ?_, keep, inv'.order.trans (cmp_prefix_done _ _ _ (by omega) (by omega))⟩
    simp [whileEval, tick, eqR, thenExit, act, cs.2.2.1, e, inactive, one]
  | succ rem ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show loops ≠ 0 by omega)
    obtain ⟨u, e, keep, inv', flag⟩ := eval_cmpBody r s f g fa fg j b d advA advB ha hb cs inv hf
      bf df eb ed
    have hlt : j < max (canonLen x f) (canonLen x g) := by omega
    have active : u.reg 34 = 1 := by simpa only [ite_eq_left hlt] using flag
    have tag := keep.2.2 19 (by decide)
    obtain ⟨w, ew, kw, order⟩ := ih (j+1) l u (tag ▸ ha) (tag ▸ hb)
      (cs.transport keep (by decide) (by decide) (by decide)) inv' active
      ((keep.2.2 _ bf).trans eb) ((keep.2.2 _ df).trans ed) (by omega) (by omega)
    refine ⟨w, ?_, (keep.trans kw).mono (by simp), order⟩
    rw [whileEval]
    have test : tick r s (eqR 34 1 true false) = some (.ok (true, s)) := by
      simp [tick, eqR, act, cs.2.2.1]
    simpa only [test, thenExit, ite_true, e] using ew

/-- **Streaming register comparison agrees with decoded numeral order.** For two fitting spans
whose bounds are stored in registers unaffected by the comparator, register 35 reports zero
for equality, one for strict increase and two for strict decrease. The register code reads
in place, preserves everything outside the comparison scratch, and needs at most $|x|+3$
guard tests per loop. -/
theorem eval_compareSpans (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (f g : Span)
    (fa : f.Fits x) (fg : g.Fits x) (a b c d : Reg) (advA advB : Reg → Block)
    (ha : Advances r F f.stride (s.reg 19) advA x) (hb : Advances r F g.stride (s.reg 19) advB x)
    (bc : b ∉ cmpScratch) (cc : c ∉ cmpScratch) (dc : d ∉ cmpScratch)
    (cs : Constants s) (left : HasSpan s a b f) (right : HasSpan s c d g) (hf : x.length + 3 ≤ F) :
    ∃ u, (compareSpans a b c d advA advB).eval r F s = some (.ok u) ∧ Preserves s u cmpScratch ∧
      u.reg 35 = cmpCode (fieldVal x f) (fieldVal x g) := by
  let v := (((((s.put 28 f.start).put 29 g.start).put 30 0).put 31 0).put 34 1).put 35 0
  have keep : Preserves s v cmpScratch := by
    refine ⟨rfl, rfl, fun i h => ?_⟩
    simp only [cmpScratch, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [v, Frame.put, Function.update_of_ne, h]
  have inv : CmpInv v f g 0 := by
    constructor <;> simp [v, Frame.put, Function.update_of_ne, digitPos, pending, cmpCode, bitsVal]
  have flag : v.reg 34 = 1 := by simp [v, Frame.put, Function.update_of_ne]
  have tag := keep.2.2 19 (by decide)
  have bounds (h : Span) (fit : h.Fits x) : canonLen x h ≤ x.length + 1 := by
    have len := fit.len_le
    unfold canonLen; split_ifs <;> omega
  let m := max (canonLen x f) (canonLen x g)
  have hm : m ≤ x.length+1 := max_le (bounds f fa) (bounds g fg)
  obtain ⟨u, eu, ku, horder⟩ := finish_cmp r f g fa fg b d advA advB bc dc 0 m F v
    (tag ▸ ha) (tag ▸ hb) (cs.transport keep (by decide) (by decide) (by decide)) inv flag
    ((keep.2.2 _ bc).trans left.2) ((keep.2.2 _ dc).trans right.2) (by omega) (by simp [m])
    (by omega)
  have c28 : c ≠ 28 := fun e => cc (e ▸ (by decide : (28 : Reg) ∈ cmpScratch))
  have first : (s.put 28 (s.reg a)).reg c = g.start := by simp [c28, right.1]
  let loop := Code.loop (eqR 34 1) (cmpBody b d advA advB)
  change loop.eval r F v = some (.ok u) at eu
  refine ⟨u, ?_, (keep.trans ku).mono (by simp), horder⟩
  change (series [copy a 28, copy c 29, clear 30, clear 31, copy 1 34, clear 35,
    loop]).eval r F s = _
  have one := cs.2.2.1
  simpa [series, Code.eval_seq, thenExit, Frame.put, Function.update_of_ne, left.1, right.1,
    one, c28, v] using eu

end Cslib.Complexity.USTCON.Machine.Blocks
