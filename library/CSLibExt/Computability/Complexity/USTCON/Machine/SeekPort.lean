/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.EdgeUpdate
import Mathlib.Tactic

/-! # Scanning to the sampled edge

For an in-range sampled index on a well-formed list, the register scan skips exactly that many
pairs and applies the next pair's transposition. Given the parsed layout, a represented current
slot and $N+3$ local guard tests, it preserves the outer clock and consumes no coins.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal

variable {x : List Bool}

/-- **Seek scratch.** Register 46 counts skipped pairs; the remaining scratch is precisely
that of the single-edge scanner. -/
def seekTouched : Finset Reg := insert 46 edgeTouched

/-- **Seek and transpose.** Start the edge cursor at the list start, skip the number of
pairs requested in register 5, and use the next pair for the transposition. -/
def seekCross : Block := series [copy 11 6, clear 46,
  .loop (ltR 46 5) (series [readEdge, inc 46]), readEdge, crossEdge]

private theorem ok_at (hw : wellFormed x = true) (i : ℕ) (hi : i < edgeCount x) :
    edgeOK x i = true := by
  change (outerOK x && (List.range (edgeCount x)).all (edgeOK x)) = true at hw
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hw
  exact hw.2 i hi

private theorem stable_seek {s t : Frame 48 x} (st : Stable s) (h : Preserves s t seekTouched) :
    Stable t := st.of_agree h.1 fun i hi => h.2.2 i
      ((by decide : Disjoint staticRegs seekTouched).notMem_of_mem_left_finset hi)

private theorem cur_seek {s t : Frame 48 x} {v : Slot} (p : Current s v)
    (h : Preserves s t seekTouched) : Current t v :=
  p.of_agree (h.2.2 _ (by decide)) (h.2.2 _ (by decide)) (h.2.2 _ (by decide))

private theorem seek_loop (r : ℕ → Bool) {F : ℕ} (hf : x.length + 2 ≤ F) (hw : wellFormed x = true)
    {J : ℕ} (valid : J < edgeCount x) (rem j loops : ℕ) (s : Frame 48 x) (cs : Constants s)
    (cur : HasSpan s 6 12 (edgeRest x j)) (idx : s.reg 46 = j) (port : s.reg 5 = J)
    (endp : j + rem = J) (room : rem < loops) :
    ∃ t, whileEval (fun u => tick r u (ltR 46 5 true false)) ((series [readEdge, inc 46]).eval r F)
      loops s = some (.ok t) ∧ Preserves s t seekTouched ∧ HasSpan t 6 12 (edgeRest x J) := by
  induction rem generalizing j s loops with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show loops ≠ 0 by omega)
    have eq : j = J := by omega
    exact ⟨s, by simp [whileEval, tick, ltR, idx, port, eq, thenExit],
      ⟨rfl, rfl, fun _ _ => rfl⟩, eq ▸ cur⟩
  | succ rem ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show loops ≠ 0 by omega)
    have test : j < J := by omega
    have read := eval_readEdge r s j cs cur hf
    rw [ite_eq_left (ok_at hw j (test.trans valid))] at read
    obtain ⟨t, e, keep, next, -, -⟩ := read
    have count := (keep.2.2 46 (by decide)).trans idx
    let u := t.put 46 (j+1)
    have save : Preserves t u {46} := ⟨rfl, rfl, fun i hi =>
      Frame.put_reg_ne _ (by simpa using hi) _⟩
    have k : Preserves s u seekTouched := (keep.trans save).mono (by simp [seekTouched])
    have cap : t.reg 46 + 1 < 2 ^ x.length.size := by
      rw [count]; exact lt_of_le_of_lt (test.trans_le (valid.le.trans (edgeCount_le x)))
        (Nat.lt_size_self _)
    obtain ⟨v, ev, kv, out⟩ := ih (j+1) l u (cs.transport k (by decide) (by decide) (by decide))
      (next.transport save (by decide) (by decide)) (by simp [u]) ((k.2.2 _ (by decide)).trans port)
      (by omega) (by omega)
    have body : (series [readEdge, inc 46]).eval r F s = some (.ok u) := by
      simp only [series, Code.eval_seq, e, thenExit, eval_inc r F t 46 cap, count]; rfl
    refine ⟨v, ?_, (k.trans kv).mono (by simp), out⟩
    have test' : tick r s (ltR 46 5 true false) = some (.ok (true,s)) := by
      simp [ltR, tick, idx, port, test]
    rw [whileEval]; simpa only [test', thenExit, ite_true, body] using ev

/-- **Correctness of seeking the in-range port.** On a well-formed edge list this block
implements the exact slot chosen by the numerical walk, without touching the outer clock. -/
theorem eval_seekCross (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (v : Slot)
    (hw : wellFormed x = true) (st : Stable s) (cur : Current s v) (hf : x.length + 3 ≤ F)
    (valid : s.reg 5 < edgeCount x) :
    Returns r F s seekCross (fun u => Preserves s u (seekTouched ∪ crossScratch) ∧
      Current u (nextSlot x v (s.reg 5))) := by
  let J := s.reg 5
  let u := (s.put 6 (s.reg 11)).put 46 0
  have k₀ : Preserves s u seekTouched := by
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    have a : i ≠ 6 := fun h => hi (h ▸ (by decide : (6 : Reg) ∈ seekTouched))
    have b : i ≠ 46 := fun h => hi (h ▸ (by decide : (46 : Reg) ∈ seekTouched))
    simp [u, Frame.put, Function.update_of_ne, a, b]
  have start : HasSpan u 6 12 (edgeRest x 0) := ⟨by
      simpa [u, Frame.put, Function.update_of_ne, edgeRest, blocksFrom] using st.edges.1,
    by simpa [u, Frame.put, Function.update_of_ne, edgeRest, blocksFrom] using st.edges.2⟩
  obtain ⟨t, et, kt, cursor⟩ := seek_loop r (F := F) (by omega) hw valid J 0 F u
    (stable_seek st k₀).cs start (by simp [u]) (k₀.2.2 _ (by decide)) (by simp [J])
    (by have hl := valid.trans_le (edgeCount_le x); omega)
  have k₁ := (k₀.trans kt).mono (by simp : seekTouched ∪ seekTouched ⊆ seekTouched)
  have rd := eval_readEdge r t J (stable_seek st k₁).cs cursor (by omega : x.length + 2 ≤ F)
  rw [ite_eq_left (ok_at hw J valid)] at rd
  obtain ⟨w, ew, kw, -, a, b⟩ := rd
  have k₂ : Preserves s w seekTouched := (k₁.trans kw).mono (by simp [seekTouched])
  obtain ⟨z, ez, kz, out⟩ := eval_crossEdge r hf valid ⟨stable_seek st k₂, cur_seek cur k₂, a, b⟩
  refine ⟨z, ?_, k₂.trans kz, out⟩
  change (Code.loop (ltR 46 5) (series [readEdge, inc 46])).eval r F u = some (.ok t) at et
  simp only [u, series] at et
  simp only [seekCross, series, Code.eval_seq, eval_copy, eval_clear, thenExit, et, ew, ez]

end Cslib.Complexity.USTCON.Machine.Blocks
