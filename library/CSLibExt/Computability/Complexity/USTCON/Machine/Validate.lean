/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.EdgeLayout
import Mathlib.Tactic

/-! # Validating the whole edge list without storing it

Given the edge-list span and scanner constants, $N+2$ local guard tests suffice to validate
every pair frame. The validator rejects a malformed pair or writes the exact number of edges
into register 4, without testing endpoint label ranges or consuming coins.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan

variable {x : List Bool}

/-- **Validation scratch.** A full validation pass additionally writes the edge counter,
besides the registers of the single-edge reader. -/
def validationTouched : Finset Reg := insert 4 edgeTouched

private def GoodFrom (x : List Bool) (j : ℕ) : Prop := ∀ i, j ≤ i → i < edgeCount x → edgeOK x i

private theorem nonempty_rem {j : ℕ} (hj : j < edgeCount x) :
    (edgeRest x j).start < (edgeRest x j).stop := by
  have hne := (blockCount_spec x (edgesSpan x)).2.1 j hj
  change (edgeRest x j).len ≠ 0 at hne
  have hpos := (fits_edgeRest x j).stride_pos
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hpos (Nat.pos_of_ne_zero hne))

private theorem empty_rem : (edgeRest x (edgeCount x)).start = (edgeRest x (edgeCount x)).stop := by
  have h := (blockCount_spec x (edgesSpan x)).1
  change (edgeRest x (edgeCount x)).len = 0 at h
  simp [Span.stop, h]

private def ValPost (s : Frame 48 x) (j : ℕ) (o : Option (Exit (Frame 48 x))) : Prop :=
  (GoodFrom x j → ∃ u, o = some (.ok u) ∧ Preserves s u validationTouched ∧ u.reg 4 = edgeCount x) ∧
  (¬ GoodFrom x j → o = some (.error false))

private theorem val_loop (r : ℕ → Bool) {F : ℕ} (hf : x.length + 2 ≤ F) (d j loops : ℕ)
    (s : Frame 48 x) (hs : Constants s) (count : s.reg 4 = j) (n : j + d = edgeCount x)
    (hl : d < loops) (cur : HasSpan s 6 12 (edgeRest x j)) :
    ValPost s j (whileEval (fun t => tick r t (ltR 6 12 true false))
      ((series [readEdge, inc 4]).eval r F) loops s) := by
  induction d generalizing j loops s with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show loops ≠ 0 by omega)
    have hj : j = edgeCount x := by omega
    have ge : ¬ s.reg 6 < s.reg 12 := by rw [cur.1, cur.2, hj, empty_rem]; simp
    have all : GoodFrom x j := fun i h1 h2 => by omega
    simp only [whileEval, tick, ltR, ge, ite_false, thenExit, Bool.false_eq_true]
    exact ⟨fun _ => ⟨s, rfl, ⟨rfl, rfl, fun _ _ => rfl⟩, count.trans hj⟩, fun h => (h all).elim⟩
  | succ d ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show loops ≠ 0 by omega)
    have hj : j < edgeCount x := by omega
    have less : s.reg 6 < s.reg 12 := cur.1 ▸ cur.2 ▸ nonempty_rem hj
    simp only [whileEval, tick, ltR, less, ite_true, thenExit]
    have rd := eval_readEdge r s j hs cur hf
    cases h : edgeOK x j with
    | false =>
      simp only [h, Bool.false_eq_true, ite_false] at rd
      simp only [series, Code.eval_seq, rd, thenExit]
      exact ⟨fun good => by have e := good j (le_refl _) hj; simp [h] at e, fun _ => rfl⟩
    | true =>
      simp only [h, ite_true] at rd
      obtain ⟨v, ev, keep, next, -, -⟩ := rd
      have nv : v.reg 4 = j := (keep.2.2 4 (by decide)).trans count
      let u := v.put 4 (j+1)
      have wr : Preserves v u {4} := ⟨rfl, rfl, fun a ha =>
        Frame.put_reg_ne _ (by simpa using ha) _⟩
      have changed : Preserves s u validationTouched :=
        (keep.trans wr).mono (by simp [validationTouched])
      have su := hs.transport changed (by decide) (by decide) (by decide)
      have c₁ := next.transport wr (by decide) (by decide)
      have remaining := ih (j+1) l u su (by simp [u]) (by omega) (by omega) c₁
      have cap : v.reg 4 + 1 < 2^x.length.size := by
        rw [nv]; exact lt_of_le_of_lt (hj.trans_le (edgeCount_le x)) (Nat.lt_size_self _)
      have body : (series [readEdge, inc 4]).eval r F s = some (.ok u) := by
        simp only [series, Code.eval_seq, ev, thenExit, eval_inc r F v 4 cap, nv]; rfl
      simp only [body]
      constructor
      · intro good
        obtain ⟨w, ew, kw, out⟩ := remaining.1 (fun i hi he => good i (by omega) he)
        exact ⟨w, ew, (changed.trans kw).mono (by simp), out⟩
      · intro bad
        apply remaining.2
        intro good
        exact bad fun i hji hi => by
          rcases Nat.eq_or_lt_of_le hji with eq | lt
          · simpa [← eq] using h
          · exact good i lt hi

/-- **Validate and count all encoded edges.** If every edge frame parses, the validator
returns normally with the exact edge count in register four. If any edge frame is malformed,
it rejects. The bound counts local loop iterations; it does not use the decoded vertex count. -/
theorem eval_validateEdges (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (hs : Constants s)
    (cur : HasSpan s 11 12 (edgesSpan x)) (hf : x.length + 2 ≤ F) :
    if (List.range (edgeCount x)).all (edgeOK x) then ∃ u,
      validateEdges.eval r F s = some (.ok u) ∧ Preserves s u validationTouched ∧
        u.reg 4 = edgeCount x
    else validateEdges.eval r F s = some (.error false) := by
  let t := (s.put 4 0).put 6 (s.reg 11)
  have ini : Preserves s t validationTouched := by
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    have h4 : i ≠ 4 := fun he => hi (he ▸ (by decide : (4 : Reg) ∈ validationTouched))
    have h6 : i ≠ 6 := fun he => hi (he ▸ (by decide : (6 : Reg) ∈ validationTouched))
    simp [t, Frame.put, Function.update_of_ne, h4, h6]
  have ht : HasSpan t 6 12 (edgeRest x 0) :=
    ⟨by simpa [t, edgeRest, blocksFrom] using cur.1,
    by simpa [t, Frame.put, Function.update_of_ne, edgeRest, blocksFrom] using cur.2⟩
  have loop := val_loop r hf (edgeCount x) 0 F t
    (hs.transport ini (by decide) (by decide) (by decide)) (by simp [t, Frame.put])
    (by omega) (by have lim := edgeCount_le x; omega) ht
  have eqn : validateEdges.eval r F s = whileEval (fun t => tick r t (ltR 6 12 true false))
      ((series [readEdge, inc 4]).eval r F) F t := by
    simp only [validateEdges, series, Code.eval_seq, eval_clear, thenExit, eval_copy]
    rfl
  rw [eqn]
  split
  · rename_i yes
    simp only [List.all_eq_true, List.mem_range] at yes
    obtain ⟨u, e, h, count⟩ := loop.1 (fun i _ hi => yes i hi)
    exact ⟨u, e, (ini.trans h).mono (by simp), count⟩
  · rename_i no
    apply loop.2
    simp only [List.all_eq_true, List.mem_range] at no
    exact fun good => no (fun i hi => good i (Nat.zero_le i) hi)

end Cslib.Complexity.USTCON.Machine.Blocks
