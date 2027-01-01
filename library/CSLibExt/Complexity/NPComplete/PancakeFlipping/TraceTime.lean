/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.BuildLists
public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Trace

/-!
# Polynomial-time replay of a flip certificate

Compute a reversal by reading at reflected indices inside the prefix and
at unchanged indices outside it. The fold over the certificate preserves
the encoded length of the word, since it only permutes list entries.
This bounds the intermediate words for arbitrary inputs to the verifier.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

local notation "Raw" => Cslib.Complexity.PolynomialEncoding.PolyRaw

private def reflected (t : List ℕ × ℕ) (i : ℕ) : ℕ :=
  let r := min t.2 t.1.length
  t.1.getD (if decide (i < r) then r - (i + 1) else i) 0

private theorem read_flip (t : List ℕ × ℕ) :
    (List.range t.1.length).map (reflected t) = flip t.2 t.1 := by
  apply List.ext_getElem (by simp [flip]; omega)
  intro i hi hj
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range]
  unfold flip at hj ⊢
  unfold reflected
  simp only [List.getD_eq_getElem?_getD, decide_eq_true_eq]
  split
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem_append_left (by simp; omega), List.getElem_reverse, List.getElem_take]
    congr 1
    simp
    omega
  · rw [List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_append_right (by simp; omega), List.getElem_drop]
    congr 1
    simp
    omega

private theorem flip_time : Raw (fun t : List ℕ × ℕ => flip t.2 t.1) := by
  have hm : Raw (fun t : List ℕ × ℕ => min t.2 t.1.length) := by
    have h : Raw (fun t : List ℕ × ℕ => if decide (t.2 < t.1.length) then t.2 else t.1.length) :=
      .ite (.comp (.pair .snd (.comp .fst .length)) .natLt) .snd (.comp .fst .length)
    apply h.congr
    intro t
    split <;> simp_all
    omega
  have hr : Raw (fun t : (List ℕ × ℕ) × ℕ => reflected t.1 t.2) :=
    .comp (.pair (.comp .fst .fst)
      (.ite (.comp (.pair .snd (.comp .fst hm)) .natLt)
        (.natSub (.comp .fst hm) (.comp .snd .succ)) .snd))
      (SerializabilityOfDatabaseHistories.rawGetD 0)
  have h : Raw (fun t : List ℕ × ℕ => (List.range t.1.length).map (reflected t)) :=
    .listMap (f := reflected)
      (.comp (g := fun l : List ℕ => List.range l.length) .fst .rangeLength) hr
  exact h.congr read_flip

private theorem perm_bits {p q : List ℕ} (h : p.Perm q) :
    (BitstringEncoding.bitEncode p).length = (BitstringEncoding.bitEncode q).length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_cons,
      List.length_append, ih]
  | swap => simp only [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_cons,
      List.length_append]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem replay_time : Raw (fun t : List ℕ × List ℕ =>
    t.2.foldl (fun x r => flip r x) t.1) := by
  apply flip_time.foldl Polynomial.X
  intro p rs
  rw [Polynomial.eval_X, perm_bits (run_perm p rs),
    Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_pair,
    List.length_append, BitstringEncoding.length_delimit]
  omega

/-- The complete replay verifier is raw polynomial-time, using
`PolyRaw.foldl` with the encoded input length as its bound. -/
theorem verify_time : Raw verify := by
  unfold verify
  refine .boolOp (· && ·) (.boolOp (· && ·) ?_ ?_) ?_
  · exact .boolOp (fun b _ => !b)
      (.comp (.pair (.comp .fst .snd) (.comp .snd .length)) .natLt) (.const true)
  · apply SerializabilityOfDatabaseHistories.rawAll
      (p := fun t : (PancakeFlippingInstance × List ℕ) × ℕ =>
        decide (0 < t.2) && !decide (t.1.1.1.length < t.2)) .snd
    exact .boolOp (· && ·)
      (.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (.pair (.const 0) .snd) .natLt)
      (.boolOp (fun b _ => !b)
        (.comp (.pair (.comp (.comp (.comp .fst .fst) .fst) .length) .snd) .natLt) (.const true))
  · have h : Raw (fun t : PancakeFlippingInstance × List ℕ =>
        t.2.foldl (fun x r => flip r x) t.1.1) :=
      ((Cslib.Complexity.PolynomialEncoding.PolyRaw.fst.comp .fst).pair .snd).comp replay_time
    exact SerializabilityOfDatabaseHistories.rawAll
      (p := fun t : (PancakeFlippingInstance × List ℕ) × ℕ × ℕ => decide (t.2.1 = t.2.2 + 1))
      (h.comp .zipIdx) (.comp (.pair (.comp .snd .fst) (.comp (.comp .snd .snd) .succ)) .natEq)

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
