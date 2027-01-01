/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Norinori.Verifier
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# Norinori belongs to NP

The soundness argument reads the labels in the original input, even for a noncanonical
encoding. For completeness, the certificate gives each cell its colour bit followed by
as many zero bits as its distance from the chosen root of its room. Both dimensions are
bounded by the input length and all ranks are bounded by the area.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Verifier

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability Code Board Tile
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse renaming Bits → Word
open BkVPGRecognition (GridAdj)
open EyeWitless renaming eye → label
open Cslib.Complexity.PolynomialEncoding FrameLoop

variable {x w : Word} {i : NorinoriInstance}

private theorem access {α : Type} [BitstringEncoding α] {a : Word} {l : List α} {j : ℕ}
    (ha : bitDecode a = some l) (hj : j < l.length) :
    bitDecode (frameAt (encodeNat j) a) = some l[j] := by
  simpa only [decode_encodeNat] using
    frameAt_decode ha (j := encodeNat j) (by rwa [decode_encodeNat])

private theorem shape_spec (hx : bitDecode x = some i) :
    shape x w ↔ 0 < rows i ∧ 0 < cols i ∧ (∀ row ∈ i, row.length = cols i) ∧
      height w = rows i ∧ width w = cols i := by
  have test (r : ℕ) (hr : r < i.length) :
      frameCountEq (encodeNat (width w)) (frameAt (encodeNat r) x) = true ↔
        i[r].length = width w := by
    rw [frameCountEq_decode (access hx hr), decode_encodeNat, decide_eq_true_eq]
  rw [shape, frameCountEq_decode hx, decode_encodeNat, decide_eq_true_eq]
  constructor
  · rintro ⟨hh, hw, eq, hrows⟩
    have hpos : 0 < i.length := eq.symm ▸ hh
    have row (r : ℕ) (hr : r < i.length) : i[r].length = width w :=
      (test r hr).mp (hrows r (eq ▸ hr))
    have he : cols i = width w := by
      have h := row 0 hpos
      unfold cols
      cases i with
      | nil => contradiction
      | cons a l => exact h
    refine ⟨hpos, he.symm ▸ hw, ?_, eq.symm, he.symm⟩
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    exact (row j hj).trans he.symm
  · rintro ⟨hh, hw, hrows, eh, ew⟩
    refine ⟨eh.symm ▸ hh, ew.symm ▸ hw, eh.symm, fun j hj => ?_⟩
    have hj' : j < rows i := eh ▸ hj
    exact (test j hj').mpr ((hrows _ (List.getElem_mem hj')).trans ew.symm)

private theorem read_eq (hx : bitDecode x = some i) (hr : ∀ row ∈ i, row.length = cols i)
    {p : Cell} (hp : On i p) : readLabel x p = label i p := by
  have h : p.1 < i.length := hp.1
  have k : p.2 < i[p.1].length := by rw [hr _ (List.getElem_mem h)]; exact hp.2
  rw [label, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ k]
  exact Option.some.inj (access (access hx h) k)

private theorem checked (hx : bitDecode x = some i) (hs : shape x w)
    (B : Cell → Prop) (d : Cell → ℕ) (hb : ∀ p, On i p → (black w p ↔ B p))
    (hd : ∀ p, On i p → rank w p = d p) :
    (connected x w ∧ partners w ∧ counts x w) ↔ Ranked i d ∧ Solution i B := by
  obtain ⟨_, _, hr, eh, ew⟩ := (shape_spec hx).mp hs
  have dom (p : Cell) : within w p ↔ On i p := by rw [within, eh, ew, On]
  have lab := fun p hp => read_eq hx hr (p := p) hp
  have low (p : Cell) (hp : On i p) : lower x w p ↔ Lower i d p := by
    apply exists_congr
    intro q
    rw [dom]
    exact and_congr_right fun hq => by rw [lab q hq, lab p hp, hd q hq, hd p hp]
  have conn : connected x w ↔ Ranked i d := by
    simp only [connected, Ranked, dom]
    exact forall_congr' fun p => imp_congr_right fun hp => forall_congr' fun q =>
      imp_congr_right fun hq => by rw [low p hp, low q hq, lab p hp, lab q hq]
  have mate (p : Cell) :
      (fun q => within w q ∧ GridAdj p q ∧ black w q) =
        (fun q => On i q ∧ GridAdj p q ∧ B q) := by
    funext q
    apply propext
    rw [dom]
    exact and_congr_right fun hq => by rw [hb q hq]
  have room (p : Cell) (hp : On i p) :
      (fun q => within w q ∧ readLabel x q = readLabel x p ∧ black w q) =
        (fun q => On i q ∧ label i q = label i p ∧ B q) := by
    funext q
    apply propext
    rw [dom]
    exact and_congr_right fun hq => by rw [lab q hq, lab p hp, hb q hq]
  rw [conn]
  apply and_congr_right
  intro _
  simp only [partners, counts, dom]
  constructor
  · rintro ⟨m, c⟩
    constructor
    · intro p hp bp
      have mt := m p hp ((hb p hp).mpr bp)
      simp only [dom] at mate
      exact (mate p) ▸ mt
    · intro p hp
      have ct := c p hp
      simp only [dom] at room
      rw [room p hp] at ct
      exact ct
  · intro sol
    simp only [dom] at mate room
    refine ⟨fun p hp bp => ?_, fun p hp => ?_⟩
    · rw [mate p]
      exact sol.mate p hp ((hb p hp).mp bp)
    · rw [room p hp]
      exact sol.pair p hp

private theorem sound (ha : accepts x w) : norinoriDec x = true := by
  obtain ⟨hsome, hs, h⟩ := ha
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ha, hb, hr, _⟩ := (shape_spec hi).mp hs
  obtain ⟨hc, sol⟩ := (checked hi hs (black w) (rank w) (fun _ _ => Iff.rfl) (fun _ _ => rfl)).mp h
  simpa only [norinoriDec, hi, decide_eq_true_eq] using
    (show WellFormed i ∧ NorinoriFeasible i from
      ⟨⟨ha, hb, hr, ranked_connected hc⟩, feasible_iff.mpr ⟨_, sol⟩⟩)

private def table (n : ℕ) (f : ℕ → Word) := (((List.range n).map f).map delimit).flatten

private theorem get_table {j n : ℕ} (f : ℕ → Word) (hj : j < n) :
    frameAt (encodeNat j) (table n f) = f j := by
  rw [frameAt, table, undelimitBlocks_flatten_delimit]
  simp [List.getD, hj]

private theorem table_bound (n : ℕ) (f : ℕ → Word) {k : ℕ} (h : ∀ j, (f j).length ≤ k) :
    (table n f).length ≤ n * (2 * k + 1) := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    unfold table at *
    rw [List.range_succ, List.map_append, List.map_append, List.flatten_append,
      List.length_append, Nat.succ_mul]
    apply Nat.add_le_add ih
    simp [h]

private def witness (m n : ℕ) (b : Cell → Bool) (d : Cell → ℕ) : Word :=
  delimit (zeros m) ++ (delimit (zeros n) ++ table m fun r =>
    table n fun c => b (r, c) :: zeros (d (r, c)))

private noncomputable def bound : Polynomial ℕ :=
  let X := Polynomial.X (R := ℕ)
  (2 * X + 1) + ((2 * X + 1) + X * (2 * (X * (2 * (X * X + 1) + 1)) + 1))

private theorem witness_bound (hx : bitDecode x = some i) (b : Cell → Bool) (d : Cell → ℕ)
    (hd : ∀ p, d p ≤ rows i * cols i) :
    (witness (rows i) (cols i) b d).length ≤ bound.eval x.length := by
  have hm : rows i ≤ x.length := decoded_list_length_le hx
  have hn : cols i ≤ x.length := by
    have hs := sum_le_of_decode (List.length (α := ℕ)) (fun _ _ h => decoded_list_length_le h) hx
    unfold cols
    cases i <;> simp at hs ⊢
    omega
  have hd' (p : Cell) : d p ≤ x.length * x.length := (hd p).trans (Nat.mul_le_mul hm hn)
  simp only [witness, List.length_append, length_delimit, zeros, List.length_replicate,
    bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  refine Nat.add_le_add (by omega) (Nat.add_le_add (by omega) ?_)
  apply le_trans _ (Nat.mul_le_mul_right _ hm)
  apply table_bound
  intro r
  apply le_trans _ (Nat.mul_le_mul_right _ hn)
  apply table_bound
  intro c
  simpa using hd' (r, c)

private theorem complete (hx : bitDecode x = some i) (hw : WellFormed i) (hf : NorinoriFeasible i) :
    ∃ w : Word, w.length ≤ bound.eval x.length ∧ accepts x w := by
  classical
  obtain ⟨B, sol⟩ := feasible_iff.mp hf
  obtain ⟨d, hr, hd⟩ := exists_ranks hw
  let b (p : Cell) := decide (B p)
  let w := witness (rows i) (cols i) b d
  have hs : shape x w := by
    refine (shape_spec hx).mpr ⟨hw.1, hw.2.1, hw.2.2.1, ?_, ?_⟩ <;>
      simp [w, witness, height, width, zeros]
  have atP (p : Cell) (hp : On i p) : mark w p = b p :: zeros (d p) := by
    simp only [mark, w, witness, afterFrame_delimit, get, get_table _ hp.1, get_table _ hp.2]
  refine ⟨w, witness_bound hx b d hd, by simp [hx], hs, ?_⟩
  apply (checked hx hs B d ?_ ?_).mpr ⟨hr, sol⟩
  · intro p hp
    simp [black, atP p hp, b]
  · intro p hp
    simp [rank, atP p hp, zeros]

public theorem membership : norinoriDec ∈ NP := by
  classical
  obtain ⟨f, hf, spec⟩ := polyVerify
  refine ⟨bound, f, hf, fun x => ?_⟩
  constructor
  · intro h
    unfold norinoriDec at h
    split at h
    · rename_i i hi
      obtain ⟨hw, hs⟩ := of_decide_eq_true h
      obtain ⟨w, hb, ha⟩ := complete hi hw hs
      exact ⟨w, hb, (spec x w).mpr ha⟩
    · contradiction
  · rintro ⟨w, _, h⟩
    exact sound ((spec x w).mp h)

end MetaMathlibExt.Complexity.NPComplete.Norinori.Verifier
