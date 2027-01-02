/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Logic.Function.Iterate
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Prod

/-!
# JIGSAW PUZZLE belongs to NP

The verifier checks the decoded puzzle for positive dimensions and valid edge tags. It reads
records `(j, t, y, x)` placing piece `j` at row `y` and column `x` with `t < 4` clockwise
quarter turns. A valid placement uses every piece and every box position exactly once, with
matching edges between neighbors and flat edges on the boundary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle

@[expose] public section

/-- An edge `(k, c)`: a pair of naturals, read as flat (`k = 0`), a tab of shape `c`
(`k = 1`), or a pocket of shape `c` (`k = 2`). The type also holds a tag `k ≥ 3`, which `Fits`
never matches, and a flat edge still carries a shape `c`, which `Fits` ignores; tags at most
`2` belong to `WellFormed`. -/
abbrev Edge := ℕ × ℕ

/-- A piece: its top, right, bottom and left edges. -/
abbrev Piece := Edge × Edge × Edge × Edge

/-- An instance: the pieces, the number of rows `h`, and the number of columns `w` of the
box. -/
abbrev JigsawPuzzleInstance := List Piece × ℕ × ℕ

/-- A quarter turn clockwise: the new top, right, bottom and left edges are the old left, top,
right and bottom edges. -/
def rotate (p : Piece) : Piece := (p.2.2.2, p.1, p.2.1, p.2.2.1)

/-- Two edges along a common side fit: both flat, or a tab and a pocket of the same shape. -/
def Fits (e e' : Edge) : Prop :=
  (e.1 = 0 ∧ e'.1 = 0) ∨ (e.1 = 1 ∧ e'.1 = 2 ∧ e.2 = e'.2) ∨ (e.1 = 2 ∧ e'.1 = 1 ∧ e.2 = e'.2)

/-- The piece at position `(y, x)`: piece `place (y, x)`, turned `turns (y, x)` quarter
turns. -/
def placed (i : JigsawPuzzleInstance) (place : Fin i.2.1 × Fin i.2.2 → Fin i.1.length)
    (turns : Fin i.2.1 × Fin i.2.2 → Fin 4) (q : Fin i.2.1 × Fin i.2.2) : Piece :=
  rotate^[turns q] (i.1.get (place q))

/-- Well-formedness of an instance: the box has positive height and width, and every edge is
flat, a tab, or a pocket (`k ≤ 2`). -/
def WellFormed (i : JigsawPuzzleInstance) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧ ∀ p ∈ i.1, p.1.1 ≤ 2 ∧ p.2.1.1 ≤ 2 ∧ p.2.2.1.1 ≤ 2 ∧ p.2.2.2.1 ≤ 2

/-- The pieces fill the box, each exactly once (`place` is a bijection), with rotations `turns`,
so that adjacent edges fit and every boundary edge is flat. -/
def JigsawPuzzleFeasible (i : JigsawPuzzleInstance) : Prop :=
  ∃ place : Fin i.2.1 × Fin i.2.2 → Fin i.1.length, Function.Bijective place ∧
    ∃ turns : Fin i.2.1 × Fin i.2.2 → Fin 4,
      (∀ (y : Fin i.2.1) (x x' : Fin i.2.2), (x' : ℕ) = (x : ℕ) + 1 →
        Fits (placed i place turns (y, x)).2.1 (placed i place turns (y, x')).2.2.2) ∧
      (∀ (y y' : Fin i.2.1) (x : Fin i.2.2), (y' : ℕ) = (y : ℕ) + 1 →
        Fits (placed i place turns (y, x)).2.2.1 (placed i place turns (y', x)).1) ∧
      (∀ q : Fin i.2.1 × Fin i.2.2, ((q.1 : ℕ) = 0 → (placed i place turns q).1.1 = 0) ∧
        ((q.1 : ℕ) + 1 = i.2.1 → (placed i place turns q).2.2.1.1 = 0) ∧
        ((q.2 : ℕ) = 0 → (placed i place turns q).2.2.2.1 = 0) ∧
        ((q.2 : ℕ) + 1 = i.2.2 → (placed i place turns q).2.1.1 = 0))

open Classical in
/-- JIGSAW PUZZLE as a decision problem over bitstrings. -/
noncomputable def jigsawPuzzleDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := JigsawPuzzleInstance) x with
  | some i => decide (WellFormed i ∧ JigsawPuzzleFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Entry := ℕ × ℕ × ℕ × ℕ
private abbrev Certificate := List Entry

private def atEntry (T : List Piece) (r : Entry) : Piece :=
  rotate^[min r.2.1 3] (T.getD r.1 ((0, 0), (0, 0), (0, 0), (0, 0)))

private def Boundary (h w : ℕ) (y x : ℕ) (p : Piece) : Prop :=
  (y = 0 → p.1.1 = 0) ∧ (y + 1 = h → p.2.2.1.1 = 0) ∧
    (x = 0 → p.2.2.2.1 = 0) ∧ (x + 1 = w → p.2.1.1 = 0)

private def EntryOk (I : JigsawPuzzleInstance) (a : Entry) : Prop :=
  a.1 < I.1.length ∧ a.2.1 < 4 ∧ a.2.2.1 < I.2.1 ∧ a.2.2.2 < I.2.2 ∧
    Boundary I.2.1 I.2.2 a.2.2.1 a.2.2.2 (atEntry I.1 a)

private def PairOk (T : List Piece) (a b : Entry) : Prop :=
  let p := atEntry T a
  let q := atEntry T b
  (a.2.2 = b.2.2 → a.1 = b.1) ∧
    (a.2.2.1 = b.2.2.1 → a.2.2.2 + 1 = b.2.2.2 → Fits p.2.1 q.2.2.2) ∧
    (a.2.2.2 = b.2.2.2 → a.2.2.1 + 1 = b.2.2.1 → Fits p.2.2.1 q.1)

private def Valid (I : JigsawPuzzleInstance) (G : Certificate) : Prop :=
  WellFormed I ∧ G.length = I.2.1 * I.2.2 ∧ G.length = I.1.length ∧
    (G.map Prod.fst).Nodup ∧ (∀ a ∈ G, EntryOk I a) ∧ (∀ a ∈ G, ∀ b ∈ G, PairOk I.1 a b)

private instance instDecidableFits (e e' : Edge) : Decidable (Fits e e') := by
  unfold Fits
  infer_instance

private instance instDecidablePairOk (T : List Piece) (a b : Entry) : Decidable (PairOk T a b) := by
  dsimp only [PairOk]
  infer_instance

private instance instDecidableValid (I : JigsawPuzzleInstance) (G : Certificate) :
    Decidable (Valid I G) := by
  unfold Valid WellFormed EntryOk Boundary
  infer_instance

private def verify (z : JigsawPuzzleInstance × Certificate) : Bool := decide (Valid z.1 z.2)

-- The cap on the number of turns makes the lookup a choice between four fixed rotations,
-- even on records that fail the range check.
@[local fun_prop]
private theorem polyAtEntry {α : Type} [BitstringEncoding α] {T : α → List Piece} {r : α → Entry}
    (hT : PolyRaw T) (hr : PolyRaw r) : PolyRaw (fun a => atEntry (T a) (r a)) := by
  have turns (t : ℕ) (p : Piece) : rotate^[min t 3] p =
      if t = 0 then p else if t = 1 then rotate p else if t = 2 then rotate (rotate p)
      else rotate (rotate (rotate p)) := by
    split_ifs with h0 h1 h2
    · subst t; rfl
    · subst t; rfl
    · subst t; rfl
    · rw [min_eq_right (by omega)]
      rfl
  simp only [atEntry, turns, rotate]
  fun_prop

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  have nodup (l : List ℕ) : decide l.Nodup = decide (l.dedup = l) :=
    decide_eq_decide.mpr List.dedup_eq_self.symm
  simp only [Valid, WellFormed, EntryOk, Boundary, nodup, List.decide_forall_mem, Bool.decide_and]
  simp only [PairOk, Bool.decide_and, decide_implies, dite_eq_ite]
  simp only [Fits, Bool.decide_or, Bool.decide_and]
  fun_prop

/-! ### A passing certificate is exactly a solution -/

private theorem Valid.sound {I : JigsawPuzzleInstance} {G : Certificate} (h : Valid I G) :
    WellFormed I ∧ JigsawPuzzleFeasible I := by
  obtain ⟨T, H, W⟩ := I
  obtain ⟨hw, hbox, hpieces, hnd, he, hp⟩ := h
  let E (k : Fin G.length) : Entry := G.get k
  have mem (k : Fin G.length) : E k ∈ G := List.get_mem _ _
  have ok (k : Fin G.length) := he (E k) (mem k)
  let piece (k : Fin G.length) : Fin T.length := ⟨(E k).1, (ok k).1⟩
  let cell (k : Fin G.length) : Fin H × Fin W :=
    (⟨(E k).2.2.1, (ok k).2.2.1⟩, ⟨(E k).2.2.2, (ok k).2.2.2.1⟩)
  have pieceInj : Function.Injective piece := by
    intro k l hkl
    let hlen : G.length = (G.map Prod.fst).length := by simp
    apply (Fin.cast_inj hlen).1
    apply List.nodup_iff_injective_get.mp hnd
    simpa [E, piece] using congrArg Fin.val hkl
  have cellInj : Function.Injective cell := by
    intro k l hkl
    apply pieceInj
    apply Fin.ext
    exact (hp (E k) (mem k) (E l) (mem l)).1
      (congrArg (fun p : Fin H × Fin W => (p.1.val, p.2.val)) hkl)
  have hPiece : Function.Bijective piece :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨pieceInj, by simpa using hpieces⟩
  have hCell : Function.Bijective cell :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨cellInj, by simpa using hbox⟩
  let k := (Equiv.ofBijective cell hCell).symm
  let place := piece ∘ k
  let turns (p : Fin H × Fin W) : Fin 4 := ⟨(E (k p)).2.1, (ok (k p)).2.1⟩
  have hk (p : Fin H × Fin W) : cell (k p) = p := (Equiv.ofBijective cell hCell).apply_symm_apply p
  have row (p : Fin H × Fin W) : (E (k p)).2.2.1 = p.1.val := congrArg (Fin.val ∘ Prod.fst) (hk p)
  have col (p : Fin H × Fin W) : (E (k p)).2.2.2 = p.2.val := congrArg (Fin.val ∘ Prod.snd) (hk p)
  have placed_eq (p : Fin H × Fin W) : atEntry T (E (k p)) = placed (T, H, W) place turns p := by
    have ht := (ok (k p)).2.1
    rw [atEntry, min_eq_left (by omega), List.getD_eq_getElem _ _ (ok (k p)).1]
    rfl
  have relevant (p q : Fin H × Fin W) := hp (E (k p)) (mem (k p)) (E (k q)) (mem (k q))
  refine ⟨hw, place, hPiece.comp k.bijective, turns, ?_, ?_, ?_⟩
  · intro y x x' hx
    rw [← placed_eq, ← placed_eq]
    exact (relevant (y, x) (y, x')).2.1 (by rw [row, row]) (by simpa only [col] using hx.symm)
  · intro y y' x hy
    rw [← placed_eq, ← placed_eq]
    exact (relevant (y, x) (y', x)).2.2 (by rw [col, col]) (by simpa only [row] using hy.symm)
  · intro p
    have hb := (ok (k p)).2.2.2.2
    simpa only [Boundary, row, col, placed_eq] using hb

private theorem exists_valid {I : JigsawPuzzleInstance} (hw : WellFormed I)
    (hf : JigsawPuzzleFeasible I) : ∃ G, Valid I G := by
  obtain ⟨T, H, W⟩ := I
  obtain ⟨place, hp, turns, hH, hV, hB⟩ := hf
  let pos := (Equiv.ofBijective place hp).symm
  let E (j : Fin T.length) : Entry := (j, (turns (pos j)).val, (pos j).1.val, (pos j).2.val)
  have hPieces : H * W = T.length := by simpa using Fintype.card_of_bijective hp
  have horient (j : Fin T.length) : atEntry T (E j) = placed (T, H, W) place turns (pos j) := by
    have ht := (turns (pos j)).isLt
    have he : place (pos j) = j := (Equiv.ofBijective place hp).apply_symm_apply j
    unfold atEntry placed
    change rotate^[min (turns (pos j)).val 3] (T.getD j.val _) = _
    rw [he, min_eq_left (by omega), List.getD_eq_getElem _ _ j.isLt]
    rfl
  refine ⟨List.ofFn E, hw, by simpa using hPieces.symm, List.length_ofFn, ?_, ?_, ?_⟩
  · rw [List.map_ofFn, List.nodup_ofFn]
    exact Fin.val_injective
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨j.isLt, (turns (pos j)).isLt, (pos j).1.isLt, (pos j).2.isLt, ?_⟩
    simpa only [Boundary, E, horient] using hB (pos j)
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb
    -- Use the respective row or column equality only for the relevant neighboring pair.
    simp only [PairOk, horient]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have he : pos j = pos l := Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Fin.ext (congrArg Prod.snd h))
      exact congrArg Fin.val (pos.injective he)
    · intro hy hx
      have hy' : (pos j).1 = (pos l).1 := Fin.ext hy
      have h := hH (pos j).1 (pos j).2 (pos l).2 hx.symm
      rwa [show ((pos j).1, (pos l).2) = pos l from Prod.ext hy' rfl] at h
    · intro hx hy
      have hx' : (pos j).2 = (pos l).2 := Fin.ext hx
      have h := hV (pos j).1 (pos l).1 (pos j).2 hy.symm
      rwa [show ((pos l).1, (pos j).2) = pos l from Prod.ext rfl hx'] at h

private theorem length_certificate_le {I : JigsawPuzzleInstance} {G : Certificate}
    (hv : Valid I G) : (bitEncode G).length ≤ 16 * ((bitEncode I).length + 1) ^ 2 := by
  let i := bitEncode I
  have hT : I.1.length ≤ i.length :=
    (PolyRaw.length_le_encode_list I.1).trans (PolyRaw.length_encode_fst_le I)
  have hH : I.2.1 ≤ I.1.length := (Nat.le_mul_of_pos_right _ hv.1.2.1).trans
    (hv.2.1.symm.trans hv.2.2.1).le
  have hW : I.2.2 ≤ I.1.length := (Nat.le_mul_of_pos_left _ hv.1.1).trans
    (hv.2.1.symm.trans hv.2.2.1).le
  have size {n : ℕ} (hn : n < i.length) : n.size ≤ i.length :=
    Nat.size_le.2 (hn.trans (Nat.lt_two_pow_self (n := i.length)))
  have hEntry (r : Entry) (hr : r ∈ G) : (bitEncode r).length ≤ 7 * i.length + 7 := by
    obtain ⟨j, t, y, x⟩ := r
    obtain ⟨hj, ht, hy, hx, _⟩ := hv.2.2.2.2.1 _ hr
    dsimp only at hj ht hy hx
    have hJ := size (hj.trans_le hT)
    have hY := size (hy.trans_le (hH.trans hT))
    have hX := size (hx.trans_le (hW.trans hT))
    have hR : t.size ≤ 2 := Nat.size_le.2 (by omega)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have h := PolyRaw.length_encode_list_le G _ hEntry
  have hn := Nat.mul_le_mul_right (2 * (7 * i.length + 7) + 1) (hv.2.2.1.le.trans hT)
  exact h.trans (hn.trans (by nlinarith))

/-- **JIGSAW PUZZLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem jigsawPuzzle_mem_NP : jigsawPuzzleDec ∈ Cslib.Complexity.NP := by
  have cNat := polyCanonical_nat
  have dNat := polyDecodable_nat
  have cPair := polyCanonical_prod cNat cNat
  have dPair := polyDecodable_prod dNat dNat
  have cPiece : PolyCanonical Piece :=
    polyCanonical_prod cPair (polyCanonical_prod cPair (polyCanonical_prod cPair cPair))
  have dPiece : PolyDecodable Piece :=
    polyDecodable_prod dPair (polyDecodable_prod dPair (polyDecodable_prod dPair dPair))
  refine mem_NP_of_polyRaw (P := fun I => WellFormed I ∧ JigsawPuzzleFeasible I)
    (polyCanonical_prod (polyCanonical_list cPiece) cPair)
    (polyDecodable_prod (polyDecodable_list dPiece) dPair)
    (polyCanonical_list (polyCanonical_prod cNat (polyCanonical_prod cNat cPair)))
    (polyDecodable_list (polyDecodable_prod dNat (polyDecodable_prod dNat dPair)))
    ?_ polyVerify ?_ (Polynomial.C 16 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases h : bitDecode (α := JigsawPuzzleInstance) x <;> simp [jigsawPuzzleDec, h]
  · intro I G h
    exact Valid.sound (of_decide_eq_true h)
  · rintro I ⟨hw, hf⟩
    obtain ⟨G, hv⟩ := exists_valid hw hf
    exact ⟨G, decide_eq_true hv, by simpa using length_certificate_le hv⟩

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
