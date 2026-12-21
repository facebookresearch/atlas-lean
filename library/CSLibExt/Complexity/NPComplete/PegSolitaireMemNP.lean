/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PegSolitaireDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP

A certificate for an `n × n` board lists the indices `0, …, n - 1`, a number above them, and the
steps of a game: each step is a jump `(x, y, z)` and the board after it, and a last step with an
empty board marks the end and names, as its target `z`, the hole of the last peg.

The check `check i c` asks that the index list is `0, …, n - 1` (its `n` entries are below `n`
and increase), that every row of the board has `n` holes, and that each step is a jump from the
board before it: `x`, `y`, `z` are consecutive in a row or a column (a successor is a larger
index with no index strictly between), `z` is on the board, `x` and `y` carry pegs and `z` does
not, and the new board is the old one with `x` and `y` emptied and `z` filled, hole by hole along
the index list. At the end marker the board before it has a single peg, on the marker's `z`.
Coordinates are only compared, never added, and a game has fewer steps than the board has holes.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose game
  can end with one peg, and a well-formed solvable instance has a passing certificate, of at most
  `100 (|x| + 1)⁴` bits on an encoding `x` (`length_bitEncode_certificate`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq`
  relates it to `check`.
* `pegSolitaire_mem_NP`: PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PegSolitaire

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Positions of boards -/

/-- A jump `(x, y, z)` between holes `(row, column)`: the peg on `x` jumps over the peg on `y`
to `z`. -/
private abbrev Move := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- A step of a certificate: a jump and the board after it. -/
private abbrev Entry := Move × PegSolitaireInstance

/-- A certificate: the indices `0, …, n - 1`, a number above them, and the steps. -/
private abbrev Certificate := List ℕ × ℕ × List Entry

/-- The position of a board of side `n`: the holes `(r, c)` with `r, c < n` that carry a peg. -/
private def boardPos (n : ℕ) (B : PegSolitaireInstance) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun x => (B.getD x.1 []).getD x.2 false = true

/-- The cell of a board at a hole, `false` off the board. -/
private def cellB (B : PegSolitaireInstance) (p : ℕ × ℕ) : Bool := (B.getD p.1 []).getD p.2 false

/-- A board with `n` rows of `n` holes each. -/
private def Square (n : ℕ) (B : PegSolitaireInstance) : Prop :=
  B.length = n ∧ ∀ row ∈ B, row.length = n

private theorem mem_boardPos {n : ℕ} {B : PegSolitaireInstance} {p : ℕ × ℕ} :
    p ∈ boardPos n B ↔ p.1 < n ∧ p.2 < n ∧ cellB B p = true := by
  simp [boardPos, cellB, and_assoc]

private theorem lt_of_cellB {n : ℕ} {B : PegSolitaireInstance} (hB : Square n B) {p : ℕ × ℕ}
    (h : cellB B p = true) : p.1 < n ∧ p.2 < n := by
  unfold cellB at h
  by_cases h₁ : p.1 < B.length
  · rw [List.getD_eq_getElem _ _ h₁] at h
    have hr := hB.2 _ (List.getElem_mem h₁)
    by_cases h₂ : p.2 < B[p.1].length
    · exact ⟨hB.1 ▸ h₁, hr ▸ h₂⟩
    · rw [List.getD_eq_default B[p.1] false (by omega)] at h
      exact absurd h Bool.false_ne_true
  · rw [List.getD_eq_default B [] (by omega)] at h
    simp at h

private theorem mem_boardPos_iff {n : ℕ} {B : PegSolitaireInstance} (hB : Square n B)
    {p : ℕ × ℕ} : p ∈ boardPos n B ↔ cellB B p = true := by
  rw [mem_boardPos]
  exact ⟨fun h => h.2.2, fun h => ⟨(lt_of_cellB hB h).1, (lt_of_cellB hB h).2, h⟩⟩

/-! ### The check on decoded certificates -/

/-- `a + 1 = b`, read with the index list `I`: `a < b` and no index lies strictly between. -/
private def succB (I : List ℕ) (a b : ℕ) : Bool :=
  decide (a < b) && I.all fun m => !(decide (a < m) && decide (m < b))

/-- The coordinates satisfy `a₁ = b₁ = c₁`, and `a₂`, `b₂`, `c₂` are consecutive, in this order or
in the reverse order. -/
private def lineB (I : List ℕ) (a₁ a₂ b₁ b₂ c₁ c₂ : ℕ) : Bool :=
  decide (a₁ = b₁) && decide (b₁ = c₁) &&
    ((succB I a₂ b₂ && succB I b₂ c₂) || (succB I c₂ b₂ && succB I b₂ a₂))

/-- The holes of a jump are consecutive in one row or one column. -/
private def inLineB (I : List ℕ) (m : Move) : Bool :=
  lineB I m.1.1 m.1.2 m.2.1.1 m.2.1.2 m.2.2.1 m.2.2.2 ||
    lineB I m.1.2 m.1.1 m.2.1.2 m.2.1.1 m.2.2.2 m.2.2.1

/-- The cell `(r, c)` after the jump `m` from the board `P`: a peg on the target, none on the
source and on the jumped hole, and `P`'s cell elsewhere. -/
private def expectB (P : PegSolitaireInstance) (m : Move) (r c : ℕ) : Bool :=
  (decide (r = m.2.2.1) && decide (c = m.2.2.2)) ||
    (!(decide (r = m.1.1) && decide (c = m.1.2)) &&
      !(decide (r = m.2.1.1) && decide (c = m.2.1.2)) && cellB P (r, c))

/-- The board `Q` is the board `P` after the jump `m`, hole by hole along the index list `I`; in
particular `Q` has `|I|` rows of `|I|` holes. -/
private def updB (I : List ℕ) (P : PegSolitaireInstance) (m : Move) (Q : PegSolitaireInstance) :
    Bool :=
  decide (I.length = Q.length) && (I.zip Q).all fun p =>
    decide (I.length = p.2.length) && (I.zip p.2).all fun q => decide (q.2 = expectB P m p.1 q.1)

/-- The step `e` is a jump from the board `P`. -/
private def stepB (I : List ℕ) (P : PegSolitaireInstance) (e : Entry) : Bool :=
  inLineB I e.1 && decide (e.1.2.2.1 < I.length) && decide (e.1.2.2.2 < I.length) &&
    cellB P e.1.1 && cellB P e.1.2.1 && !cellB P e.1.2.2 && updB I P e.1 e.2

/-- The board `P` has a single peg, on the target `m.2.2` of the move `m`. -/
private def finalB (I : List ℕ) (P : PegSolitaireInstance) (m : Move) : Bool :=
  updB I [] m P && decide (m.2.2.1 < I.length) && decide (m.2.2.2 < I.length)

/-- Consecutive entries. An entry with an empty board marks the end: after it nothing is asked, and
at it the board before it has a single peg, on its target; any other entry is a jump from the
board before it. -/
private def pairB (I : List ℕ) (prev cur : Entry) : Bool :=
  prev.2.isEmpty || if cur.2.isEmpty then finalB I prev.2 cur.1 else stepB I prev.2 cur

/-- The move of the starting entry, which is not a jump. -/
private def startMove : Move := ((0, 0), (0, 1), (0, 0))

/-- The check of a certificate `(I, s, E)` against a decoded instance `i`. -/
private def check (i : PegSolitaireInstance) (c : Certificate) : Bool :=
  (decide (c.1.length = i.length) && (c.1.zip i).all fun _ => true) &&
    c.1.all (fun e => decide (e < i.length)) &&
    (decide (c.1.length = (c.1.tail ++ [c.2.1]).length) &&
      (c.1.zip (c.1.tail ++ [c.2.1])).all fun p => decide (p.1 < p.2)) &&
    i.all (fun row => decide (c.1.length = row.length) && (c.1.zip row).all fun _ => true) &&
    (decide (((startMove, i) :: c.2.2).length = (c.2.2 ++ [(startMove, i)]).length) &&
      (((startMove, i) :: c.2.2).zip (c.2.2 ++ [(startMove, i)])).all fun p =>
        pairB c.1 p.1 p.2)

/-! ### Soundness -/

/-- An increasing list of `n` numbers below `n` is `0, …, n - 1`. -/
private theorem eq_range_of_zip_tail {I : List ℕ} {n s : ℕ} (hl : I.length = n)
    (hlt : ∀ e ∈ I, e < n) (hc : ∀ p ∈ I.zip (I.tail ++ [s]), p.1 < p.2) :
    I = List.range n := by
  have hchain : I.IsChain (· < ·) := List.isChain_iff_getElem.2 fun k hk => by
    have hk' : k < (I.zip (I.tail ++ [s])).length := by simp; omega
    have := hc _ (List.getElem_mem hk')
    rwa [List.getElem_zip, List.getElem_append_left (by simp; omega), List.getElem_tail] at this
  have hp := hchain.pairwise
  have hnd : I.Nodup := hp.imp fun h => Nat.ne_of_lt h
  have hfin : I.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simpa using hlt e (List.mem_toFinset.1 he)
    · rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hl]
  have hs := (List.toFinset_sort (· ≤ ·) hnd).2 (hp.imp le_of_lt)
  rw [← hs, hfin, Finset.sort_range]

/-- Every pair of `(0, …, n - 1)` zipped with a list of length `n` is an index and its entry. -/
private theorem forall_zip_range {α : Type} {n : ℕ} {L : List α} (hn : L.length = n)
    {f : ℕ × α → Prop} (h : ∀ p ∈ (List.range n).zip L, f p) (r : ℕ) (hr : r < L.length) :
    f (r, L[r]) := by
  subst hn
  refine h _ (List.mem_iff_getElem.2 ⟨r, by simpa using hr, ?_⟩)
  simp

private theorem forall_zip_range_of {α : Type} {n : ℕ} {L : List α} (hn : L.length = n)
    {f : ℕ × α → Prop} (h : ∀ (r : ℕ) (hr : r < L.length), f (r, L[r])) :
    ∀ p ∈ (List.range n).zip L, f p := by
  subst hn
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
  simp only [List.length_zip, List.length_range, Nat.min_self] at hk
  simpa using h k hk

private theorem updB_sound {n : ℕ} {P : PegSolitaireInstance} {m : Move}
    {Q : PegSolitaireInstance} (h : updB (List.range n) P m Q = true) :
    Square n Q ∧ ∀ r < n, ∀ c < n, cellB Q (r, c) = expectB P m r c := by
  simp only [updB, List.length_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    at h
  obtain ⟨hl, hall⟩ := h
  have hrow := forall_zip_range hl.symm hall
  refine ⟨⟨hl.symm, fun row hrw => ?_⟩, fun r hr c hc => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hrw
    exact (hrow r hr).1.symm
  · have hr' : r < Q.length := hl ▸ hr
    obtain ⟨hlen, hcells⟩ := hrow r hr'
    have hc' : c < Q[r].length := hlen ▸ hc
    have := forall_zip_range hlen.symm hcells c hc'
    rw [cellB, List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hc']
    exact this

private theorem succB_sound {n a b : ℕ} (h : succB (List.range n) a b = true) (hb : b < n) :
    a + 1 = b := by
  simp only [succB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_imp, decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  obtain ⟨hab, hm⟩ := h
  by_contra hne
  exact hm (a + 1) (by omega) (by omega) (by omega)

private theorem lineB_sound {n a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (h : lineB (List.range n) a₁ a₂ b₁ b₂ c₁ c₂ = true) (ha : a₂ < n) (hb : b₂ < n)
    (hc : c₂ < n) :
    a₁ = b₁ ∧ b₁ = c₁ ∧ ((a₂ + 1 = b₂ ∧ b₂ + 1 = c₂) ∨ (c₂ + 1 = b₂ ∧ b₂ + 1 = a₂)) := by
  simp only [lineB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃ | h₃⟩ := h
  · exact ⟨h₁, h₂, Or.inl ⟨succB_sound h₃.1 hb, succB_sound h₃.2 hc⟩⟩
  · exact ⟨h₁, h₂, Or.inr ⟨succB_sound h₃.1 hb, succB_sound h₃.2 ha⟩⟩

private theorem inLine_of_inLineB {n : ℕ} {x y z : ℕ × ℕ}
    (h : inLineB (List.range n) (x, y, z) = true) (hx : x.1 < n ∧ x.2 < n)
    (hy : y.1 < n ∧ y.2 < n) (hz : z.1 < n ∧ z.2 < n) : InLine x y z := by
  simp only [inLineB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (lineB_sound h hx.2 hy.2 hz.2)
  · exact Or.inr (lineB_sound h hx.1 hy.1 hz.1)

private theorem stepB_sound {n : ℕ} {P : PegSolitaireInstance} (hP : Square n P) {e : Entry}
    (h : stepB (List.range n) P e = true) :
    Jump n (boardPos n P) (boardPos n e.2) ∧ Square n e.2 := by
  obtain ⟨⟨x, y, z⟩, Q⟩ := e
  simp only [stepB, List.length_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    at h
  obtain ⟨⟨⟨⟨⟨⟨hline, hz₁⟩, hz₂⟩, hx⟩, hy⟩, hzP⟩, hupd⟩ := h
  obtain ⟨hQ, hcell⟩ := updB_sound hupd
  have hxb := lt_of_cellB hP hx
  have hyb := lt_of_cellB hP hy
  refine ⟨⟨x, y, z, inLine_of_inLineB hline hxb hyb ⟨hz₁, hz₂⟩, hz₁, hz₂,
    (mem_boardPos_iff hP).2 hx, (mem_boardPos_iff hP).2 hy, ?_, ?_⟩, hQ⟩
  · rw [mem_boardPos_iff hP, hzP]
    exact Bool.false_ne_true
  · ext ⟨r, c⟩
    simp only [Finset.mem_insert, Finset.mem_erase, mem_boardPos]
    by_cases hb : r < n ∧ c < n
    · rw [hcell r hb.1 c hb.2]
      simp only [expectB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq, Prod.ext_iff]
      constructor
      · rintro ⟨-, -, h | ⟨⟨h₁, h₂⟩, h₃⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨by tauto, by tauto, hb.1, hb.2, h₃⟩
      · rintro (h | ⟨h₁, h₂, -, -, h₃⟩)
        · exact ⟨hb.1, hb.2, Or.inl h⟩
        · exact ⟨hb.1, hb.2, Or.inr ⟨⟨by tauto, by tauto⟩, h₃⟩⟩
    · constructor
      · rintro ⟨h₁, h₂, -⟩
        exact absurd ⟨h₁, h₂⟩ hb
      · rintro (h | ⟨-, -, h₁, h₂, -⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          exact absurd ⟨hz₁, hz₂⟩ hb
        · exact absurd ⟨h₁, h₂⟩ hb

private theorem finalB_sound {n : ℕ} {P : PegSolitaireInstance} {m : Move}
    (h : finalB (List.range n) P m = true) : (boardPos n P).card = 1 := by
  simp only [finalB, List.length_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hupd, hz₁⟩, hz₂⟩ := h
  obtain ⟨-, hcell⟩ := updB_sound hupd
  rw [Finset.card_eq_one]
  refine ⟨m.2.2, ?_⟩
  ext ⟨r, c⟩
  simp only [mem_boardPos, Finset.mem_singleton]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    rw [hcell r h₁ c h₂] at h₃
    simp only [expectB, cellB, List.getD_nil, Bool.and_false, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq] at h₃
    exact Prod.ext h₃.1 h₃.2
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    refine ⟨hz₁, hz₂, ?_⟩
    rw [hcell _ hz₁ _ hz₂]
    simp [expectB]

private theorem isEmpty_of_square {n : ℕ} (hn : 0 < n) {B : PegSolitaireInstance}
    (hB : Square n B) : B.isEmpty = false := by
  cases B with
  | nil => exact absurd hB.1 (by simp only [List.length_nil]; omega)
  | cons _ _ => rfl

private theorem startMove_not_pairB {n : ℕ} (hn : 0 < n) (I : List ℕ) (m : Move)
    {B i : PegSolitaireInstance} (hB : Square n B) (hi : Square n i) :
    pairB I (m, B) (startMove, i) = false := by
  simp only [pairB, isEmpty_of_square hn hB, isEmpty_of_square hn hi, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]
  simp [startMove, stepB, inLineB, lineB, succB]

/-- **Soundness of the chain.** Passing entries from a square board reached from the initial
position lead to a position with a single peg. -/
private theorem chain_sound {n : ℕ} (hn : 0 < n) {i : PegSolitaireInstance} (hi : Square n i) :
    ∀ (E : List Entry) (m : Move) (B : PegSolitaireInstance), Square n B →
      Relation.ReflTransGen (Jump n) (boardPos n i) (boardPos n B) →
      (∀ p ∈ ((m, B) :: E).zip (E ++ [(startMove, i)]), pairB (List.range n) p.1 p.2 = true) →
      ∃ Q, Relation.ReflTransGen (Jump n) (boardPos n i) Q ∧ Q.card = 1
  | [], m, B, hB, _, h => by
    have := h ((m, B), (startMove, i)) (by simp)
    rw [startMove_not_pairB hn _ _ hB hi] at this
    exact absurd this Bool.false_ne_true
  | e :: E, m, B, hB, hr, h => by
    have h₁ := h ((m, B), e) (by simp)
    have h₂ : ∀ p ∈ (e :: E).zip (E ++ [(startMove, i)]), pairB (List.range n) p.1 p.2 = true :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [pairB, isEmpty_of_square hn hB, Bool.false_or] at h₁
    by_cases he : e.2.isEmpty = true
    · simp only [he, ↓reduceIte] at h₁
      exact ⟨boardPos n B, hr, finalB_sound h₁⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h₁
      obtain ⟨hj, hQ⟩ := stepB_sound hB h₁
      exact chain_sound hn hi E e.1 e.2 hQ (hr.tail hj) h₂

/-- **Soundness.** A passing certificate gives a well-formed instance whose game can end with a
single peg. -/
private theorem check_sound {i : PegSolitaireInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PegSolitaireFeasible i := by
  obtain ⟨I, s, E⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hl, -⟩, hlt⟩, hlen, hinc⟩, hrows⟩, -, hpairs⟩ := h
  have hw : WellFormed i := fun row hrow => ((hrows row hrow).1).symm.trans hl
  have hI : I = List.range (size i) := eq_range_of_zip_tail hl hlt fun p hp => hinc p hp
  subst hI
  have hn : 0 < size i := by
    simp only [List.length_range, List.length_append, List.length_tail, List.length_singleton]
      at hlen
    omega
  refine ⟨hw, chain_sound hn ⟨rfl, hw⟩ E startMove i ⟨rfl, hw⟩ Relation.ReflTransGen.refl ?_⟩
  exact fun p hp => hpairs p hp

/-! ### Completeness -/

/-- The board of side `n` whose pegs are the holes of `S`. -/
private def boardOf (n : ℕ) (S : Finset (ℕ × ℕ)) : PegSolitaireInstance :=
  (List.range n).map fun r => (List.range n).map fun c => decide ((r, c) ∈ S)

private theorem square_boardOf (n : ℕ) (S : Finset (ℕ × ℕ)) : Square n (boardOf n S) := by
  refine ⟨by simp [boardOf], fun row hrow => ?_⟩
  simp only [boardOf, List.mem_map, List.mem_range] at hrow
  obtain ⟨r, -, rfl⟩ := hrow
  simp

private theorem cellB_boardOf {n : ℕ} {S : Finset (ℕ × ℕ)} {r c : ℕ} (hr : r < n) (hc : c < n) :
    cellB (boardOf n S) (r, c) = decide ((r, c) ∈ S) := by
  simp [cellB, boardOf, hr, hc]

private theorem boardPos_boardOf {n : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ∀ p ∈ S, p.1 < n ∧ p.2 < n) : boardPos n (boardOf n S) = S := by
  ext ⟨r, c⟩
  rw [mem_boardPos]
  constructor
  · rintro ⟨hr, hc, h⟩
    rw [cellB_boardOf hr hc] at h
    simpa using h
  · intro h
    obtain ⟨hr, hc⟩ := hS _ h
    exact ⟨hr, hc, by rw [cellB_boardOf hr hc]; simpa using h⟩

private theorem cellB_of_boardPos {n : ℕ} {B : PegSolitaireInstance} {S : Finset (ℕ × ℕ)}
    (hS : boardPos n B = S) {r c : ℕ} (hr : r < n) (hc : c < n) :
    cellB B (r, c) = decide ((r, c) ∈ S) := by
  subst hS
  cases hb : cellB B (r, c) <;> simp [mem_boardPos, hr, hc, hb]

private theorem succB_complete (I : List ℕ) {a b : ℕ} (h : a + 1 = b) : succB I a b = true := by
  subst h
  simp only [succB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, fun m _ => by omega⟩

private theorem lineB_complete (I : List ℕ) {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (h : a₁ = b₁ ∧ b₁ = c₁ ∧ ((a₂ + 1 = b₂ ∧ b₂ + 1 = c₂) ∨ (c₂ + 1 = b₂ ∧ b₂ + 1 = a₂))) :
    lineB I a₁ a₂ b₁ b₂ c₁ c₂ = true := by
  obtain ⟨h₁, h₂, h₃ | h₃⟩ := h <;>
    simp [lineB, h₁, h₂, succB_complete I h₃.1, succB_complete I h₃.2]

private theorem inLineB_complete (I : List ℕ) {x y z : ℕ × ℕ} (h : InLine x y z) :
    inLineB I (x, y, z) = true := by
  simp only [inLineB, Bool.or_eq_true]
  rcases h with h | h
  · exact Or.inl (lineB_complete I h)
  · exact Or.inr (lineB_complete I h)

private theorem ne_of_inLine {x y z : ℕ × ℕ} (h : InLine x y z) : x ≠ y := by
  intro hxy
  simp [InLine, hxy] at h

private theorem updB_complete {n : ℕ} {P : PegSolitaireInstance} {m : Move}
    {Q : PegSolitaireInstance} (hQ : Square n Q)
    (h : ∀ r < n, ∀ c < n, cellB Q (r, c) = expectB P m r c) :
    updB (List.range n) P m Q = true := by
  obtain ⟨hl, hrows⟩ := hQ
  simp only [updB, List.length_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hl.symm, forall_zip_range_of hl fun r hr => ?_⟩
  have hlen := hrows _ (List.getElem_mem hr)
  refine ⟨hlen.symm, forall_zip_range_of hlen fun c hc => ?_⟩
  have := h r (hl ▸ hr) c (hlen ▸ hc)
  rwa [cellB, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc] at this

private theorem stepB_complete {n : ℕ} {B : PegSolitaireInstance} {S : Finset (ℕ × ℕ)}
    (hB : Square n B) (hS : boardPos n B = S) {x y z : ℕ × ℕ} (hline : InLine x y z)
    (hz₁ : z.1 < n) (hz₂ : z.2 < n) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S) :
    stepB (List.range n) B ((x, y, z), boardOf n (insert z ((S.erase x).erase y))) = true := by
  have hxB : cellB B x = true := (mem_boardPos_iff hB).1 (hS ▸ hx)
  have hyB : cellB B y = true := (mem_boardPos_iff hB).1 (hS ▸ hy)
  have hzB : cellB B z = false := by
    cases h : cellB B z
    · rfl
    · exact absurd (hS ▸ (mem_boardPos_iff hB).2 h) hz
  simp only [stepB, List.length_range, inLineB_complete _ hline, hz₁, hz₂, hxB, hyB, hzB,
    decide_true, Bool.true_and, Bool.not_false]
  refine updB_complete (square_boardOf n _) fun r hr c hc => ?_
  rw [cellB_boardOf hr hc, expectB, cellB_of_boardPos hS hr hc]
  apply Bool.eq_iff_iff.2
  simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.ext_iff, decide_eq_true_eq,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  tauto

private theorem finalB_complete {n : ℕ} {B : PegSolitaireInstance} (hB : Square n B)
    {f : ℕ × ℕ} (hf : boardPos n B = {f}) : finalB (List.range n) B (f, f, f) = true := by
  have hfb := mem_boardPos.1 (hf ▸ Finset.mem_singleton_self f : f ∈ boardPos n B)
  simp only [finalB, List.length_range, hfb.1, hfb.2.1, decide_true, Bool.and_true]
  refine updB_complete hB fun r hr c hc => ?_
  rw [cellB_of_boardPos hf hr hc, expectB]
  simp [cellB, Prod.ext_iff]

/-- An entry whose holes are below `n` and whose board is square of side `n` or empty. -/
private def EntryOk (n : ℕ) (e : Entry) : Prop :=
  (e.1.1.1 < n ∧ e.1.1.2 < n) ∧ (e.1.2.1.1 < n ∧ e.1.2.1.2 < n) ∧
    (e.1.2.2.1 < n ∧ e.1.2.2.2 < n) ∧ (Square n e.2 ∨ e.2 = [])

/-- **Completeness of the chain.** A game from a position to a single peg gives passing
entries, at most one per peg. -/
private theorem chain_complete {n : ℕ} (hn : 0 < n) {i : PegSolitaireInstance}
    {Q : Finset (ℕ × ℕ)} (hQ : Q.card = 1) {S : Finset (ℕ × ℕ)}
    (hr : Relation.ReflTransGen (Jump n) S Q) :
    (∀ p ∈ S, p.1 < n ∧ p.2 < n) → ∀ (m : Move) (B : PegSolitaireInstance),
      Square n B → boardPos n B = S →
      ∃ E : List Entry,
        (∀ p ∈ ((m, B) :: E).zip (E ++ [(startMove, i)]), pairB (List.range n) p.1 p.2 = true) ∧
        E.length ≤ S.card ∧ ∀ e ∈ E, EntryOk n e := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hS m B hB hBS
    obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 hQ
    have hf := hS f (Finset.mem_singleton_self f)
    refine ⟨[((f, f, f), [])], fun p hp => ?_, by simp, fun e he => ?_⟩
    · simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [pairB, isEmpty_of_square hn hB, List.isEmpty_nil, Bool.false_or, ↓reduceIte]
        exact finalB_complete hB hBS
      · simp [pairB]
    · rw [List.mem_singleton] at he
      subst he
      exact ⟨hf, hf, hf, Or.inr rfl⟩
  | @head S T hj _ ih =>
    intro hS m B hB hBS
    obtain ⟨x, y, z, hline, hz₁, hz₂, hx, hy, hz, rfl⟩ := hj
    have hS' : ∀ p ∈ insert z ((S.erase x).erase y), p.1 < n ∧ p.2 < n := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨hz₁, hz₂⟩
      · exact hS p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hxy := ne_of_inLine hline
    obtain ⟨E, hE, hlen, hok⟩ := ih hS' (x, y, z) _ (square_boardOf n _) (boardPos_boardOf hS')
    refine ⟨((x, y, z), boardOf n (insert z ((S.erase x).erase y))) :: E, fun p hp => ?_, ?_,
      fun e he => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · simp only [pairB, isEmpty_of_square hn hB, isEmpty_of_square hn (square_boardOf n _),
          Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact stepB_complete hB hBS hline hz₁ hz₂ hx hy hz
      · exact hE p hp
    · have hy' : y ∈ S.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
      have hz' : z ∉ (S.erase x).erase y := fun h => hz (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase h))
      have h2 : 1 < S.card := Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
      rw [Finset.card_insert_of_notMem hz', Finset.card_erase_of_mem hy',
        Finset.card_erase_of_mem hx] at hlen
      simp only [List.length_cons]
      omega
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hS x hx, hS y hy, ⟨hz₁, hz₂⟩, Or.inl (square_boardOf n _)⟩
      · exact hok e he

private theorem zip_range_tail (n : ℕ) :
    ∀ p ∈ (List.range n).zip ((List.range n).tail ++ [n]), p.1 < p.2 := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
  simp only [List.length_zip, List.length_range, List.length_append, List.length_tail,
    List.length_singleton] at hk
  simp only [List.getElem_zip, List.getElem_range]
  by_cases hk' : k < n - 1
  · rw [List.getElem_append_left (by simpa using hk')]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp
    omega

private theorem eq_of_reach_zero {i : PegSolitaireInstance} {Q : Finset (ℕ × ℕ)}
    (h : Relation.ReflTransGen (Jump 0) (initial i) Q) : Q = initial i := by
  induction h with
  | refl => rfl
  | tail _ hj _ =>
    obtain ⟨x, y, z, -, hz, -⟩ := hj
    exact absurd hz (Nat.not_lt_zero _)

/-- **Completeness.** A well-formed instance whose game can end with a single peg has a passing
certificate: the indices, the side `n` and at most `n²` entries with holes below `n` and square
boards of side `n` or empty boards. -/
private theorem check_complete {i : PegSolitaireInstance} (hw : WellFormed i)
    (hf : PegSolitaireFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.1 = List.range (size i) ∧ c.2.1 = size i ∧
      c.2.2.length ≤ size i ^ 2 ∧ ∀ e ∈ c.2.2, EntryOk (size i) e := by
  obtain ⟨Q, hr, hQ⟩ := hf
  have hsq : Square (size i) i := ⟨rfl, hw⟩
  have hS : ∀ p ∈ initial i, p.1 < size i ∧ p.2 < size i := fun p hp =>
    ⟨(mem_boardPos.1 hp).1, (mem_boardPos.1 hp).2.1⟩
  have hn : 0 < size i := by
    by_contra h0
    have h0 : size i = 0 := by omega
    rw [h0] at hr
    have hQi := eq_of_reach_zero hr
    have he : initial i = ∅ := by
      ext p
      simp [initial, h0]
    rw [hQi, he] at hQ
    exact absurd hQ (by simp)
  obtain ⟨E, hE, hlen, hok⟩ := chain_complete (i := i) hn hQ hr hS startMove i hsq rfl
  have hcard : (initial i).card ≤ size i ^ 2 := by
    calc (initial i).card ≤ (Finset.range (size i) ×ˢ Finset.range (size i)).card :=
          Finset.card_filter_le _ _
      _ = size i ^ 2 := by simp [sq]
  refine ⟨(List.range (size i), size i, E), ?_, rfl, rfl, hlen.trans hcard, hok⟩
  simp only [check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true List.length_range, List.all_eq_true.2 fun _ _ => rfl⟩,
    List.all_eq_true.2 fun e he => decide_eq_true (List.mem_range.1 he)⟩,
    decide_eq_true (by simp; omega),
    List.all_eq_true.2 fun p hp => decide_eq_true (zip_range_tail _ p hp)⟩,
    List.all_eq_true.2 fun row hrow => ?_⟩, decide_eq_true (by simp),
    List.all_eq_true.2 fun p hp => hE p hp⟩
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true (List.length_range.trans (hw row hrow).symm),
    List.all_eq_true.2 fun _ _ => rfl⟩

/-! ### The check on raw bit strings -/

/-- The index `m` does not lie strictly between `a` and `b`, read on `c = delimit a ++ b`. -/
private def betweenRaw (c m : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame c) < decodeNat m) &&
    decide (decodeNat m < decodeNat (afterFrame c)))

/-- `a + 1 = b`, read with the raw index list `I`. -/
private def succRaw (I a b : List Bool) : Bool :=
  decide (decodeNat a < decodeNat b) && allF betweenRaw (delimit a ++ b) I

/-- `lineB`, read on raw coordinates. -/
private def lineRaw (I a₁ a₂ b₁ b₂ c₁ c₂ : List Bool) : Bool :=
  decide (decodeNat a₁ = decodeNat b₁) && decide (decodeNat b₁ = decodeNat c₁) &&
    ((succRaw I a₂ b₂ && succRaw I b₂ c₂) || (succRaw I c₂ b₂ && succRaw I b₂ a₂))

/-- `inLineB`, read on a raw move `delimit x ++ delimit y ++ z`. -/
private def inLineRaw (I m : List Bool) : Bool :=
  lineRaw I (firstFrame (firstFrame m)) (afterFrame (firstFrame m))
      (firstFrame (firstFrame (afterFrame m))) (afterFrame (firstFrame (afterFrame m)))
      (firstFrame (afterFrame (afterFrame m))) (afterFrame (afterFrame (afterFrame m))) ||
    lineRaw I (afterFrame (firstFrame m)) (firstFrame (firstFrame m))
      (afterFrame (firstFrame (afterFrame m))) (firstFrame (firstFrame (afterFrame m)))
      (afterFrame (afterFrame (afterFrame m))) (firstFrame (afterFrame (afterFrame m)))

/-- The cell of the raw board `P` at the raw hole `p`, `false` off the board. -/
private def cellRaw (P p : List Bool) : Bool :=
  frameLt (firstFrame p) P && frameLt (afterFrame p) (frameAt (firstFrame p) P) &&
    (frameAt (afterFrame p) (frameAt (firstFrame p) P)).headD false

/-- `expectB`, read on raw arguments. -/
private def expectRaw (P m r c : List Bool) : Bool :=
  (decide (decodeNat r = decodeNat (firstFrame (afterFrame (afterFrame m)))) &&
      decide (decodeNat c = decodeNat (afterFrame (afterFrame (afterFrame m))))) ||
    (!(decide (decodeNat r = decodeNat (firstFrame (firstFrame m))) &&
        decide (decodeNat c = decodeNat (afterFrame (firstFrame m)))) &&
      !(decide (decodeNat r = decodeNat (firstFrame (firstFrame (afterFrame m)))) &&
        decide (decodeNat c = decodeNat (afterFrame (firstFrame (afterFrame m))))) &&
      cellRaw P (delimit r ++ c))

/-- The cell `b` at the column `c` of the row `r` after the move `m` from the board `P`, read on
`delimit r ++ delimit P ++ m`. -/
private def cellOkRaw (k c b : List Bool) : Bool :=
  decide (b.headD false =
    expectRaw (firstFrame (afterFrame k)) (afterFrame (afterFrame k)) (firstFrame k) c)

/-- The row `row` at the index `r` after the move `m` from the board `P`, read on
`delimit I ++ delimit P ++ m`. -/
private def rowOkRaw (k r row : List Bool) : Bool :=
  all2 cellOkRaw (delimit r ++ afterFrame k) (firstFrame k) row

/-- `updB`, read on raw arguments. -/
private def updRaw (I P m Q : List Bool) : Bool :=
  all2 rowOkRaw (delimit I ++ (delimit P ++ m)) I Q

/-- `stepB`, read on a raw entry `e = delimit m ++ Q`. -/
private def stepRaw (I P e : List Bool) : Bool :=
  inLineRaw I (firstFrame e) &&
    frameLt (firstFrame (afterFrame (afterFrame (firstFrame e)))) I &&
    frameLt (afterFrame (afterFrame (afterFrame (firstFrame e)))) I &&
    cellRaw P (firstFrame (firstFrame e)) && cellRaw P (firstFrame (afterFrame (firstFrame e))) &&
    !cellRaw P (afterFrame (afterFrame (firstFrame e))) &&
    updRaw I P (firstFrame e) (afterFrame e)

/-- `finalB`, read on raw arguments. -/
private def finalRaw (I P m : List Bool) : Bool :=
  updRaw I [] m P && frameLt (firstFrame (afterFrame (afterFrame m))) I &&
    frameLt (afterFrame (afterFrame (afterFrame m))) I

/-- `pairB`, read on raw entries. -/
private def pairRaw (I prev cur : List Bool) : Bool :=
  !frameLt [] (afterFrame prev) ||
    if !frameLt [] (afterFrame cur) then finalRaw I (afterFrame prev) (firstFrame cur)
    else stepRaw I (afterFrame prev) cur

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (firstFrame w) x && allF (fun X e => frameLt e X) x (firstFrame w) &&
    all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] (firstFrame w)
      (afterFrame (firstFrame w) ++ delimit (firstFrame (afterFrame w))) &&
    allF (fun I row => all2 (fun _ _ _ => true) [] I row) (firstFrame w) x &&
    all2 pairRaw (firstFrame w)
      (delimit (delimit (bitEncode startMove) ++ x) ++ afterFrame (afterFrame w))
      (afterFrame (afterFrame w) ++ delimit (delimit (bitEncode startMove) ++ x))

/-! ### The raw check reads the decoded check -/

/-- After its first frame, a raw list decodes to the tail of its value. -/
private theorem decode_afterFrame {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode x = some l) : bitDecode (α := List α) (afterFrame x) = some l.tail := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => rfl
  | cons _ hrest =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hrest

/-- Appending a frame to a raw list appends its value. -/
private theorem decode_append_delimit {α : Type} [BitstringEncoding α] {x p : List Bool}
    {l : List α} {a : α} (hx : bitDecode x = some l) (hp : bitDecode p = some a) :
    bitDecode (x ++ delimit p) = some (l ++ [a]) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have he : (bs.map delimit).flatten ++ delimit p = ((bs ++ [p]).map delimit).flatten := by simp
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
  simp [hp]

/-- A raw board has no row below the index `0` exactly when the decoded board is empty. -/
private theorem not_frameLt_nil {Bw : List Bool} {B : PegSolitaireInstance}
    (h : bitDecode Bw = some B) : (!frameLt [] Bw) = B.isEmpty := by
  rw [frameLt_decode h]
  cases B <;> rfl

private theorem decode_coord {pw : List Bool} {p : ℕ × ℕ} (h : bitDecode pw = some p) :
    decodeNat (firstFrame pw) = p.1 ∧ decodeNat (afterFrame pw) = p.2 := by
  obtain ⟨q, r, rfl, hq, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  rw [firstFrame_delimit, afterFrame_delimit]
  exact ⟨Option.some.inj hq, Option.some.inj hr⟩

private theorem decode_move {mw : List Bool} {m : Move} (h : bitDecode mw = some m) :
    bitDecode (α := ℕ × ℕ) (firstFrame mw) = some m.1 ∧
      bitDecode (α := ℕ × ℕ) (firstFrame (afterFrame mw)) = some m.2.1 ∧
      bitDecode (α := ℕ × ℕ) (afterFrame (afterFrame mw)) = some m.2.2 := by
  obtain ⟨x, y, z⟩ := m
  obtain ⟨hx, hyz⟩ := decode_pair_fields h
  obtain ⟨hy, hz⟩ := decode_pair_fields hyz
  exact ⟨hx, hy, hz⟩

private theorem succRaw_eq {Iw : List Bool} {I : List ℕ} (hI : bitDecode Iw = some I)
    (a b : List Bool) : succRaw Iw a b = succB I (decodeNat a) (decodeNat b) := by
  unfold succRaw succB
  rw [allF_decode hI (Q := fun m => !(decide (decodeNat a < m) && decide (m < decodeNat b)))
    fun mw m hm => by
      simp only [betweenRaw, firstFrame_delimit, afterFrame_delimit,
        (Option.some.inj hm : decodeNat mw = m)]]

private theorem inLineRaw_eq {Iw : List Bool} {I : List ℕ} (hI : bitDecode Iw = some I)
    {mw : List Bool} {m : Move} (hm : bitDecode mw = some m) : inLineRaw Iw mw = inLineB I m := by
  obtain ⟨hx, hy, hz⟩ := decode_move hm
  obtain ⟨hx₁, hx₂⟩ := decode_coord hx
  obtain ⟨hy₁, hy₂⟩ := decode_coord hy
  obtain ⟨hz₁, hz₂⟩ := decode_coord hz
  simp only [inLineRaw, inLineB, lineRaw, lineB, succRaw_eq hI, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂]

private theorem cellRaw_eq {Pw : List Bool} {P : PegSolitaireInstance}
    (hP : bitDecode Pw = some P) (pw : List Bool) :
    cellRaw Pw pw = cellB P (decodeNat (firstFrame pw), decodeNat (afterFrame pw)) := by
  unfold cellRaw cellB
  rw [frameLt_decode hP]
  by_cases h₁ : decodeNat (firstFrame pw) < P.length
  · have hrow := frameAt_decode hP h₁
    rw [frameLt_decode hrow, List.getD_eq_getElem _ _ h₁]
    by_cases h₂ : decodeNat (afterFrame pw) < P[decodeNat (firstFrame pw)].length
    · rw [bool_eq_of_decode (frameAt_decode hrow h₂), List.getD_eq_getElem _ _ h₂]
      simp [h₁, h₂]
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [h₁, h₂]
  · rw [List.getD_eq_default P [] (by omega)]
    simp [h₁]

private theorem expectRaw_eq {Pw mw : List Bool} {P : PegSolitaireInstance} {m : Move}
    (hP : bitDecode Pw = some P) (hm : bitDecode mw = some m) (r c : List Bool) :
    expectRaw Pw mw r c = expectB P m (decodeNat r) (decodeNat c) := by
  obtain ⟨hx, hy, hz⟩ := decode_move hm
  obtain ⟨hx₁, hx₂⟩ := decode_coord hx
  obtain ⟨hy₁, hy₂⟩ := decode_coord hy
  obtain ⟨hz₁, hz₂⟩ := decode_coord hz
  simp only [expectRaw, expectB, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, cellRaw_eq hP, firstFrame_delimit,
    afterFrame_delimit]

private theorem updRaw_eq {Iw Pw mw Qw : List Bool} {I : List ℕ} {P Q : PegSolitaireInstance}
    {m : Move} (hI : bitDecode Iw = some I) (hP : bitDecode Pw = some P)
    (hm : bitDecode mw = some m) (hQ : bitDecode Qw = some Q) :
    updRaw Iw Pw mw Qw = updB I P m Q := by
  unfold updRaw updB
  refine all2_decode hI hQ (Q := fun r row =>
    decide (I.length = row.length) && (I.zip row).all fun q => decide (q.2 = expectB P m r q.1))
    fun rw roww r row hr hrow => ?_
  unfold rowOkRaw
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [all2_decode hI hrow (Q := fun c b => decide (b = expectB P m (decodeNat rw) c))
    fun cw bw c b hc hb => by
    simp only [cellOkRaw, firstFrame_delimit, afterFrame_delimit, expectRaw_eq hP hm,
      bool_eq_of_decode hb, List.headD_cons, (Option.some.inj hc : decodeNat cw = c)]]
  rw [(Option.some.inj hr : decodeNat rw = r)]

private theorem stepRaw_eq {Iw Pw ew : List Bool} {I : List ℕ} {P : PegSolitaireInstance}
    {e : Entry} (hI : bitDecode Iw = some I) (hP : bitDecode Pw = some P)
    (he : bitDecode ew = some e) : stepRaw Iw Pw ew = stepB I P e := by
  obtain ⟨m, Q⟩ := e
  obtain ⟨hm, hQ⟩ := decode_pair_fields he
  obtain ⟨hx, hy, hz⟩ := decode_move hm
  obtain ⟨hx₁, hx₂⟩ := decode_coord hx
  obtain ⟨hy₁, hy₂⟩ := decode_coord hy
  obtain ⟨hz₁, hz₂⟩ := decode_coord hz
  simp only [stepRaw, stepB, inLineRaw_eq hI hm, frameLt_decode hI, cellRaw_eq hP, hx₁, hx₂,
    hy₁, hy₂, hz₁, hz₂, updRaw_eq hI hP hm hQ]

private theorem finalRaw_eq {Iw Pw mw : List Bool} {I : List ℕ} {P : PegSolitaireInstance}
    {m : Move} (hI : bitDecode Iw = some I) (hP : bitDecode Pw = some P)
    (hm : bitDecode mw = some m) : finalRaw Iw Pw mw = finalB I P m := by
  obtain ⟨-, -, hz⟩ := decode_move hm
  obtain ⟨hz₁, hz₂⟩ := decode_coord hz
  have h₀ : bitDecode (α := PegSolitaireInstance) [] = some [] := rfl
  simp only [finalRaw, finalB, updRaw_eq hI h₀ hm hP, frameLt_decode hI, hz₁, hz₂]

private theorem pairRaw_eq {Iw pw cw : List Bool} {I : List ℕ} {p q : Entry}
    (hI : bitDecode Iw = some I) (hp : bitDecode pw = some p) (hq : bitDecode cw = some q) :
    pairRaw Iw pw cw = pairB I p q := by
  obtain ⟨pm, pB⟩ := p
  obtain ⟨qm, qQ⟩ := q
  obtain ⟨-, hpB⟩ := decode_pair_fields hp
  obtain ⟨hqm, hqQ⟩ := decode_pair_fields hq
  simp only [pairRaw, pairB, not_frameLt_nil hpB, not_frameLt_nil hqQ, finalRaw_eq hI hpB hqm,
    stepRaw_eq hI hpB hq]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PegSolitaireInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨I, s, E⟩ := c
  obtain ⟨hI, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hs, hE⟩ := decode_pair_fields hw₁
  have hst : bitDecode (α := Entry) (delimit (bitEncode startMove) ++ x) = some (startMove, i) := by
    have hsome : (bitDecode (α := Entry) (delimit (bitEncode startMove) ++ x)).isSome = true := by
      rw [decode_pair_isSome]
      simp [hx]
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨ha, hb⟩ := decode_pair_fields hab
    rw [firstFrame_delimit, bitDecode_bitEncode, Option.some.injEq] at ha
    rw [afterFrame_delimit, hx, Option.some.injEq] at hb
    rw [hab, ha, hb]
  have hpre : bitDecode (α := List Entry)
      (delimit (delimit (bitEncode startMove) ++ x) ++ afterFrame (afterFrame w)) =
        some ((startMove, i) :: E) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hst, hE]
    rfl
  unfold checkRaw check
  dsimp only
  rw [all2_decode hI hx (Q := fun _ _ => true) fun _ _ _ _ _ _ => rfl,
    allF_decode hI (Q := fun e => decide (e < i.length)) fun ew e he => by
      simp only [frameLt_decode hx, (Option.some.inj he : decodeNat ew = e)],
    all2_decode hI (decode_append_delimit (decode_afterFrame hI) hs)
      (Q := fun a b => decide (a < b)) fun aw bw a b ha hb => by
      simp only [(Option.some.inj ha : decodeNat aw = a), (Option.some.inj hb : decodeNat bw = b)],
    allF_decode hx (Q := fun row => decide (I.length = row.length) && (I.zip row).all fun _ => true)
      fun roww row hrow => all2_decode hI hrow (Q := fun _ _ => true) fun _ _ _ _ _ _ => rfl,
    all2_decode hpre (decode_append_delimit hE hst) fun pw cw p q hp hq => pairRaw_eq hI hp hq]

/-! ### The verifier is polynomial-time -/

private theorem polyBetweenRaw {C M : List Bool → List Bool} (hC : IsPolyTime C)
    (hM : IsPolyTime M) : IsPolyTime fun s => betweenRaw (C s) (M s) :=
  polyNotB (combine Bool.and (polyNatLt (hC.comp polyFirstFrame) hM)
    (polyNatLt hM (hC.comp polyAfterFrame)))

private theorem polySuccRaw {I A B : List Bool → List Bool} (hI : IsPolyTime I)
    (hA : IsPolyTime A) (hB : IsPolyTime B) : IsPolyTime fun s => succRaw (I s) (A s) (B s) :=
  combine Bool.and (polyNatLt hA hB)
    (polyAllF (P := betweenRaw) (polyBetweenRaw polyFirstFrame polyAfterFrame) (polyPack hA hB) hI)

private theorem polyLineRaw {I A₁ A₂ B₁ B₂ C₁ C₂ : List Bool → List Bool} (hI : IsPolyTime I)
    (ha₁ : IsPolyTime A₁) (ha₂ : IsPolyTime A₂) (hb₁ : IsPolyTime B₁) (hb₂ : IsPolyTime B₂)
    (hc₁ : IsPolyTime C₁) (hc₂ : IsPolyTime C₂) :
    IsPolyTime fun s => lineRaw (I s) (A₁ s) (A₂ s) (B₁ s) (B₂ s) (C₁ s) (C₂ s) :=
  combine Bool.and (combine Bool.and (polyNatEq ha₁ hb₁) (polyNatEq hb₁ hc₁))
    (combine Bool.or (combine Bool.and (polySuccRaw hI ha₂ hb₂) (polySuccRaw hI hb₂ hc₂))
      (combine Bool.and (polySuccRaw hI hc₂ hb₂) (polySuccRaw hI hb₂ ha₂)))

private theorem polyInLineRaw {I M : List Bool → List Bool} (hI : IsPolyTime I)
    (hM : IsPolyTime M) : IsPolyTime fun s => inLineRaw (I s) (M s) := by
  have hx := hM.comp polyFirstFrame
  have hy := (hM.comp polyAfterFrame).comp polyFirstFrame
  have hz := (hM.comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.or
    (polyLineRaw hI (hx.comp polyFirstFrame) (hx.comp polyAfterFrame) (hy.comp polyFirstFrame)
      (hy.comp polyAfterFrame) (hz.comp polyFirstFrame) (hz.comp polyAfterFrame))
    (polyLineRaw hI (hx.comp polyAfterFrame) (hx.comp polyFirstFrame) (hy.comp polyAfterFrame)
      (hy.comp polyFirstFrame) (hz.comp polyAfterFrame) (hz.comp polyFirstFrame))

private theorem polyCellRaw {P Q : List Bool → List Bool} (hP : IsPolyTime P)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => cellRaw (P s) (Q s) := by
  have hr := polyFrameAt (hQ.comp polyFirstFrame) hP
  exact combine Bool.and (combine Bool.and (polyFrameLt (hQ.comp polyFirstFrame) hP)
      (polyFrameLt (hQ.comp polyAfterFrame) hr))
    (polyHead (polyFrameAt (hQ.comp polyAfterFrame) hr))

private theorem polyExpectRaw {P M R C : List Bool → List Bool} (hP : IsPolyTime P)
    (hM : IsPolyTime M) (hR : IsPolyTime R) (hC : IsPolyTime C) :
    IsPolyTime fun s => expectRaw (P s) (M s) (R s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := hM.comp hF
  have hy := (hM.comp hA).comp hF
  have hz := (hM.comp hA).comp hA
  exact combine Bool.or (combine Bool.and (polyNatEq hR (hz.comp hF)) (polyNatEq hC (hz.comp hA)))
    (combine Bool.and (combine Bool.and
      (polyNotB (combine Bool.and (polyNatEq hR (hx.comp hF)) (polyNatEq hC (hx.comp hA))))
      (polyNotB (combine Bool.and (polyNatEq hR (hy.comp hF)) (polyNatEq hC (hy.comp hA)))))
      (polyCellRaw hP (polyPack hR hC)))

private theorem polyCellOkRaw {K C B : List Bool → List Bool} (hK : IsPolyTime K)
    (hC : IsPolyTime C) (hB : IsPolyTime B) : IsPolyTime fun s => cellOkRaw (K s) (C s) (B s) :=
  combine (fun a b => decide (a = b)) (polyHead hB)
    (polyExpectRaw ((hK.comp polyAfterFrame).comp polyFirstFrame)
      ((hK.comp polyAfterFrame).comp polyAfterFrame) (hK.comp polyFirstFrame) hC)

private theorem polyRowOkRaw {K R W : List Bool → List Bool} (hK : IsPolyTime K)
    (hR : IsPolyTime R) (hW : IsPolyTime W) : IsPolyTime fun s => rowOkRaw (K s) (R s) (W s) :=
  polyAll2 (P := cellOkRaw) (polyCellOkRaw polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyPack hR (hK.comp polyAfterFrame))
    (hK.comp polyFirstFrame) hW

private theorem polyUpdRaw {I P M Q : List Bool → List Bool} (hI : IsPolyTime I)
    (hP : IsPolyTime P) (hM : IsPolyTime M) (hQ : IsPolyTime Q) :
    IsPolyTime fun s => updRaw (I s) (P s) (M s) (Q s) :=
  polyAll2 (P := rowOkRaw) (polyRowOkRaw polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyPack hI (polyPack hP hM)) hI hQ

private theorem polyStepRaw {I P E : List Bool → List Bool} (hI : IsPolyTime I)
    (hP : IsPolyTime P) (hE : IsPolyTime E) : IsPolyTime fun s => stepRaw (I s) (P s) (E s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm := hE.comp hF
  have hz := (hm.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyInLineRaw hI hm) (polyFrameLt (hz.comp hF) hI))
    (polyFrameLt (hz.comp hA) hI)) (polyCellRaw hP (hm.comp hF)))
    (polyCellRaw hP ((hm.comp hA).comp hF))) (polyNotB (polyCellRaw hP hz)))
    (polyUpdRaw hI hP hm (hE.comp hA))

private theorem polyFinalRaw {I P M : List Bool → List Bool} (hI : IsPolyTime I)
    (hP : IsPolyTime P) (hM : IsPolyTime M) : IsPolyTime fun s => finalRaw (I s) (P s) (M s) := by
  have hz := (hM.comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.and (combine Bool.and
    (polyUpdRaw hI (Cslib.Complexity.isPolyTime_const ([] : List Bool)) hM hP)
    (polyFrameLt (hz.comp polyFirstFrame) hI)) (polyFrameLt (hz.comp polyAfterFrame) hI)

private theorem polyPairRaw {I P C : List Bool → List Bool} (hI : IsPolyTime I)
    (hP : IsPolyTime P) (hC : IsPolyTime C) : IsPolyTime fun s => pairRaw (I s) (P s) (C s) := by
  have hN : IsPolyTime fun _ : List Bool => ([] : List Bool) := Cslib.Complexity.isPolyTime_const []
  exact combine Bool.or (polyNotB (polyFrameLt hN (hP.comp polyAfterFrame)))
    (polyIteB (polyNotB (polyFrameLt hN (hC.comp polyAfterFrame)))
      (polyFinalRaw hI (hP.comp polyAfterFrame) (hC.comp polyFirstFrame))
      (polyStepRaw hI (hP.comp polyAfterFrame) hC))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hT : IsPolyTime fun _ : List Bool => true := Cslib.Complexity.isPolyTime_const true
  have hN : IsPolyTime fun _ : List Bool => ([] : List Bool) := Cslib.Complexity.isPolyTime_const []
  have hI := hW.comp hF
  have hs := (hW.comp hA).comp hF
  have hE := (hW.comp hA).comp hA
  have hst := polyPack (Cslib.Complexity.isPolyTime_const (bitEncode startMove)) hX
  have h₁ := polyAll2 (P := fun _ _ _ => true) hT hN hI hX
  have h₂ := polyAllF (P := fun X e => frameLt e X) (polyFrameLt hA hF) hX hI
  have h₃ := polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
    (polyNatLt (hA.comp hF) (hA.comp hA)) hN hI
    (polyAppend (hI.comp hA) (hs.comp polyDelimit))
  have h₄ := polyAllF (P := fun I row => all2 (fun _ _ _ => true) [] I row)
    (polyAll2 (P := fun _ _ _ => true) hT hN hF hA) hI hX
  have h₅ := polyAll2 (P := pairRaw) (polyPairRaw hF (hA.comp hF) (hA.comp hA)) hI
    (polyPack hst hE) (polyAppend hE (hst.comp polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅

/-! ### Helpers copied or adapted from other modules (to be replaced by the shared helper module) -/

/-- **The verifier.** The instance and the certificate decode, and the check passes. Adapted from
`verify` of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PegSolitaireInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-- The verifier is polynomial-time. Adapted from `polyVerify` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hcoord : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hboard : PolyDecodable PegSolitaireInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_list (polyDecodable_prod
        (polyDecodable_prod hcoord (polyDecodable_prod hcoord hcoord)) hboard)))
  have h := combine Bool.and (combine Bool.and (hboard _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- A list whose entries have encodings of at most `K` bits has an encoding of at most
`|l| (2K + 1)` bits. The statement of the private `list_encode_le` of
`CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`, proved
here through the sum of the frame lengths. -/
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (l : List α) (K : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ K) : (bitEncode l).length ≤ l.length * (2 * K + 1) := by
  change (((l.map bitEncode).map delimit).flatten).length ≤ _
  rw [List.length_flatten, List.map_map, List.map_map]
  have hb := List.sum_le_length_nsmul (l.map fun a => (delimit (bitEncode a)).length) (2 * K + 1)
    (by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      rw [length_delimit]
      have := h a ha
      omega)
  simpa [Function.comp_def, Nat.mul_comm] using hb

/-! ### The certificate is short -/

private theorem length_bitEncode_coord {n : ℕ} {p : ℕ × ℕ} (h : p.1 < n ∧ p.2 < n) :
    (bitEncode p).length ≤ 3 * n + 1 := by
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have h₁ := Nat.size_le.2 (h.1.trans Nat.lt_two_pow_self)
  have h₂ := Nat.size_le.2 (h.2.trans Nat.lt_two_pow_self)
  omega

private theorem length_bitEncode_entry {n : ℕ} {e : Entry} (h : EntryOk n e) :
    (bitEncode e).length ≤ 6 * n ^ 2 + 31 * n + 15 := by
  obtain ⟨⟨x, y, z⟩, B⟩ := e
  obtain ⟨hx, hy, hz, hB⟩ := h
  dsimp only at hx hy hz hB
  change (delimit (delimit (bitEncode x) ++ (delimit (bitEncode y) ++ bitEncode z)) ++
    bitEncode B).length ≤ _
  have h₁ := length_bitEncode_coord hx
  have h₂ := length_bitEncode_coord hy
  have h₃ := length_bitEncode_coord hz
  have h₄ : (bitEncode B).length ≤ 6 * n ^ 2 + n := by
    rcases hB with hB | rfl
    · have := length_bitEncode_list_le B (3 * n) fun row hrow => by
        rw [length_bitEncode_bits, hB.2 row hrow]
      rw [hB.1] at this
      nlinarith
    · exact Nat.zero_le _
  simp only [List.length_append, length_delimit]
  omega

/-- **The certificate is short.** A certificate with at most `n²` entries whose holes are below
`n` and whose boards are square of side `n` or empty has at most `100 (n + 1)⁴` bits. -/
private theorem length_bitEncode_certificate {n : ℕ} {E : List Entry} (hE : E.length ≤ n ^ 2)
    (hok : ∀ e ∈ E, EntryOk n e) :
    (bitEncode ((List.range n, n, E) : Certificate)).length ≤ 100 * (n + 1) ^ 4 := by
  change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode n) ++ bitEncode E)).length ≤ _
  have h₁ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range n) n (by simp) (by simp)
  have h₂ : (bitEncode n).length ≤ n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.2 Nat.lt_two_pow_self
  have h₃ := length_bitEncode_list_le E _ fun e he => length_bitEncode_entry (hok e he)
  have h₄ : E.length * (2 * (6 * n ^ 2 + 31 * n + 15) + 1) ≤
      n ^ 2 * (2 * (6 * n ^ 2 + 31 * n + 15) + 1) := Nat.mul_le_mul_right _ hE
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **PEG SOLITAIRE (GENERALIZED HI-Q) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pegSolitaire_mem_NP :
    pegSolitaireDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PegSolitaireInstance) x with
  | none => simp [pegSolitaireDec, hx, verify]
  | some i =>
    simp only [pegSolitaireDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨⟨I, s, E⟩, hc, hI, hs, hlen, hok⟩ := check_complete hw hf
      dsimp only at hI hs hlen hok
      subst hI hs
      refine ⟨bitEncode ((List.range (size i), size i, E) : Certificate), ?_, ?_⟩
      · have hn : size i ≤ x.length :=
          Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
        have hb := length_bitEncode_certificate hlen hok
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        calc _ ≤ 100 * (size i + 1) ^ 4 := hb
          _ ≤ 100 * (x.length + 1) ^ 4 := by gcongr
      · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode _), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, checkRaw_eq hx hw, Bool.true_and] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PegSolitaire
