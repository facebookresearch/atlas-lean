/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FillominoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# FILLOMINO belongs to NP

A certificate lists the dimensions and a record for each cell. Within each block the records
number its cells bijectively from zero to the claimed area minus one. The cell numbered zero
is the root; each other cell must have a neighbour of smaller depth in the same block.
Thus the verifier checks both area and connectivity using only comparisons between records.
It also checks coverage by requiring the origin and closure under steps down and right.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Fillomino

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- Coordinates, block label and area, position in the block and depth.
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Entry.tag (a : Entry) := a.2.1.1
private abbrev Entry.area (a : Entry) := a.2.1.2
private abbrev Entry.pos (a : Entry) := a.2.2.1
private abbrev Entry.depth (a : Entry) := a.2.2.2

private def coord {i : FillominoInstance} (x : Cell i) : ℕ × ℕ := (x.1, x.2)

private theorem coord_inj {i : FillominoInstance} : Function.Injective (coord (i := i)) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private def near (a b : ℕ × ℕ) : Prop :=
  ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2) ∨
  ((a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1)

private theorem near_iff {i : FillominoInstance} {x y : Cell i} :
    near (coord x) (coord y) ↔ (Grid i).Adj x y := by
  simp only [near, coord, Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private def clue (i : FillominoInstance) (p : ℕ × ℕ) := (i.getD p.1 []).getD p.2 0

@[mk_iff goodEntry_iff]
private structure GoodEntry (i : FillominoInstance) (l : List Entry) (a : Entry) : Prop where
  rowLt : a.1.1 < rows i
  colLt : a.1.2 < cols i
  posLt : a.pos < a.area
  given : clue i a.1 = 0 ∨ clue i a.1 = a.area
  down : a.1.1 + 1 = rows i ∨ ∃ b ∈ l, b.1 = (a.1.1 + 1, a.1.2)
  right : a.1.2 + 1 = cols i ∨ ∃ b ∈ l, b.1 = (a.1.1, a.1.2 + 1)
  root : ∃ b ∈ l, b.tag = a.tag ∧ b.pos = 0
  nextPos : a.pos + 1 = a.area ∨ ∃ b ∈ l, b.tag = a.tag ∧ b.pos = a.pos + 1
  parent : a.pos = 0 ∨ ∃ b ∈ l, b.tag = a.tag ∧ near a.1 b.1 ∧ b.depth < a.depth
  pair : ∀ b ∈ l, (a.1 = b.1 → a.2 = b.2) ∧
    (a.tag = b.tag → a.area = b.area ∧ (a.pos = b.pos → a.1 = b.1)) ∧
    (near a.1 b.1 → a.area = b.area → a.tag = b.tag)

private def Good (i : FillominoInstance) (l : List Entry) : Prop :=
  (∃ a ∈ l, a.1 = (0, 0)) ∧ ∀ a ∈ l, GoodEntry i l a

/-! ### From records to a filling -/

private theorem Good.cover {i : FillominoInstance} {l : List Entry} (h : Good i l)
    (x : Cell i) : ∃ a ∈ l, a.1 = coord x := by
  have left : ∀ r < rows i, ∃ a ∈ l, a.1 = (r, 0) := by
    intro r hr
    induction r with
    | zero => exact h.1
    | succ r ih =>
      obtain ⟨a, ha, he⟩ := ih (by omega)
      have hd := (h.2 a ha).down
      rw [he] at hd
      exact hd.resolve_left (Nat.ne_of_lt hr)
  obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := x
  change ∃ a ∈ l, a.1 = (r, c)
  induction c with
  | zero => exact left r hr
  | succ c ih =>
    obtain ⟨a, ha, he⟩ := ih (by omega)
    have hd := (h.2 a ha).right
    rw [he] at hd
    exact hd.resolve_left (Nat.ne_of_lt hc)

private theorem Good.sound {i : FillominoInstance} {l : List Entry} (h : Good i l) :
    FillominoFeasible i := by
  classical
  choose e he hc using h.cover
  have ok (x : Cell i) := h.2 (e x) (he x)
  have pair (x y : Cell i) := (ok x).pair (e y) (he y)
  have read (a : Entry) (ha : a ∈ l) : ∃ x, e x = a := by
    let x : Cell i := (⟨_, (h.2 a ha).rowLt⟩, ⟨_, (h.2 a ha).colLt⟩)
    have hx : (e x).1 = a.1 := hc x
    exact ⟨x, Prod.ext hx (((ok x).pair a ha).1 hx)⟩
  let tag := fun x => (e x).tag
  let area := fun x => (e x).area
  have unique (x y : Cell i) (ht : tag x = tag y) (hp : (e x).pos = (e y).pos) : x = y :=
    coord_inj ((hc x).symm.trans (((pair x y).2.1 ht).2 hp |>.trans (hc y)))
  have numbered (x : Cell i) (k : ℕ) (hk : k < area x) :
      ∃ y, tag y = tag x ∧ (e y).pos = k := by
    induction k with
    | zero =>
      obtain ⟨a, ha, ht, hp⟩ := (ok x).root
      obtain ⟨y, rfl⟩ := read a ha
      exact ⟨y, ht, hp⟩
    | succ k ih =>
      obtain ⟨y, ht, hp⟩ := ih (by omega)
      have hs := (ok y).nextPos
      rw [hp, ((pair y x).2.1 ht).1] at hs
      obtain ⟨a, ha, ha', hpos⟩ := hs.resolve_left (Nat.ne_of_lt hk)
      obtain ⟨z, rfl⟩ := read a ha
      exact ⟨z, ha'.trans ht, hpos⟩
  refine ⟨area, tag, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hg := (ok x).given
    rw [hc] at hg
    exact (hg.resolve_left hx).symm
  · intro x
    let G := (Grid i).induce {y | tag y = tag x}
    have hx : (e x).pos < area x := (ok x).posLt
    obtain ⟨r, hr, hp⟩ := numbered x 0 (by omega)
    refine G.connected_iff_exists_forall_reachable.mpr ⟨⟨r, hr⟩, ?_⟩
    intro y
    suffices ∀ n, (e y.val).depth < n → G.Reachable ⟨r, hr⟩ y from this _ (Nat.lt_succ_self _)
    intro n
    induction n generalizing y with
    | zero => exact fun h₀ => (Nat.not_lt_zero _ h₀).elim
    | succ n ih =>
      intro hn
      rcases (ok y.val).parent with h0 | ⟨a, ha, ht, hadj, hd⟩
      · have hy : (⟨r, hr⟩ : {z | tag z = tag x}) = y :=
          Subtype.ext (unique _ _ (hr.trans (Eq.symm y.property)) (hp.trans h0.symm))
        exact hy ▸ SimpleGraph.Reachable.rfl
      obtain ⟨z, rfl⟩ := read a ha
      let v : {z | tag z = tag x} := ⟨z, ht.trans y.property⟩
      rw [hc, hc] at hadj
      have hz : G.Adj y v := near_iff.mp hadj
      exact (ih v (Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ hn))).trans hz.symm.reachable
  · intro x
    let index : {y // tag y = tag x} → Fin (area x) := fun y =>
      ⟨(e y.val).pos, (ok y.val).posLt.trans_eq ((pair y.val x).2.1 y.property).1⟩
    have hi : Function.Bijective index := by
      constructor
      · intro y z hyz
        exact Subtype.ext (unique _ _ (y.property.trans z.property.symm) (congrArg Fin.val hyz))
      · intro k
        obtain ⟨y, ht, hp⟩ := numbered x _ k.isLt
        exact ⟨⟨y, ht⟩, Fin.ext hp⟩
    simpa only [Fintype.card_fin, Fintype.card_subtype] using (Fintype.card_of_bijective hi).symm
  · intro x y hadj hne heq
    apply hne
    apply (pair x y).2.2 _ heq
    rw [hc, hc]
    exact near_iff.mpr hadj

/-! ### Building records for a solution -/

-- Number one fibre, taking the distance from vertex zero as the depth.
private theorem number_block {i : FillominoInstance} {b : Cell i → ℕ}
    (hc : ∀ x, ((Grid i).induce {y | b y = b x}).Connected) (t : ℕ) :
    ∃ k d : Cell i → ℕ, ∀ x, b x = t →
      k x < Fintype.card {y // b y = t} ∧ d x < Fintype.card {y // b y = t} ∧
      (∀ y, b y = t → k x = k y → x = y) ∧
      (∀ n < Fintype.card {y // b y = t}, ∃ y, b y = t ∧ k y = n) ∧
      (k x = 0 ∨ ∃ y, b y = t ∧ (Grid i).Adj x y ∧ d y < d x) := by
  classical
  by_cases ht : ∃ x, b x = t
  case neg => exact ⟨fun _ => 0, fun _ => 0, fun x hx => (ht ⟨x, hx⟩).elim⟩
  obtain ⟨v, hv⟩ := ht
  let S := {y : Cell i // b y = t}
  let G := (Grid i).induce {y | b y = t}
  have hG : G.Connected := by
    unfold G
    rw [← hv]
    exact hc v
  let e := Fintype.equivFin S
  let r := e.symm ⟨0, Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩⟩
  let lift := fun x => if h : b x = t then (⟨x, h⟩ : S) else r
  have hl (x : Cell i) (hx : b x = t) : lift x = ⟨x, hx⟩ := by simp [lift, hx]
  have hl' (y : S) : lift y.val = y := hl y.val y.property
  refine ⟨fun x => (e (lift x)).val, fun x => G.dist r (lift x), fun x hx => ?_⟩
  dsimp only
  refine ⟨(e (lift x)).isLt, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist r (lift x)
    rw [← hlen]
    exact hp.length_lt
  · intro y hy hxy
    have he := e.injective (Fin.ext hxy)
    rw [hl x hx, hl y hy] at he
    exact congrArg Subtype.val he
  · intro n hn
    let y := e.symm ⟨n, hn⟩
    refine ⟨y.val, y.property, ?_⟩
    rw [hl', show e y = ⟨n, hn⟩ from e.apply_symm_apply _]
  · by_cases h : lift x = r
    · left
      rw [h, show e r = _ from e.apply_symm_apply _]
    obtain ⟨p, ha, hd⟩ := SimpleGraph.exists_parent hG h
    right
    refine ⟨p.val, p.property, ?_, ?_⟩
    · rw [hl x hx] at ha
      exact ha
    · rw [hl', ← hd]
      exact Nat.lt_succ_self _

private theorem complete {i : FillominoInstance} (hw : WellFormed i) (hf : FillominoFeasible i) :
    ∃ l, Good i l ∧ l.length = Fintype.card (Cell i) ∧
      ∀ a ∈ l, a.1.1 < rows i ∧ a.1.2 < cols i ∧ a.tag < l.length ∧ a.area ≤ l.length ∧
        a.pos < l.length ∧ a.depth < l.length := by
  classical
  obtain ⟨f, b, hf, hc, harea, hsep⟩ := hf
  choose k d h using number_block hc
  let tag (x : Cell i) := (Fintype.equivFin (Set.range b) ⟨b x, x, rfl⟩).val
  have te (x y : Cell i) : tag x = tag y ↔ b x = b y := by
    simp only [tag, ← Fin.ext_iff, EmbeddingLike.apply_eq_iff_eq]
    exact Subtype.ext_iff
  let e (x : Cell i) : Entry := (coord x, (tag x, f x), k (b x) x, d (b x) x)
  let l := (Finset.univ : Finset (Cell i)).toList.map e
  have mem (x) : e x ∈ l := List.mem_map.mpr ⟨x, by simp, rfl⟩
  have len : l.length = Fintype.card (Cell i) := by simp [l]
  have area (x) : f x = Fintype.card {y // b y = b x} := by
    rw [harea, Fintype.card_subtype]
  refine ⟨l, ⟨⟨_, mem (⟨0, hw.1⟩, ⟨0, hw.2.1⟩), rfl⟩, ?_⟩, len, ?_⟩
  · intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hk, -, hi, hs, hp⟩ := h (b x) x rfl
    have index (n : ℕ) (hn : n < f x) : ∃ a ∈ l, a.tag = (e x).tag ∧ a.pos = n := by
      obtain ⟨y, hy, hky⟩ := hs n (hn.trans_eq (area x))
      exact ⟨_, mem y, (te y x).mpr hy, by change k (b y) y = n; rw [hy, hky]⟩
    have hk' := hk.trans_eq (area x).symm
    refine ⟨x.1.isLt, x.2.isLt, hk', ?_, ?_, ?_, index 0 (by omega), ?_, ?_, ?_⟩
    · exact or_iff_not_imp_left.mpr fun hn => (hf x hn).symm
    · rcases (Nat.succ_le_of_lt x.1.isLt).eq_or_lt with h₁ | h₁
      · exact .inl h₁
      · exact .inr ⟨_, mem (⟨_, h₁⟩, x.2), rfl⟩
    · rcases (Nat.succ_le_of_lt x.2.isLt).eq_or_lt with h₂ | h₂
      · exact .inl h₂
      · exact .inr ⟨_, mem (x.1, ⟨_, h₂⟩), rfl⟩
    · exact (Nat.succ_le_of_lt hk').eq_or_lt.imp_right (index _)
    · rcases hp with h0 | ⟨y, hy, hadj, hd⟩
      · exact .inl h0
      exact .inr ⟨_, mem y, (te y x).mpr hy, near_iff.mpr hadj, by
        change d (b y) y < d (b x) x
        rw [hy]; exact hd⟩
    · intro a ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
      refine ⟨fun he => congrArg (fun z => (e z).2) (coord_inj he), ?_, ?_⟩
      · intro he
        have hy := (te x y).mp he
        change f x = f y ∧ (k (b x) x = k (b y) y → coord x = coord y)
        rw [area, area, ← hy]
        exact ⟨rfl, fun hp => congrArg coord (hi y hy.symm hp)⟩
      · intro hadj he
        exact (te x y).mpr (by_contra fun hn => hsep x y (near_iff.mp hadj) hn he)
  · intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    rw [len]
    have hb := Fintype.card_subtype_le (fun y => b y = b x)
    obtain ⟨hk, hd, -⟩ := h (b x) x rfl
    exact ⟨x.1.isLt, x.2.isLt,
      (Fintype.equivFin (Set.range b) ⟨b x, x, rfl⟩).isLt.trans_le (Fintype.card_range_le b),
      (area x).le.trans hb, hk.trans_le hb, hd.trans_le hb⟩

/-! ### Verification on the raw bit strings -/

private abbrev Bits := List Bool
private abbrev Certificate := ℕ × ℕ × List Entry

private def readPair (s : Bits) := (decodeNat (firstFrame s), decodeNat (afterFrame s))

private def unpack (s : Bits) : Entry :=
  (readPair (firstFrame s), readPair (firstFrame (afterFrame s)),
    readPair (afterFrame (afterFrame s)))

private theorem readPair_eq {s : Bits} {p : ℕ × ℕ} (h : bitDecode s = some p) :
    readPair s = p := by
  obtain ⟨a, b⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj a) (Option.some.inj b)

private theorem unpack_eq {s : Bits} {a : Entry} (h : bitDecode s = some a) : unpack s = a := by
  obtain ⟨p, q⟩ := decode_pair_fields h
  obtain ⟨r, t⟩ := decode_pair_fields q
  exact Prod.ext (readPair_eq p) (Prod.ext (readPair_eq r) (readPair_eq t))

private def eqPair (p q : ℕ × ℕ) : Bool := decide (p.1 = q.1) && decide (p.2 = q.2)

private def touch (p q : ℕ × ℕ) : Bool :=
  ((decide (p.1 + 1 = q.1) || decide (q.1 + 1 = p.1)) && decide (p.2 = q.2)) ||
  ((decide (p.2 + 1 = q.2) || decide (q.2 + 1 = p.2)) && decide (p.1 = q.1))

private def impliesB (a b : Bool) := !a || b

private theorem impliesB_iff (a b : Bool) : impliesB a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private def compatible (a b : Entry) : Bool :=
  impliesB (eqPair a.1 b.1) (eqPair a.2.1 b.2.1 && eqPair a.2.2 b.2.2) &&
  impliesB (decide (a.tag = b.tag)) (decide (a.area = b.area) &&
    impliesB (decide (a.pos = b.pos)) (eqPair a.1 b.1)) &&
  impliesB (touch a.1 b.1) (impliesB (decide (a.area = b.area)) (decide (a.tag = b.tag)))

private def someEntry (P : Entry → Entry → Bool) (s l : Bits) :=
  anyF (fun p q => P (unpack p) (unpack q)) s l

private theorem someEntry_eq {s w : Bits} {a : Entry} {l : List Entry}
    (hs : bitDecode s = some a) (hw : bitDecode w = some l) (P : Entry → Entry → Bool) :
    someEntry P s w = l.any (P a) :=
  anyF_decode hw fun _ _ h => by rw [unpack_eq hs, unpack_eq h]

private def records (w : Bits) := afterFrame (afterFrame w)

private def rawClue (x s : Bits) :=
  decodeNat (frameAt (afterFrame (firstFrame s)) (frameAt (firstFrame (firstFrame s)) x))

-- The context is the framed puzzle followed by the certificate.
private def checkEntry (c s : Bits) : Bool :=
  let x := firstFrame c
  let w := afterFrame c
  let m := decodeNat (firstFrame w)
  let n := decodeNat (firstFrame (afterFrame w))
  let l := records w
  let a := unpack s
  decide (a.1.1 < m) && decide (a.1.2 < n) && decide (a.pos < a.area) &&
  (decide (rawClue x s = 0) || decide (rawClue x s = a.area)) &&
  (decide (a.1.1 + 1 = m) || someEntry (fun u v => eqPair v.1 (u.1.1 + 1, u.1.2)) s l) &&
  (decide (a.1.2 + 1 = n) || someEntry (fun u v => eqPair v.1 (u.1.1, u.1.2 + 1)) s l) &&
  someEntry (fun u v => decide (v.tag = u.tag) && decide (v.pos = 0)) s l &&
  (decide (a.pos + 1 = a.area) ||
    someEntry (fun u v => decide (v.tag = u.tag) && decide (v.pos = u.pos + 1)) s l) &&
  (decide (a.pos = 0) || someEntry (fun u v => decide (v.tag = u.tag) &&
    touch u.1 v.1 && decide (v.depth < u.depth)) s l) &&
  allF (fun p q => compatible (unpack p) (unpack q)) s l

private def dimensions (x w : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame w)) && decide (0 < decodeNat (firstFrame (afterFrame w))) &&
  frameCountEq (firstFrame w) x && allF frameCountEq (firstFrame (afterFrame w)) x

private def check (x w : Bits) : Bool :=
  dimensions x w &&
  anyF (fun _ s => eqPair (unpack s).1 (0, 0)) [] (records w) &&
  allF checkEntry (delimit x ++ w) (records w)

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := FillominoInstance) p.1).isSome &&
  (bitDecode (α := Certificate) p.2).isSome && check p.1 p.2

private theorem rawClue_eq {x s : Bits} {i : FillominoInstance} {a : Entry}
    (hx : bitDecode x = some i) (hs : bitDecode s = some a)
    (hw : ∀ row ∈ i, row.length = cols i) (hr : a.1.1 < rows i) (hc : a.1.2 < cols i) :
    rawClue x s = clue i a.1 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (decode_pair_fields hs).1
  have r : decodeNat (firstFrame (firstFrame s)) = a.1.1 := Option.some.inj h₁
  have t : decodeNat (afterFrame (firstFrame s)) = a.1.2 := Option.some.inj h₂
  have hrow := frameAt_decode hx (r.trans_lt hr)
  simp only [r] at hrow
  have ht : a.1.2 < i[a.1.1].length := hc.trans_eq (hw _ (List.getElem_mem hr)).symm
  have hval := frameAt_decode hrow (t.trans_lt ht)
  simp only [t] at hval
  rw [clue, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ ht]
  exact Option.some.inj hval

private theorem check_iff {x w : Bits} {i : FillominoInstance} {m n : ℕ} {l : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (m, n, l)) :
    check x w = true ↔ (rows i = m ∧ cols i = n ∧ WellFormed i) ∧ Good i l := by
  obtain ⟨hm, ht⟩ := decode_pair_fields hw
  obtain ⟨hn, hl⟩ := decode_pair_fields ht
  change bitDecode (records w) = some l at hl
  have h₁ : decodeNat (firstFrame w) = m := Option.some.inj hm
  have h₂ : decodeNat (firstFrame (afterFrame w)) = n := Option.some.inj hn
  classical
  have hd : dimensions x w = true ↔ rows i = m ∧ cols i = n ∧ WellFormed i := by
    have hrows : allF frameCountEq (firstFrame (afterFrame w)) x =
        i.all (fun row => decide (row.length = n)) := by
      refine allF_decode hx fun p row hp => ?_
      rw [frameCountEq_decode hp, h₂]
    simp only [dimensions, hrows, frameCountEq_decode hx, h₁, h₂, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, rows, and_assoc]
    constructor
    · rintro ⟨hr, hc, rfl, hwidth⟩
      have he : cols i = n := by
        cases i with
        | nil => simp at hr
        | cons row rest => exact hwidth row List.mem_cons_self
      exact ⟨rfl, he, hr, hc.trans_eq he.symm, fun a ha => (hwidth a ha).trans he.symm⟩
    · rintro ⟨rfl, rfl, hr, hc, he⟩
      exact ⟨hr, hc, rfl, he⟩
  have ho : anyF (fun _ s => eqPair (unpack s).1 (0, 0)) [] (records w) =
      l.any (fun a => eqPair a.1 (0, 0)) := anyF_decode hl fun _ _ h => by rw [unpack_eq h]
  have heq : ∀ a b, eqPair a b = true ↔ a = b := by
    intro a b
    simp only [eqPair, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
  rw [check, Bool.and_eq_true, Bool.and_eq_true, hd, ho, List.any_eq_true, and_assoc]
  refine and_congr_right fun ⟨rfl, rfl, hf⟩ => ?_
  have hall : allF checkEntry (delimit x ++ w) (records w) =
      l.all (fun a => decide (GoodEntry i l a)) := by
    refine allF_decode hl fun s a hs => ?_
    have hp : allF (fun p q => compatible (unpack p) (unpack q)) s (records w) =
        l.all (compatible a) := allF_decode hl fun _ _ h => by rw [unpack_eq hs, unpack_eq h]
    simp only [checkEntry, firstFrame_delimit, afterFrame_delimit, h₁, h₂, unpack_eq hs,
      someEntry_eq hs hl, hp]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, goodEntry_iff]
    by_cases hy : a.1.1 < rows i
    · by_cases hz : a.1.2 < cols i
      · rw [rawClue_eq hx hs hf.2.2 hy hz]
        simp only [List.all_eq_true, List.any_eq_true, compatible, impliesB_iff, touch,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc, near, heq, Prod.ext_iff]
      · simp [hz]
    · simp [hy]
  simp only [hall, List.all_eq_true, decide_eq_true_eq, Good, heq]

/-! ### Polynomial time -/

private theorem polyStep {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) :=
  MaximumWeightConnectedSubgraph.polyNatAdd ha (polyConst [true]) hb

private theorem polyStepRev {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (b s) = decodeNat (a s) + 1) := by
  simpa only [eq_comm] using polyStep ha hb

private theorem polyEntry : IsPolyTime fun s => checkEntry (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have z := polyConst []
  -- Inside the nested loops, the two records are the first frame and the remaining bits.
  have r := (f.comp f).comp f
  have c := (f.comp f).comp g
  have t := ((f.comp g).comp f).comp f
  have a := ((f.comp g).comp f).comp g
  have p := ((f.comp g).comp g).comp f
  have d := ((f.comp g).comp g).comp g
  have r' := (g.comp f).comp f
  have c' := (g.comp f).comp g
  have t' := ((g.comp g).comp f).comp f
  have a' := ((g.comp g).comp f).comp g
  have p' := ((g.comp g).comp g).comp f
  have d' := ((g.comp g).comp g).comp g
  have adj : IsPolyTime fun s => touch (unpack (firstFrame s)).1 (unpack (afterFrame s)).1 :=
    combine Bool.or
      (combine Bool.and (combine Bool.or (polyStep r r') (polyStep r' r)) (polyNatEq c c'))
      (combine Bool.and (combine Bool.or (polyStep c c') (polyStep c' c)) (polyNatEq r r'))
  have same := combine Bool.and (polyNatEq r r') (polyNatEq c c')
  have pair : IsPolyTime fun s => compatible (unpack (firstFrame s)) (unpack (afterFrame s)) :=
    combine Bool.and (combine Bool.and
      (combine impliesB same (combine Bool.and
        (combine Bool.and (polyNatEq t t') (polyNatEq a a'))
        (combine Bool.and (polyNatEq p p') (polyNatEq d d'))))
      (combine impliesB (polyNatEq t t') (combine Bool.and (polyNatEq a a')
        (combine impliesB (polyNatEq p p') same))))
      (combine impliesB adj (combine impliesB (polyNatEq a a') (polyNatEq t t')))
  -- In the outer loop the current record is again the remaining bits. The first frame
  -- now gives the puzzle, the two dimensions and the list of records.
  have l := ((f.comp g).comp g).comp g
  have val := polyFrameAt c' (polyFrameAt r' (f.comp f))
  have m := (f.comp g).comp f
  have n := ((f.comp g).comp g).comp f
  have nested (P : Entry → Entry → Bool)
      (hP : IsPolyTime fun s => P (unpack (firstFrame s)) (unpack (afterFrame s))) :
      IsPolyTime fun s => someEntry P (afterFrame s) (records (afterFrame (firstFrame s))) :=
    polyAnyF (P := fun u v => P (unpack u) (unpack v)) hP g l
  have bounds := combine Bool.and (combine Bool.and (polyNatLt r' m) (polyNatLt c' n))
    (polyNatLt p' a')
  have given := combine Bool.or (polyNatEq val z) (polyNatEq val a')
  have down := combine Bool.or (polyStep r' m)
    (nested (fun u v => eqPair v.1 (u.1.1 + 1, u.1.2))
      (combine Bool.and (polyStepRev r r') (polyNatEq c' c)))
  have right := combine Bool.or (polyStep c' n)
    (nested (fun u v => eqPair v.1 (u.1.1, u.1.2 + 1))
      (combine Bool.and (polyNatEq r' r) (polyStepRev c c')))
  have root := nested (fun u v => decide (v.tag = u.tag) && decide (v.pos = 0))
    (combine Bool.and (polyNatEq t' t) (polyNatEq p' z))
  have succ := combine Bool.or (polyStep p' a')
    (nested (fun u v => decide (v.tag = u.tag) && decide (v.pos = u.pos + 1))
      (combine Bool.and (polyNatEq t' t) (polyStepRev p p')))
  have parent := combine Bool.or (polyNatEq p' z)
    (nested (fun u v => decide (v.tag = u.tag) && touch u.1 v.1 && decide (v.depth < u.depth))
      (combine Bool.and (combine Bool.and (polyNatEq t' t) adj) (polyNatLt d' d)))
  have localChecks := combine Bool.and (combine Bool.and (combine Bool.and bounds given) down) right
  have blockChecks := combine Bool.and (combine Bool.and localChecks root) succ
  exact combine Bool.and (combine Bool.and blockChecks parent)
    (polyAllF (P := fun u v => compatible (unpack u) (unpack v)) pair g l)

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have z := polyConst []
  have m := hw.comp f
  have n := (hw.comp g).comp f
  have l := (hw.comp g).comp g
  have hd := combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt z m) (polyNatLt z n)) (polyFrameCountEq m hx))
    (polyAllF (polyFrameCountEq f g) n hx)
  have ho := polyAnyF (P := fun _ s => eqPair (unpack s).1 (0, 0))
    (combine Bool.and (polyNatEq ((g.comp f).comp f) z) (polyNatEq ((g.comp f).comp g) z)) z l
  exact combine Bool.and (combine Bool.and hd ho) (polyAllF polyEntry (polyPack hx hw) l)

private theorem polyVerify : IsPolyTime verify := by
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable FillominoInstance := polyDecodable_list (polyDecodable_list
    polyDecodable_nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list
      (polyDecodable_prod pair (polyDecodable_prod pair pair))))
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hv := combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw)) (polyCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hv ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-! ### Certificate length and membership -/

private theorem short_certificate {x : Bits} {i : FillominoInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : FillominoFeasible i) :
    ∃ w : Bits, w.length ≤ 32 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨l, hg, hl, hb⟩ := complete hw hf
  let cert : Certificate := (rows i, cols i, l)
  refine ⟨bitEncode cert, ?_, ?_⟩
  · have hsum := sum_le_of_decode List.length
      (fun _ _ h => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h) hx
    have he : i.map List.length = i.map (fun _ => cols i) := List.map_congr_left hw.2.2
    rw [he, List.map_const', List.sum_replicate, smul_eq_mul] at hsum
    have hsize : rows i * cols i ≤ x.length := hsum
    have hr := (Nat.le_mul_of_pos_right (rows i) hw.2.1).trans hsize
    have hc := (Nat.le_mul_of_pos_left (cols i) hw.1).trans hsize
    have hlen : l.length ≤ x.length := by
      simp only [hl, Cell, Fintype.card_prod, Fintype.card_fin]
      exact hsize
    have bits {k : ℕ} (h : k ≤ x.length) : k.size ≤ x.length :=
      Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)
    have entry : ∀ a ∈ l, (bitEncode a).length ≤ 15 * x.length + 7 := by
      intro a ha
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hb a ha
      have r := bits (h₁.le.trans hr)
      have c := bits (h₂.le.trans hc)
      have t := bits (h₃.le.trans hlen)
      have v := bits (h₄.trans hlen)
      have p := bits (h₅.le.trans hlen)
      have d := bits (h₆.le.trans hlen)
      change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++
        bitEncode a.2.2)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
      simp only [Entry.tag, Entry.area, Entry.pos, Entry.depth] at t v p d
      omega
    have hlist := (MaximumWeightConnectedSubgraph.length_encode_list_le _ l entry).trans
      (Nat.mul_le_mul_right _ hlen)
    change (delimit (bitEncode (rows i)) ++ (delimit (bitEncode (cols i)) ++
      bitEncode l)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith [bits hr, bits hc]
  · have hcheck := (check_iff hx (bitDecode_bitEncode cert)).mpr ⟨⟨rfl, rfl, hw⟩, hg⟩
    simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, hcheck, Bool.and_self]

/-- **FILLOMINO belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem fillomino_mem_NP :
    fillominoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := FillominoInstance) x with
  | none => simp [fillominoDec, hx, verify]
  | some i =>
    simp only [fillominoDec, hx, decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · exact fun ⟨hw, hf⟩ => short_certificate hx hw hf
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨m, n, l⟩, hw⟩ := Option.isSome_iff_exists.mp hv.1.2
      obtain ⟨⟨-, -, hf⟩, hg⟩ := (check_iff hx hw).mp hv.2
      exact ⟨hf, hg.sound⟩

end MetaMathlibExt.Complexity.NPComplete.Fillomino
