/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FiveCellsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# FIVE CELLS belongs to NP

A certificate supplies an index list and a matrix of block labels. The index list contains the
height and width and is closed under predecessors, so two loops over it suffice to quantify over
all cells. Repetitions do not matter: `Test.card` counts distinct cells by removing one witness
at a time, for a fixed number of steps. A shortest path between any two cells of a connected
five-cell block has at most four edges. Thus only a fixed nesting of frame loops is needed.

The label lookup is total even on malformed certificates. For completeness, number the blocks
consecutively so that every label is smaller than the number of cells.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveCells

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumWeightConnectedSubgraph (polyNatAdd length_encode_list_le)

private abbrev Pos (i : FiveCellsInstance) := Fin (rows i) × Fin (cols i)

private def pack (x y : Bits) := delimit x ++ y

private def lookup (w : Bits) {i : FiveCellsInstance} (p : Pos i) : ℕ :=
  decodeNat (frameAt (encodeNat p.2) (frameAt (encodeNat p.1) w))

private theorem readAt {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (hx : bitDecode x = some l) {r : Bits} {n : ℕ} (hr : decodeNat r = n) (hn : n < l.length)
    (d : α) : bitDecode (frameAt r x) = some (l.getD n d) := by
  subst n
  rw [List.getD_eq_getElem _ _ hn]
  exact frameAt_decode hx hn

private theorem readFirst {x : Bits} {i : FiveCellsInstance} (hx : bitDecode x = some i)
    (hm : 0 < rows i) : bitDecode (frameAt [] x) = some (i.headD []) := by
  rw [List.headD_eq_getD]
  exact readAt hx (r := []) (n := 0) rfl hm []

private theorem readCell {x : Bits} {i : FiveCellsInstance} (hx : bitDecode x = some i)
    (hrect : ∀ row ∈ i, row.length = cols i) (p : Pos i) {r c : Bits}
    (hr : decodeNat r = p.1.val) (hc : decodeNat c = p.2.val) :
    decodeNat (frameAt c (frameAt r x)) = cell i p := by
  have hn : p.2.val < (i.getD p.1 []).length := by
    rw [List.getD_eq_getElem _ _ p.1.isLt, hrect _ (List.getElem_mem _)]
    exact p.2.isLt
  exact Option.some.inj (readAt (readAt hx hr p.1.isLt []) hc hn 0)

/-! ### Checking the rectangle and the index list -/

private def predCheck (l j : Bits) : Bool :=
  decide (decodeNat j = decodeNat []) ||
    anyF (fun a b => decide (decodeNat b + decodeNat (encodeNat 1) = decodeNat a)) j l

private def sameLength (u v : Bits) : Bool := all2 (fun _ _ _ => true) [] u v

private def guardGrid (x l : Bits) : Bool :=
  (bitDecode (α := FiveCellsInstance) x).isSome && frameLt [] x &&
    frameLt [] (frameAt [] x) && allF sameLength (frameAt [] x) x &&
    anyF (fun u j => frameCountEq j u) x l &&
    anyF (fun u j => frameCountEq j u) (frameAt [] x) l && allF predCheck l l

private theorem polyGuard {X L : Bits → Bits} (hx : IsPolyTime X) (hl : IsPolyTime L) :
    IsPolyTime fun s => guardGrid (X s) (L s) := by
  have h₀ := polyConst []
  have hrow := polyFrameAt h₀ hx
  have hlen : IsPolyTime fun s => sameLength (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) (Cslib.Complexity.isPolyTime_const true) h₀
      polyFirstFrame polyAfterFrame
  have hp : IsPolyTime fun s => predCheck (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq polyAfterFrame h₀)
      (polyAnyF (P := fun a b => decide (decodeNat b + decodeNat (encodeNat 1) = decodeNat a))
        (polyNatAdd polyAfterFrame (polyConst (encodeNat 1)) polyFirstFrame)
        polyAfterFrame polyFirstFrame)
  have hc := polyFrameCountEq polyAfterFrame polyFirstFrame
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (hd _ hx) (polyFrameLt h₀ hx)) (polyFrameLt h₀ hrow))
      (polyAllF hlen hrow hx)) (polyAnyF (P := fun u j => frameCountEq j u) hc hx hl))
        (polyAnyF (P := fun u j => frameCountEq j u) hc hrow hl)) (polyAllF hp hl hl)

private def Covers (bs : List Bits) (n : ℕ) : Prop := ∃ b ∈ bs, decodeNat b = n

private theorem guard_iff {x l : Bits} {i : FiveCellsInstance} {bs : List Bits}
    (hx : bitDecode x = some i) (hm : 0 < rows i) (hl : undelimitBlocks l = some bs) :
    guardGrid x l = true ↔ 0 < cols i ∧ (∀ row ∈ i, row.length = cols i) ∧
      Covers bs (rows i) ∧ Covers bs (cols i) ∧
      ∀ j ∈ bs, decodeNat j = 0 ∨ ∃ b ∈ bs, decodeNat b + 1 = decodeNat j := by
  have hf := readFirst hx hm
  have hlen : allF sameLength (frameAt [] x) x = i.all (fun r => decide (r.length = cols i)) := by
    apply allF_decode hx
    intro r a ha
    rw [sameLength, all2_decode hf ha (Q := fun _ _ => true) fun _ _ _ _ _ _ => rfl]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, implies_true, and_true]
    exact eq_comm
  have hp (j : Bits) : predCheck l j = true ↔ decodeNat j = 0 ∨
      ∃ b ∈ bs, decodeNat b + 1 = decodeNat j := by
    simp [predCheck, anyF, hl, decode_encodeNat, show decodeNat [] = 0 from rfl]
  rw [guardGrid, hlen]
  simp only [hx, Option.isSome_some, frameLt_decode hx, frameLt_decode hf,
    show decodeNat [] = 0 from rfl, anyF, allF, hl, List.any_eq_true, List.all_eq_true,
    frameCountEq_decode hx, frameCountEq_decode hf, Bool.and_eq_true, decide_eq_true_eq, hp,
    Covers, rows, cols, eq_comm (a := i.length), eq_comm (a := (i.headD []).length)]
  unfold rows at hm
  tauto

/-- A successful guard gives a rectangular input and enough indices for both loops. -/
private structure Board where
  x : Bits
  l : Bits
  w : Bits
  i : FiveCellsInstance
  bs : List Bits
  input : bitDecode x = some i
  indices : undelimitBlocks l = some bs
  height : 0 < rows i
  width : 0 < cols i
  rect : ∀ row ∈ i, row.length = cols i
  cover : ∀ n, n < rows i ∨ n < cols i → Covers bs n

private theorem guard_sound {x l : Bits} (w : Bits) (h : guardGrid x l = true) :
    ∃ b : Board, b.x = x ∧ b.l = l ∧ b.w = w := by
  have hg := h
  simp only [guardGrid, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨hd, hm⟩, -⟩, -⟩, -⟩, -⟩, hp⟩ := hg
  obtain ⟨i, hx⟩ := Option.isSome_iff_exists.mp hd
  rw [frameLt_decode hx, decide_eq_true_eq] at hm
  cases hl : undelimitBlocks l with
  | none => simp [allF, hl] at hp
  | some bs =>
    obtain ⟨hn, hr, cm, cn, step⟩ := (guard_iff hx hm hl).mp h
    refine ⟨⟨x, l, w, i, bs, hx, hl, hm, hn, hr, ?_⟩, rfl, rfl, rfl⟩
    have down {m n : ℕ} (hmn : m ≤ n) (hc : Covers bs n) : Covers bs m := by
      refine Nat.decreasingInduction (motive := fun j _ => Covers bs j) ?_ hc hmn
      intro j _ ih
      obtain ⟨u, hu, he⟩ := ih
      rcases step u hu with hz | ⟨v, hv, hv'⟩
      · omega
      · exact ⟨v, hv, by omega⟩
    exact fun _ hlt => hlt.elim (fun h => down h.le cm) (fun h => down h.le cn)

/-! ### Polynomial-time predicates with cell variables -/

/-- A context records how to recover the board from an assignment of the free variables.
`rep` allows more than one binary representation of a coordinate. -/
private structure Context where
  D : Type
  board : D → Board
  rep : D → Bits → Prop
  root : Bits → Bits
  poly : IsPolyTime root
  spec : ∀ a s, rep a s → root s = pack (board a).x (pack (board a).l (board a).w)

private abbrev Context.Cell (C : Context) (a : C.D) := Pos (C.board a).i

private abbrev initial : Context where
  D := Board
  board := id
  rep b s := s = pack b.x (pack b.l b.w)
  root := fun s => s
  poly := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  spec _ _ h := h

private abbrev Context.push (C : Context) : Context where
  D := Σ a, C.Cell a
  board p := C.board p.1
  rep p s := C.rep p.1 (firstFrame (firstFrame s)) ∧
    decodeNat (afterFrame (firstFrame s)) = p.2.1.val ∧ decodeNat (afterFrame s) = p.2.2.val
  root s := C.root (firstFrame (firstFrame s))
  poly := (polyFirstFrame.comp polyFirstFrame).comp C.poly
  spec p _ h := C.spec p.1 _ h.1

private def Test (C : Context) (P : C.D → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ a s, C.rep a s → (f s = true ↔ P a)

private def Value (C : Context) (n : C.D → ℕ) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ a s, C.rep a s → decodeNat (f s) = n a

private def Var (C : Context) (x : ∀ a, C.Cell a) : Prop :=
  Value C (fun a => (x a).1.val) ∧ Value C (fun a => (x a).2.val)

variable {C : Context} {P Q : C.D → Prop} {x y : ∀ a, C.Cell a}

private theorem Test.congr (h : Test C P) (e : ∀ a, P a ↔ Q a) : Test C Q := by
  obtain ⟨f, hf, hs⟩ := h
  exact ⟨f, hf, fun a s ha => (hs a s ha).trans (e a)⟩

private theorem Test.and (h : Test C P) (k : Test C Q) : Test C fun a => P a ∧ Q a := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨g, hg, ht⟩ := k
  exact ⟨_, combine Bool.and hf hg, fun a s ha => by simp [hs a s ha, ht a s ha]⟩

private theorem Test.or (h : Test C P) (k : Test C Q) : Test C fun a => P a ∨ Q a := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨g, hg, ht⟩ := k
  exact ⟨_, combine Bool.or hf hg, fun a s ha => by simp [hs a s ha, ht a s ha]⟩

private theorem Test.not (h : Test C P) : Test C fun a => ¬P a := by
  obtain ⟨f, hf, hs⟩ := h
  exact ⟨_, polyNotB hf, fun a s ha => by simp only [← hs a s ha]; simp⟩

private theorem Value.const (C : Context) (n : ℕ) : Value C fun _ => n :=
  ⟨_, polyConst (encodeNat n), fun _ _ _ => decode_encodeNat n⟩

private theorem Value.eq {u v : C.D → ℕ} (hu : Value C u) (hv : Value C v) :
    Test C fun a => u a = v a := by
  obtain ⟨f, hf, hs⟩ := hu
  obtain ⟨g, hg, ht⟩ := hv
  exact ⟨_, polyNatEq hf hg, fun a s ha => by simp [hs a s ha, ht a s ha]⟩

private theorem Value.succEq {u v : C.D → ℕ} (hu : Value C u) (hv : Value C v) :
    Test C fun a => u a + 1 = v a := by
  obtain ⟨f, hf, hs⟩ := hu
  obtain ⟨g, hg, ht⟩ := hv
  exact ⟨_, polyNatAdd hf (polyConst (encodeNat 1)) hg,
    fun a s ha => by simp [hs a s ha, ht a s ha, decode_encodeNat]⟩

private theorem lastVar (C : Context) : Var C.push fun p => p.2 :=
  ⟨⟨_, polyFirstFrame.comp polyAfterFrame, fun _ _ h => h.2.1⟩,
   ⟨_, polyAfterFrame, fun _ _ h => h.2.2⟩⟩

private theorem Var.lift (h : Var C x) : Var C.push fun p => x p.1 := by
  obtain ⟨⟨f, hf, hs⟩, ⟨g, hg, ht⟩⟩ := h
  exact ⟨⟨_, (polyFirstFrame.comp polyFirstFrame).comp hf, fun _ _ h => hs _ _ h.1⟩,
    ⟨_, (polyFirstFrame.comp polyFirstFrame).comp hg, fun _ _ h => ht _ _ h.1⟩⟩

private theorem Var.eq (h : Var C x) (k : Var C y) : Test C fun a => x a = y a := by
  apply ((h.1.eq k.1).and (h.2.eq k.2)).congr
  intro a
  simp only [Prod.ext_iff, Fin.ext_iff]

private theorem Var.adj (h : Var C x) (k : Var C y) :
    Test C fun a => (Grid (C.board a).i).Adj (x a) (y a) := by
  apply ((((h.1.succEq k.1).or (k.1.succEq h.1)).and (h.2.eq k.2)).or
    (((h.2.succEq k.2).or (k.2.succEq h.2)).and (h.1.eq k.1))).congr
  intro a
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem Var.clue (h : Var C x) : Value C fun a => cell (C.board a).i (x a) := by
  obtain ⟨⟨r, hr, er⟩, ⟨c, hc, ec⟩⟩ := h
  refine ⟨_, polyFrameAt hc (polyFrameAt hr (C.poly.comp polyFirstFrame)), ?_⟩
  intro a s ha
  simp only [Function.comp_apply, C.spec a s ha, pack, firstFrame_delimit]
  exact readCell (C.board a).input (C.board a).rect (x a) (er a s ha) (ec a s ha)

private theorem Var.label (h : Var C x) : Value C fun a => lookup (C.board a).w (x a) := by
  obtain ⟨⟨r, hr, er⟩, ⟨c, hc, ec⟩⟩ := h
  refine ⟨_, polyFrameAt hc (polyFrameAt hr ((C.poly.comp polyAfterFrame).comp polyAfterFrame)),
    ?_⟩
  intro a s ha
  simp only [Function.comp_apply, C.spec a s ha, pack, afterFrame_delimit, lookup, frameAt,
    decode_encodeNat, er a s ha, ec a s ha]

/-- Enumerate the two coordinates independently. An index outside the rectangle cannot be a
witness, and all in-bounds pairs occur by the predecessor check. -/
private theorem Test.ex {R : ∀ a, C.Cell a → Prop}
    (h : Test C.push fun p => R p.1 p.2) : Test C fun a => ∃ x, R a x := by
  obtain ⟨f, hf, hs⟩ := h
  let col := fun t c => frameLt c (frameAt [] (firstFrame (C.root (firstFrame t)))) &&
    f (pack t c)
  let row := fun s r => frameLt r (firstFrame (C.root s)) &&
    anyF col (pack s r) (firstFrame (afterFrame (C.root s)))
  have hid : IsPolyTime (fun s : Bits => s) := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  have hbase := polyFirstFrame.comp C.poly
  have hx := hbase.comp polyFirstFrame
  have hl := (hbase.comp polyAfterFrame).comp polyFirstFrame
  have hcol : IsPolyTime fun s => col (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt polyAfterFrame (polyFrameAt (polyConst [])
      (polyFirstFrame.comp hx))) ((polyPack polyFirstFrame polyAfterFrame).comp hf)
  have hrow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt polyAfterFrame hx)
      (polyAnyF (P := col) hcol (polyPack polyFirstFrame polyAfterFrame) hl)
  refine ⟨_, polyAnyF (P := row) hrow hid ((C.poly.comp polyAfterFrame).comp polyFirstFrame), ?_⟩
  intro a s ha
  let b := C.board a
  have he : C.root s = pack b.x (pack b.l b.w) := C.spec a s ha
  have hr (r c : Bits) (p : C.Cell a) (er : decodeNat r = p.1.val)
      (ec : decodeNat c = p.2.val) : f (pack (pack s r) c) = true ↔ R a p := by
    apply hs ⟨a, p⟩
    change C.rep a _ ∧ _ ∧ _
    simp only [pack, firstFrame_delimit, afterFrame_delimit]
    exact ⟨ha, er, ec⟩
  simp only [Function.comp_apply, row, col, he, pack, firstFrame_delimit, afterFrame_delimit,
    anyF, b.indices, List.any_eq_true, Bool.and_eq_true, frameLt_decode b.input,
    frameLt_decode (readFirst b.input b.height), decide_eq_true_eq]
  constructor
  · rintro ⟨r, -, er, c, -, ec, hf'⟩
    let p : C.Cell a := (⟨decodeNat r, er⟩, ⟨decodeNat c, ec⟩)
    exact ⟨p, (hr r c p rfl rfl).mp hf'⟩
  · rintro ⟨p, hp⟩
    obtain ⟨r, er, hr'⟩ := b.cover _ (Or.inl p.1.isLt)
    obtain ⟨c, ec, hc'⟩ := b.cover _ (Or.inr p.2.isLt)
    exact ⟨r, er, hr' ▸ p.1.isLt, c, ec, hc' ▸ p.2.isLt, (hr r c p hr' hc').mpr hp⟩

private theorem Test.all {R : ∀ a, C.Cell a → Prop}
    (h : Test C.push fun p => R p.1 p.2) : Test C fun a => ∀ x, R a x := by
  apply (Test.ex (R := fun a x => ¬R a x) h.not).not.congr
  simp

-- Ignore the penultimate variable, keeping the last variable in scope.
private theorem Test.skip {R : ∀ a, C.Cell a → Prop}
    (h : Test C.push fun p => R p.1 p.2) : Test C.push.push fun p => R p.1.1 p.2 := by
  obtain ⟨f, hf, hs⟩ := h
  have h₁ := polyFirstFrame.comp polyFirstFrame
  refine ⟨_, (polyPack (polyPack (h₁.comp h₁) (polyFirstFrame.comp polyAfterFrame))
    polyAfterFrame).comp hf, ?_⟩
  intro p s ha
  apply hs ⟨p.1.1, p.2⟩
  change C.rep _ _ ∧ _ ∧ _
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  exact ⟨ha.1.1, ha.2⟩

private theorem Test.card {R : ∀ a, C.Cell a → Prop} [∀ a, DecidablePred (R a)]
    (h : Test C.push fun p => R p.1 p.2) (n : ℕ) :
    Test C fun a => (Finset.univ.filter (R a)).card = n := by
  induction n generalizing C with
  | zero =>
    apply (Test.ex (R := R) h).not.congr
    simp
  | succ n ih =>
    let S : ∀ p : C.push.D, C.push.Cell p → Prop := fun p z => R p.1 z ∧ z ≠ p.2
    have hk := ih (C := C.push) (R := S) ((Test.skip (R := R) h).and
      ((lastVar C.push).eq (lastVar C).lift).not)
    apply (Test.ex (R := fun a x => R a x ∧ (Finset.univ.filter (S ⟨a, x⟩)).card = n)
      (h.and hk)).congr
    intro a
    have e (x : C.Cell a) (hx : R a x) :
        (Finset.univ.filter (S ⟨a, x⟩)).card + 1 = (Finset.univ.filter (R a)).card := by
      have he : Finset.univ.filter (S ⟨a, x⟩) = (Finset.univ.filter (R a)).erase x := by
        ext z
        simp [S, and_comm]
      rw [he, Finset.card_erase_add_one (by simp [hx])]
    constructor
    · rintro ⟨x, hx, hn⟩
      rw [← e x hx, hn]
    · intro hn
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hn.symm ▸ Nat.succ_pos n :
        0 < (Finset.univ.filter (R a)).card)
      have hr := (Finset.mem_filter.mp hx).2
      exact ⟨x, hr, Nat.succ.inj ((e x hr).trans hn)⟩

/-! ### Connectivity and clues -/

private def Within {i : FiveCellsInstance} (b : Pos i → ℕ) : ℕ → Pos i → Pos i → Prop
  | 0, u, v => u = v
  | k + 1, u, v => u = v ∨ ∃ z, (Grid i).Adj u z ∧ b z = b u ∧ Within b k z v

private theorem within_iff {i : FiveCellsInstance} (b : Pos i → ℕ) (j : ℕ) (n : ℕ)
    (u v : {z | b z = j}) : Within b n u.val v.val ↔
      ∃ p : ((Grid i).induce {z | b z = j}).Walk u v, p.length ≤ n := by
  induction n generalizing u with
  | zero =>
    rw [Within]
    constructor
    · intro h
      obtain rfl := Subtype.ext h
      exact ⟨.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ n ih =>
    rw [Within]
    constructor
    · rintro (he | ⟨z, ha, hb, h⟩)
      · obtain rfl := Subtype.ext he
        exact ⟨.nil, Nat.zero_le _⟩
      · obtain ⟨p, hp⟩ := (ih ⟨z, hb.trans u.property⟩).mp h
        have hadj : ((Grid i).induce {z | b z = j}).Adj u ⟨z, hb.trans u.property⟩ := ha
        exact ⟨.cons hadj p, Nat.succ_le_succ hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ z _ ha p =>
        exact Or.inr ⟨z.val, ha, z.property.trans u.property.symm,
          (ih z).mpr ⟨p, Nat.le_of_succ_le_succ hp⟩⟩

private theorem connected_iff {i : FiveCellsInstance} (b : Pos i → ℕ) (u : Pos i)
    (h : (Finset.univ.filter fun z => b z = b u).card = 5) :
    ((Grid i).induce {z | b z = b u}).Connected ↔ ∀ v, b v = b u → Within b 4 u v := by
  let v₀ : {z | b z = b u} := ⟨u, rfl⟩
  constructor
  · intro hc v hv
    apply (within_iff b (b u) 4 v₀ ⟨v, hv⟩).mpr
    apply (hc v₀ ⟨v, hv⟩).elim_path
    intro p
    refine ⟨p.val, ?_⟩
    have hl := p.nodup_support.length_le_card
    have hcard : Fintype.card {z | b z = b u} = 5 :=
      (Fintype.card_subtype (fun z => b z = b u)).trans h
    rw [SimpleGraph.Walk.length_support, hcard] at hl
    exact Nat.le_of_succ_le_succ hl
  · intro hw
    have hr (v : {z | b z = b u}) : ((Grid i).induce {z | b z = b u}).Reachable v₀ v := by
      obtain ⟨p, -⟩ := (within_iff b (b u) 4 v₀ v).mp (hw v.val v.property)
      exact p.reachable
    rw [SimpleGraph.connected_iff]
    exact ⟨fun v z => (hr v).symm.trans (hr z), ⟨v₀⟩⟩

private theorem Var.within (hx : Var C x) (hy : Var C y) (n : ℕ) :
    Test C fun a => Within (lookup (C.board a).w) n (x a) (y a) := by
  induction n generalizing C with
  | zero => exact hx.eq hy
  | succ n ih =>
    simp only [Within]
    refine (hx.eq hy).or (Test.ex (C := C) ?_)
    exact (hx.lift.adj (lastVar C)).and (((lastVar C).label.eq hx.lift.label).and
      (ih (lastVar C) hy.lift))

private theorem Test.bounded {R : C.D → ℕ → Prop} (h : ∀ n, Test C fun a => R a n) (k : ℕ) :
    Test C fun a => ∃ n ≤ k, R a n := by
  induction k with
  | zero => simpa using h 0
  | succ k ih =>
    apply (ih.or (h (k + 1))).congr
    intro a
    constructor
    · rintro (⟨n, hn, hr⟩ | hr)
      · exact ⟨n, by omega, hr⟩
      · exact ⟨k + 1, le_rfl, hr⟩
    · rintro ⟨n, hn, hr⟩
      rcases Nat.eq_or_lt_of_le hn with rfl | hl
      · exact Or.inr hr
      · exact Or.inl ⟨n, Nat.le_of_lt_succ hl, hr⟩

open Classical in
private def Fits (i : FiveCellsInstance) (b : Pos i → ℕ) : Prop :=
  (∀ u, (Finset.univ.filter fun z => b z = b u).card = 5) ∧
  (∀ u v, b v = b u → Within b 4 u v) ∧
  ∀ u, cell i u ≠ 0 →
    (Finset.univ.filter fun z => (Grid i).Adj u z ∧ b z = b u).card + (cell i u - 1) = 4

open Classical in
private theorem Var.lines (hx : Var C x) : Test C fun a => cell (C.board a).i (x a) ≠ 0 →
    (Finset.univ.filter fun z => (Grid (C.board a).i).Adj (x a) z ∧
      lookup (C.board a).w z = lookup (C.board a).w (x a)).card +
        (cell (C.board a).i (x a) - 1) = 4 := by
  let R := fun a (z : C.Cell a) => (Grid (C.board a).i).Adj (x a) z ∧
    lookup (C.board a).w z = lookup (C.board a).w (x a)
  have hc := Test.card (C := C) (R := R)
    ((hx.lift.adj (lastVar C)).and ((lastVar C).label.eq hx.lift.label))
  have ht := Test.bounded (C := C) (R := fun a n =>
    (Finset.univ.filter (R a)).card = n ∧ cell (C.board a).i (x a) = 5 - n)
    (fun n => (hc n).and (hx.clue.eq (Value.const C (5 - n)))) 4
  apply ((hx.clue.eq (Value.const C 0)).or ht).congr
  intro a
  change _ ↔ cell (C.board a).i (x a) ≠ 0 →
    (Finset.univ.filter (R a)).card + (cell (C.board a).i (x a) - 1) = 4
  constructor
  · rintro (he | ⟨n, hn, hcard, hnum⟩) <;> omega
  · intro h
    by_cases he : cell (C.board a).i (x a) = 0
    · exact Or.inl he
    · exact Or.inr ⟨_, by specialize h he; omega, rfl, by specialize h he; omega⟩

private theorem testFits : Test initial fun b => Fits b.i (lookup b.w) := by
  unfold Fits
  refine Test.and (Test.all ?_) (Test.and (Test.all (Test.all ?_)) (Test.all ?_))
  · exact Test.card (C := initial.push) (R := fun p z => lookup p.1.w z = lookup p.1.w p.2)
      ((lastVar initial.push).label.eq (lastVar initial).lift.label) 5
  · have hv := lastVar initial.push
    have hu := (lastVar initial).lift
    apply ((hv.label.eq hu.label).not.or (hu.within hv 4)).congr
    intro p
    exact or_iff_not_imp_left.trans (by simp)
  · exact (lastVar initial).lines

/-! ### Correctness and certificate size -/

private theorem sound (a : Board) (h : Fits a.i (lookup a.w)) : fiveCellsDec a.x = true := by
  classical
  let b : Pos a.i → ℕ := lookup a.w
  have hd : 5 ∣ (Finset.univ : Finset (Pos a.i)).card := by
    rw [Finset.card_eq_sum_card_image b]
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hj
    exact dvd_of_eq (h.1 u).symm
  have hm : 5 ∣ rows a.i * cols a.i := by simpa [Pos] using hd
  simp only [fiveCellsDec, a.input, decide_eq_true_eq]
  exact ⟨⟨a.height, a.width, a.rect, Nat.mod_eq_zero_of_dvd hm⟩, b, h.1,
    fun u => (connected_iff b u (h.1 u)).mpr (h.2.1 u), h.2.2⟩

private theorem boundedLabels {i : FiveCellsInstance} (h : FiveCellsFeasible i) :
    ∃ b : Pos i → ℕ, Fits i b ∧ ∀ u, b u < rows i * cols i := by
  classical
  obtain ⟨f, hc, hg, hl⟩ := h
  let e := Fintype.equivFin (Set.range f)
  let b := fun u => (e ⟨f u, u, rfl⟩).val
  have he (u v : Pos i) : b u = b v ↔ f u = f v := by
    simp only [b, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
    exact Subtype.ext_iff
  have hcard (u : Pos i) : (Finset.univ.filter fun v => b v = b u).card = 5 := by
    rw [Finset.filter_congr (s := Finset.univ) (fun v _ => he v u)]
    exact hc u
  refine ⟨b, ⟨hcard, fun u => (connected_iff b u (hcard u)).mp ?_, ?_⟩, ?_⟩
  · have hs : {v | b v = b u} = {v | f v = f u} := Set.ext (fun v => he v u)
    rw [hs]
    exact hg u
  · intro u hu
    rw [Finset.filter_congr (s := Finset.univ) (fun v _ => and_congr_right' (he v u))]
    exact hl u hu
  · intro u
    have hm := Fintype.card_range_le f
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hm
    exact (e ⟨f u, u, rfl⟩).isLt.trans_le hm

private def matrix {i : FiveCellsInstance} (b : Pos i → ℕ) : List (List ℕ) :=
  List.ofFn fun r => List.ofFn fun c => b (r, c)

private theorem lookup_matrix {i : FiveCellsInstance} (b : Pos i → ℕ) :
    (lookup (i := i) (bitEncode (matrix b))) = b := by
  funext p
  let row := fun r : Fin (rows i) => List.ofFn fun c => b (r, c)
  have hr : bitDecode (frameAt (encodeNat p.1) (bitEncode (matrix b))) = some (row p.1) := by
    have hm : p.1.val < (matrix b).length := by simp [matrix]
    rw [readAt (bitDecode_bitEncode (matrix b)) (decode_encodeNat p.1) hm [],
      List.getD_eq_getElem _ _ hm]
    simp only [matrix, List.getElem_ofFn, row]
  have hc : p.2.val < (row p.1).length := by simp [row]
  have he := readAt hr (decode_encodeNat p.2) hc 0
  rw [List.getD_eq_getElem _ _ hc] at he
  simp only [row, List.getElem_ofFn] at he
  exact Option.some.inj he

private theorem dimensions {i : FiveCellsInstance} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed i) : rows i ≤ x.length ∧ cols i ≤ x.length ∧ rows i * cols i ≤ x.length := by
  have h := sum_le_of_decode (fun row : List ℕ => row.length)
    (fun _ _ hr => decoded_list_length_le hr) hx
  have he : i.map List.length = i.map (fun _ => cols i) := List.map_congr_left hw.2.2.1
  rw [he, List.map_const', List.sum_replicate_nat] at h
  exact ⟨decoded_list_length_le hx, (Nat.le_mul_of_pos_left _ hw.1).trans h, h⟩

private theorem matrix_length {i : FiveCellsInstance} {b : Pos i → ℕ} {n : ℕ}
    (hm : rows i ≤ n) (hn : cols i ≤ n) (hb : ∀ u, b u < n) :
    (bitEncode (matrix b)).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
  refine (length_encode_list_le (n * (2 * n + 1)) (matrix b) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [matrix] using hm))
  intro row hr
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hr
  apply bounded_nat_list_encode_length_le _ n (by simpa using hn)
  intro z hz
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hz
  exact hb (r, c)

private theorem guard_range {x : Bits} {i : FiveCellsInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) : guardGrid x (bitEncode (List.range (x.length + 1))) = true := by
  let ns := List.range (x.length + 1)
  have he : bitEncode ns = ((ns.map encodeNat).map delimit).flatten := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def, List.map_map]
    rfl
  have hl : undelimitBlocks (bitEncode ns) = some (ns.map encodeNat) := by
    rw [he, undelimitBlocks_flatten_delimit]
  have cover (j : ℕ) (hj : j ≤ x.length) : Covers (ns.map encodeNat) j :=
    ⟨encodeNat j, List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hj)),
      decode_encodeNat j⟩
  obtain ⟨hm, hn, -⟩ := dimensions hx hw
  refine (guard_iff hx hw.1 hl).mpr ⟨hw.2.1, hw.2.2.1, cover _ hm, cover _ hn, ?_⟩
  intro j hj
  obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hj
  rw [decode_encodeNat]
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    obtain ⟨u, hu, eu⟩ := cover n (by have := List.mem_range.mp hn'; omega)
    exact Or.inr ⟨u, hu, congrArg Nat.succ eu⟩

/-! ### Membership on bit strings -/

private def verify (f : Bits → Bool) (q : Bits × Bits) : Bool :=
  guardGrid q.1 (firstFrame q.2) &&
    f (pack q.1 (pack (firstFrame q.2) (afterFrame q.2)))

private theorem polyVerify {f : Bits → Bool} (hf : IsPolyTime f) : IsPolyTime (verify f) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hl := hw.comp polyFirstFrame
  have h := combine Bool.and (polyGuard hx hl)
    ((polyPack hx (polyPack hl (hw.comp polyAfterFrame))).comp hf)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, pack]

open Polynomial in
/-- **FIVE CELLS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem fiveCells_mem_NP :
    fiveCellsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨f, hf, hs⟩ := testFits
  refine ⟨2 * ((X + 1) * (2 * (X + 1) + 1)) + 1 + X * (2 * (X * (2 * X + 1)) + 1),
    verify f, polyVerify hf, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := FiveCellsInstance) x with
    | none => simp [fiveCellsDec, hx] at h
    | some i =>
      simp only [fiveCellsDec, hx, decide_eq_true_eq] at h
      obtain ⟨hw, feas⟩ := h
      obtain ⟨b, hb, hbound⟩ := boundedLabels feas
      obtain ⟨hm, hn, hc⟩ := dimensions hx hw
      let l := bitEncode (List.range (x.length + 1))
      let w := bitEncode (matrix b)
      refine ⟨pack l w, ?_, ?_⟩
      · have hl : l.length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) :=
          bounded_nat_list_encode_length_le _ _ (by simp) fun _ hj => List.mem_range.mp hj
        have hw' : w.length ≤ x.length * (2 * (x.length * (2 * x.length + 1)) + 1) :=
          matrix_length hm hn (fun u => (hbound u).trans_le hc)
        simp [pack, length_delimit]
        omega
      · have hg : guardGrid x l = true := guard_range hx hw
        obtain ⟨a, ha, hl, hw'⟩ := guard_sound w hg
        have hi : a.i = i := Option.some.inj (a.input.symm.trans (ha ▸ hx))
        have ht : f (pack a.x (pack a.l a.w)) = true ↔ Fits a.i (lookup a.w) := hs a _ rfl
        rw [ha, hl, hw', hi] at ht
        simp only [verify, pack, firstFrame_delimit, afterFrame_delimit, hg, Bool.true_and]
        apply ht.mpr
        change Fits i (lookup (bitEncode (matrix b)))
        rw [lookup_matrix]
        exact hb
  · rintro ⟨w, -, hv⟩
    simp only [verify, Bool.and_eq_true] at hv
    obtain ⟨hg, ht⟩ := hv
    obtain ⟨a, hx, hl, hw⟩ := guard_sound (afterFrame w) hg
    rw [← hx]
    apply sound a
    apply (hs a _ rfl).mp
    rw [hx, hl, hw]
    exact ht

end MetaMathlibExt.Complexity.NPComplete.FiveCells
