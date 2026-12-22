/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZigZagNumberlinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Zig-Zag Numberlink belongs to NP

The certificate gives the owner of each square by pointing to a terminal on the board. It lists
paths as sequences of coordinates, with both orientations available. A downward-closed list of
indices lets the verifier loop over the board and the positions in each path without ever
expanding a binary number into a loop bound. Only the completeness proof multiplies dimensions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Pos := ℕ × ℕ
private abbrev Board := ZigZagNumberlinkInstance
private abbrev Table := List (List Pos)
private abbrev Cert := List ℕ × Table × Table

/-! ### Reading the certificate

`Read f` produces a payload decoding to `f a`, and `Check P` decides `P a`, on **any** payload
that decodes to `a`. Under a frame loop the context becomes a pair of the old context and the
current element. Thus the same proofs handle noncanonical input and certificate payloads.
-/

section

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private def Read (f : Γ → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Check (P : Γ → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ P a)

private theorem pack_decode {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some l, some r => some (l, r)
      | _, _ => none) = some (a, b)
  simp [undelimit_delimit, hx, hy]

private theorem context : Read (fun a : Γ => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Read.const (b : α) : Read (fun _ : Γ => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Read.left {f : Γ → α × β} (hf : Read f) : Read fun a => (f a).1 := by
  obtain ⟨_, h, he⟩ := hf
  exact ⟨_, h.comp polyFirstFrame, fun s a ha => (decode_pair_fields (he s a ha)).1⟩

private theorem Read.right {f : Γ → α × β} (hf : Read f) : Read fun a => (f a).2 := by
  obtain ⟨_, h, he⟩ := hf
  exact ⟨_, h.comp polyAfterFrame, fun s a ha => (decode_pair_fields (he s a ha)).2⟩

private theorem Read.pair {f : Γ → α} {g : Γ → β} (hf : Read f) (hg : Read g) :
    Read fun a => (f a, g a) := by
  obtain ⟨_, h, he⟩ := hf
  obtain ⟨_, k, ke⟩ := hg
  exact ⟨_, polyPack h k, fun s a ha => pack_decode (he s a ha) (ke s a ha)⟩

private theorem Read.up {f : Γ → α} (hf : Read f) : Read fun a : Γ × β => f a.1 := by
  obtain ⟨_, h, he⟩ := hf
  exact ⟨_, polyFirstFrame.comp h, fun _ _ ha => he _ _ (decode_pair_fields ha).1⟩

private theorem arg : Read (fun a : Γ × α => a.2) := context.right

private theorem Check.congr {P Q : Γ → Prop} (h : Check P) (he : ∀ a, P a ↔ Q a) : Check Q :=
  (show P = Q from funext fun a => propext (he a)) ▸ h

private theorem Check.pull {P : α → Prop} {f : Γ → α} (hp : Check P) (hf : Read f) :
    Check fun a => P (f a) := by
  obtain ⟨_, h, he⟩ := hf
  obtain ⟨_, k, ke⟩ := hp
  exact ⟨_, h.comp k, fun s a ha => ke _ _ (he s a ha)⟩

variable {P Q : Γ → Prop}

private theorem Check.and (hp : Check P) (hq : Check Q) : Check fun a => P a ∧ Q a := by
  obtain ⟨_, h, he⟩ := hp
  obtain ⟨_, k, ke⟩ := hq
  exact ⟨_, combine Bool.and h k, fun s a ha => by simp [he s a ha, ke s a ha]⟩

private theorem Check.not (hp : Check P) : Check fun a => ¬ P a := by
  obtain ⟨_, h, he⟩ := hp
  exact ⟨_, polyNotB h, fun s a ha => by simp [← he s a ha]⟩

private theorem Check.or (hp : Check P) (hq : Check Q) : Check fun a => P a ∨ Q a := by
  obtain ⟨_, h, he⟩ := hp
  obtain ⟨_, k, ke⟩ := hq
  exact ⟨_, combine Bool.or h k, fun s a ha => by simp [he s a ha, ke s a ha]⟩

private theorem Check.imp (hp : Check P) (hq : Check Q) : Check fun a => P a → Q a :=
  (hp.not.or hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem Check.iff (hp : Check P) (hq : Check Q) : Check fun a => P a ↔ Q a :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem Read.all {f : Γ → List α} {p : Γ → α → Prop} (hf : Read f)
    (hp : Check fun a : Γ × α => p a.1 a.2) : Check fun a => ∀ x ∈ f a, p a x := by
  classical
  obtain ⟨g, h, he⟩ := hf
  obtain ⟨k, hk, ke⟩ := hp
  let body := fun c x => k (delimit c ++ x)
  have hb : IsPolyTime fun s => body (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hk
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF hb hid h, fun s a ha => ?_⟩
  rw [allF_decode (Q := fun x => decide (p a x)) (he s a ha)]
  · simp
  · intro x b hx
    exact Bool.eq_iff_iff.mpr ((ke _ _ (pack_decode ha hx)).trans decide_eq_true_iff.symm)

private theorem Read.any {f : Γ → List α} {p : Γ → α → Prop} (hf : Read f)
    (hp : Check fun a : Γ × α => p a.1 a.2) : Check fun a => ∃ x ∈ f a, p a x := by
  classical
  exact (hf.all (p := fun a x => ¬p a x) hp.not).not.congr fun _ => by simp

private theorem value {b : Bits} {n : ℕ} (h : bitDecode b = some n) : decodeNat b = n :=
  Option.some.inj h

private theorem Read.eq {f g : Γ → ℕ} (hf : Read f) (hg : Read g) : Check fun a => f a = g a := by
  obtain ⟨_, h, he⟩ := hf
  obtain ⟨_, k, ke⟩ := hg
  exact ⟨_, polyNatEq h k, fun s a ha => by simp [value (he s a ha), value (ke s a ha)]⟩

private theorem Read.same {f g : Γ → Pos} (hf : Read f) (hg : Read g) : Check fun a => f a = g a :=
  ((hf.left.eq hg.left).and (hf.right.eq hg.right)).congr fun _ => Prod.ext_iff.symm

variable {l : Γ → List α} {n : Γ → ℕ}

private theorem Read.bound (hn : Read n) (hl : Read l) : Check fun a => n a < (l a).length := by
  obtain ⟨_, h, he⟩ := hn
  obtain ⟨_, k, ke⟩ := hl
  exact ⟨_, polyFrameLt h k, fun s a ha => by simp [frameLt_decode (ke s a ha), value (he s a ha)]⟩

private theorem Read.len (hl : Read l) (hn : Read n) : Check fun a => (l a).length = n a := by
  obtain ⟨_, h, he⟩ := hn
  obtain ⟨_, k, ke⟩ := hl
  refine ⟨_, polyFrameCountEq h k, fun s a ha => ?_⟩
  simp [frameCountEq_decode (ke s a ha), value (he s a ha)]

private theorem Read.get (hl : Read l) (hn : Read n) (d : α) :
    Read fun a => (l a).getD (n a) d := by
  obtain ⟨_, h, he⟩ := hn
  obtain ⟨_, k, ke⟩ := hl
  refine ⟨_, polyIte (polyFrameLt h k) (polyFrameAt h k) (polyConst (bitEncode d)),
    fun s a ha => ?_⟩
  dsimp only
  rw [frameLt_decode (ke s a ha), ← value (he s a ha)]
  split
  · rename_i hlt
    have hlt' := of_decide_eq_true hlt
    rw [List.getD_eq_getElem _ _ hlt']
    exact frameAt_decode (ke s a ha) hlt'
  · rename_i hlt
    simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt (mt decide_eq_true hlt))]

-- A carry scan on the normalized little-endian digits gives the one-step test in the grid.
private def carry (c b : Bool) : Bool × Bits := (c && b, [b ^^ c])

private def finishCarry (c : Bool) : Bits := if c then [true] else []

private theorem scan_inc (n : ℕ) :
    scan carry finishCarry true (encodeNat n) = encodeNat (n + 1) := by
  have copy (xs : Bits) : scan carry finishCarry false xs = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [scan, carry, ih]
  have pos (p : PosNum) : scan carry finishCarry true (encodePosNum p) = encodePosNum p.succ := by
    induction p with
    | one => rfl
    | bit0 p => simp [encodePosNum, scan, carry, copy, PosNum.succ]
    | bit1 p ih => simp [encodePosNum, scan, carry, ih, PosNum.succ]
  simp only [encodeNat, Nat.cast_add, Nat.cast_one, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact pos p

private theorem Read.succ (hn : Read n) : Read fun a => n a + 1 := by
  obtain ⟨_, h, he⟩ := hn
  refine ⟨_, (h.comp NormalizeMachine.isPolyTime_normalizeNat).comp
    (polyScan carry finishCarry true), fun s a ha => ?_⟩
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, value (he s a ha), scan_inc]
  exact bitDecode_bitEncode _

end

/-! ### The local tests -/

private def inside (i : Board) (x : Pos) : Prop := x.1 < rows i ∧ x.2 < cols i

private def entry (i : Board) (x : Pos) : ℕ := (i.getD x.1 []).getD x.2 0

private def owner (i : Board) (o : Table) (x : Pos) : ℕ :=
  entry i ((o.getD x.1 []).getD x.2 (0, 0))

private def neighbors (x y : Pos) : Prop :=
  ((x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ x.2 = y.2) ∨
  ((x.2 + 1 = y.2 ∨ y.2 + 1 = x.2) ∧ x.1 = y.1)

private def closed (r : List ℕ) : Prop := ∀ k ∈ r, k = 0 ∨ ∃ j ∈ r, j + 1 = k

private def shape (i : Board) (r : List ℕ) : Prop :=
  closed r ∧ 0 < rows i ∧ 0 < cols i ∧ (∃ k ∈ r, rows i = k) ∧
    ∃ n ∈ r, cols i = n ∧ ∀ row ∈ i, row.length = n

private def every (i : Board) (r : List ℕ) (p : Pos → Prop) : Prop :=
  ∀ a ∈ r, ∀ b ∈ r, inside i (a, b) → p (a, b)

private def someCell (i : Board) (r : List ℕ) (p : Pos → Prop) : Prop :=
  ¬ every i r (fun x => ¬ p x)

private def paired (i : Board) (r : List ℕ) : Prop :=
  every i r fun s => entry i s ≠ 0 → someCell i r fun t =>
    s ≠ t ∧ entry i t = entry i s ∧ every i r fun u =>
      entry i u = entry i s → u = s ∨ u = t

private def route (i : Board) (r : List ℕ) (o : Table) (s t : Pos) (p : List Pos) : Prop :=
  (∀ x ∈ p, inside i x) ∧
  (∃ k ∈ r, p.length = k + 1 ∧ p.getD 0 (0, 0) = s ∧ p.getD k (0, 0) = t) ∧
  (∀ j ∈ r, j + 1 < p.length → neighbors (p.getD j (0, 0)) (p.getD (j + 1) (0, 0))) ∧
  (∀ j ∈ r, ∀ k ∈ r, j < p.length → k < p.length → p.getD j (0, 0) = p.getD k (0, 0) → j = k) ∧
  every i r fun x => (∃ y ∈ p, y = x) ↔ owner i o x = entry i s

private def accepts (i : Board) (w : Cert) : Prop :=
  shape i w.1 ∧ paired i w.1 ∧
  (every i w.1 fun x => someCell i w.1 fun s =>
    entry i s ≠ 0 ∧ entry i s = owner i w.2.1 x) ∧
  every i w.1 fun s => every i w.1 fun t =>
    entry i s ≠ 0 → entry i t = entry i s → s ≠ t → ∃ p ∈ w.2.2, route i w.1 w.2.1 s t p

section

variable {Γ : Type} [BitstringEncoding Γ] {i : Γ → Board} {r : Γ → List ℕ} {o : Γ → Table}
    {x y : Γ → Pos}

private theorem Read.firstRow (hi : Read i) : Read fun a => (i a).headD [] := by
  have e : (fun a => (i a).headD []) = (fun a => (i a).getD 0 []) := by
    funext a
    cases i a <;> rfl
  rw [e]
  exact hi.get (.const 0) []

private theorem Read.inside (hi : Read i) (hx : Read x) : Check fun a => inside (i a) (x a) :=
  (hx.left.bound hi).and (hx.right.bound hi.firstRow)

private theorem Read.entry (hi : Read i) (hx : Read x) : Read fun a => entry (i a) (x a) :=
  (hi.get hx.left []).get hx.right 0

private theorem Read.owner (hi : Read i) (ho : Read o) (hx : Read x) :
    Read fun a => owner (i a) (o a) (x a) :=
  hi.entry ((ho.get hx.left []).get hx.right (0, 0))

private theorem Read.neighbors (hx : Read x) (hy : Read y) : Check fun a => neighbors (x a) (y a) :=
  (((hx.left.succ.eq hy.left).or (hy.left.succ.eq hx.left)).and (hx.right.eq hy.right)).or
    (((hx.right.succ.eq hy.right).or (hy.right.succ.eq hx.right)).and (hx.left.eq hy.left))

private theorem Read.shape (hi : Read i) (hr : Read r) : Check fun a => shape (i a) (r a) := by
  unfold ZigZagNumberlink.shape closed rows cols
  refine Check.and (hr.all ?_) <| Check.and ((Read.const 0).bound hi) <|
    Check.and ((Read.const 0).bound hi.firstRow) <| Check.and (hr.any ?_) (hr.any ?_)
  · refine Check.or (arg.eq (.const 0)) (hr.up.any ?_)
    exact arg.succ.eq arg.up
  · exact hi.up.len arg
  · refine Check.and (hi.firstRow.up.len arg) (hi.up.all ?_)
    exact arg.len arg.up

private theorem Read.every {p : Γ → Pos → Prop} (hi : Read i) (hr : Read r)
    (hp : Check fun a : Γ × Pos => p a.1 a.2) : Check fun a => every (i a) (r a) (p a) := by
  unfold ZigZagNumberlink.every
  refine hr.all ?_
  refine hr.up.all ?_
  exact (hi.up.up.inside (arg.up.pair arg)).imp (hp.pull (context.up.up.pair (arg.up.pair arg)))

private theorem Read.someCell {p : Γ → Pos → Prop} (hi : Read i) (hr : Read r)
    (hp : Check fun a : Γ × Pos => p a.1 a.2) : Check fun a => someCell (i a) (r a) (p a) :=
  (hi.every (p := fun a x => ¬ p a x) hr hp.not).not

private theorem Read.paired (hi : Read i) (hr : Read r) : Check fun a => paired (i a) (r a) := by
  unfold ZigZagNumberlink.paired
  refine hi.every hr ?_
  have hs := (hi.up (β := Pos)).entry arg
  refine (hs.eq (.const 0)).not.imp (hi.up.someCell hr.up ?_)
  refine Check.and (arg.up.same arg).not <| Check.and ((hi.up.up.entry arg).eq hs.up)
    (hi.up.up.every hr.up.up ?_)
  exact ((hi.up.up.up.entry arg).eq hs.up.up).imp ((arg.same arg.up.up).or (arg.same arg.up))

private theorem Read.route {p : Γ → List Pos} (hi : Read i) (hr : Read r) (ho : Read o)
    (hs : Read x) (ht : Read y) (hp : Read p) :
    Check fun a => route (i a) (r a) (o a) (x a) (y a) (p a) := by
  unfold ZigZagNumberlink.route
  refine Check.and (hp.all ?_) <| Check.and (hr.any ?_) <| Check.and (hr.all ?_) <|
    Check.and (hr.all ?_) (hi.every hr ?_)
  · exact hi.up.inside arg
  · exact (hp.up.len arg.succ).and (((hp.up.get (.const 0) (0, 0)).same hs.up).and
      ((hp.up.get arg (0, 0)).same ht.up))
  · exact (arg.succ.bound hp.up).imp ((hp.up.get arg (0, 0)).neighbors
      (hp.up.get arg.succ (0, 0)))
  · refine hr.up.all ?_
    exact (arg.up.bound hp.up.up).imp ((arg.bound hp.up.up).imp
      (((hp.up.up.get arg.up (0, 0)).same (hp.up.up.get arg (0, 0))).imp (arg.up.eq arg)))
  · refine Check.iff (hp.up.any ?_) ((hi.up.owner ho.up arg).eq (hi.up.entry hs.up))
    exact arg.same arg.up

end

private theorem check_accepts : Check fun a : Board × Cert => accepts a.1 a.2 := by
  have hi := (context (Γ := Board × Cert)).left
  have hr := (arg (Γ := Board) (α := Cert)).left
  have ho := (arg (Γ := Board) (α := Cert)).right.left
  have hp := (arg (Γ := Board) (α := Cert)).right.right
  unfold accepts
  refine (hi.shape hr).and <| (hi.paired hr).and <| Check.and (hi.every hr ?_) (hi.every hr ?_)
  · refine hi.up.someCell hr.up ?_
    exact ((hi.up.up.entry arg).eq (.const 0)).not.and
      ((hi.up.up.entry arg).eq (hi.up.up.owner ho.up.up arg.up))
  · refine hi.up.every hr.up ?_
    refine ((hi.up.up.entry arg.up).eq (.const 0)).not.imp <|
      ((hi.up.up.entry arg).eq (hi.up.up.entry arg.up)).imp <|
      (arg.up.same arg).not.imp <| hp.up.up.any ?_
    exact hi.up.up.up.route hr.up.up.up ho.up.up.up arg.up.up arg.up arg

/-! ### From loops on payloads to the finite grid -/

private abbrev Cell (i : Board) := Fin (rows i) × Fin (cols i)

variable {i : Board} {r : List ℕ} {o : Table}

private def coord (x : Cell i) : Pos := (x.1, x.2)

private theorem coord_inj : Function.Injective (coord (i := i)) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem entry_coord (x : Cell i) : entry i (coord x) = square i x := rfl

private theorem neighbors_coord (x y : Cell i) :
    neighbors (coord x) (coord y) ↔ (Grid i).Adj x y := by
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, neighbors, coord,
    Fin.ext_iff]

private theorem closed.down (h : closed r) {j k : ℕ} (hk : k ∈ r) (hj : j ≤ k) : j ∈ r := by
  induction k with
  | zero => simpa [Nat.eq_zero_of_le_zero hj] using hk
  | succ k ih =>
    rcases hj.eq_or_lt with e | lt
    · exact e.symm ▸ hk
    obtain ⟨b, hb, eb⟩ := (h _ hk).resolve_left (Nat.succ_ne_zero _)
    exact ih (Nat.succ.inj eb ▸ hb) (Nat.le_of_lt_succ lt)

private theorem shape.rect (h : shape i r) : ∀ row ∈ i, row.length = cols i := by
  obtain ⟨n, _, hn, he⟩ := h.2.2.2.2
  exact fun row hrow => (he row hrow).trans hn.symm

private theorem every_iff (h : shape i r) {p : Pos → Prop} :
    every i r p ↔ ∀ x : Cell i, p (coord x) := by
  obtain ⟨hc, _, _, ⟨_, hm, rfl⟩, _, hn, rfl, _⟩ := h
  exact ⟨fun hp x => hp _ (hc.down hm x.1.isLt.le) _ (hc.down hn x.2.isLt.le)
    ⟨x.1.isLt, x.2.isLt⟩, fun hp a _ b _ hab => hp (⟨a, hab.1⟩, ⟨b, hab.2⟩)⟩

private theorem someCell_iff (h : shape i r) {p : Pos → Prop} :
    someCell i r p ↔ ∃ x : Cell i, p (coord x) := by
  classical
  simp [someCell, every_iff h]

private theorem board_count (h : shape i r) (c : ℕ) :
    i.flatten.count c = (Finset.univ.filter fun x : Cell i => square i x = c).card := by
  have row (a : Fin (rows i)) :
      List.ofFn (fun b : Fin (cols i) => square i (a, b)) = i[a.val] := by
    have ha := h.rect _ (List.getElem_mem a.isLt)
    apply List.ext_getElem
    · simp [ha]
    intro b _ hb
    rw [List.getElem_ofFn]
    simp only [square, List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ hb]
  conv_lhs => rw [List.count_flatten, ← List.ofFn_get i, List.map_ofFn, List.sum_ofFn]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change i[a.val].count c = _
  rw [← row a, List.count_ofFn, Finset.card_filter]

private theorem paired_iff (h : shape i r) : paired i r ↔ WellFormed i := by
  simp only [paired, every_iff h, someCell_iff h, entry_coord, ne_eq, coord_inj.eq_iff]
  constructor
  · intro hp
    refine ⟨h.2.1, h.2.2.1, h.rect, fun c hc hpos => ?_⟩
    have hcard := List.count_pos_iff.mpr hc
    rw [board_count h] at hcard ⊢
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard
    have es := (Finset.mem_filter.mp hs).2
    obtain ⟨t, hst, et, rest⟩ := hp s (es ▸ hpos.ne')
    refine Finset.card_eq_two.mpr ⟨s, t, hst, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun e => rest u (e.trans es.symm), ?_⟩
    rintro (rfl | rfl)
    · exact es
    · exact et.trans es
  · intro hw s hs
    let S := Finset.univ.filter fun x : Cell i => square i x = square i s
    have hmem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hc : 0 < i.flatten.count (square i s) := by
      rw [board_count h]
      exact Finset.card_pos.mpr ⟨s, hmem⟩
    have two := hw.2.2.2 _ (List.count_pos_iff.mp hc) (Nat.pos_of_ne_zero hs)
    rw [board_count h] at two
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp two
    have heq (x : Cell i) : square i x = square i s ↔ x = a ∨ x = b := by
      simpa using Finset.ext_iff.mp he x
    rcases (heq s).mp rfl with rfl | rfl
    · exact ⟨b, hab, (heq b).mpr (.inr rfl), fun u => (heq u).mp⟩
    · exact ⟨a, hab.symm, (heq a).mpr (.inl rfl), fun u hu => ((heq u).mp hu).symm⟩

/-! ### An accepted route is precisely the support of a simple walk -/

private theorem lift_positions {p : List Pos} (h : ∀ x ∈ p, inside i x) :
    ∃ q : List (Cell i), q.map coord = p := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons x p ih =>
    obtain ⟨q, rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    exact ⟨(⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩) :: q, rfl⟩

private theorem route_sound (h : shape i r) {s t : Cell i} {p : List Pos}
    (hp : route i r o (coord s) (coord t) p) :
    ∃ w : (Grid i).Walk s t, w.IsPath ∧ ∀ x, x ∈ w.support ↔ owner i o (coord x) = square i s := by
  obtain ⟨hin, ⟨k, hk, hl, hs, ht⟩, ha, hd, hm⟩ := hp
  have indices (j : ℕ) (hj : j < p.length) := h.1.down hk (show j ≤ k by omega)
  have chain : p.IsChain neighbors := by
    refine List.isChain_iff_getElem.mpr fun j hj => ?_
    have e := ha j (indices j (by omega)) hj
    rwa [List.getD_eq_getElem _ _ (show j < p.length by omega), List.getD_eq_getElem _ _ hj] at e
  have nd : p.Nodup := by
    refine List.nodup_iff_injective_getElem.mpr fun a b e => Fin.ext ?_
    apply hd _ (indices _ a.isLt) _ (indices _ b.isLt) a.isLt b.isLt
    rwa [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt]
  have hn := List.length_pos_iff.mp (show 0 < p.length by omega)
  have start : p.head hn = coord s := by
    rw [List.head_eq_getElem]
    rwa [List.getD_eq_getElem _ _ (show 0 < p.length by omega)] at hs
  have stop : p.getLast hn = coord t := by
    rw [List.getLast_eq_getElem, ← List.getD_eq_getElem _ (0, 0), hl, Nat.add_sub_cancel]
    exact ht
  obtain ⟨q, rfl⟩ := lift_positions hin
  have qn : q ≠ [] := by simpa using hn
  rw [List.head_map] at start
  rw [List.getLast_map] at stop
  have qc : q.IsChain (Grid i).Adj :=
    List.isChain_of_isChain_map coord (fun a b => (neighbors_coord a b).mp) chain
  let w := SimpleGraph.Walk.ofSupport q qn qc
  refine ⟨w.copy (coord_inj start) (coord_inj stop), ?_⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy,
    SimpleGraph.Walk.support_ofSupport]
  refine ⟨(List.nodup_map_iff coord_inj).mp nd, fun x => ?_⟩
  simpa only [exists_eq_right, List.mem_map_of_injective coord_inj, entry_coord] using
    (every_iff h).mp hm x

private theorem route_complete (h : shape i r) {s t : Cell i} (w : (Grid i).Walk s t)
    (hw : w.IsPath) (hk : w.length ∈ r)
    (hm : ∀ x, x ∈ w.support ↔ owner i o (coord x) = square i s) :
    route i r o (coord s) (coord t) (w.support.map coord) := by
  let p := w.support.map coord
  have hl : p.length = w.length + 1 := by simp [p]
  have hn := List.length_pos_iff.mp (show 0 < p.length by omega)
  have hd : p.Nodup := hw.support_nodup.map coord_inj
  have chain : p.IsChain neighbors :=
    List.isChain_map_of_isChain coord (fun a b => (neighbors_coord a b).mpr) w.isChain_adj_support
  refine ⟨?_, ⟨_, hk, hl, ?_, ?_⟩, ?_, ?_, (every_iff h).mpr ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨a.1.isLt, a.2.isLt⟩
  · rw [List.getD_eq_getElem _ _ (show 0 < p.length by omega), ← List.head_eq_getElem hn,
      List.head_map, w.head_support]
  · have he : p.getLast hn = coord t := by rw [List.getLast_map, w.getLast_support]
    rwa [List.getLast_eq_getElem, ← List.getD_eq_getElem _ (0, 0), hl, Nat.add_sub_cancel] at he
  · intro j _ hj
    rw [List.getD_eq_getElem _ _ (show j < p.length from Nat.lt_of_succ_lt hj),
      List.getD_eq_getElem _ _ hj]
    exact List.isChain_iff_getElem.mp chain j hj
  · intro j _ k _ hj hk
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
    exact hd.getElem_inj_iff.mp
  · intro x
    simpa only [exists_eq_right, List.mem_map_of_injective coord_inj, entry_coord] using hm x

/-! ### Polynomial certificate size -/

private theorem sound {w : Cert} (ha : accepts i w) :
    WellFormed i ∧ ZigZagNumberlinkFeasible i := by
  obtain ⟨h, hp, ho, hw⟩ := ha
  simp only [every_iff h, someCell_iff h, entry_coord, ne_eq, coord_inj.eq_iff] at ho hw
  refine ⟨(paired_iff h).mp hp, fun x => owner i w.2.1 (coord x), fun x => ?_,
    fun s t hs ht hst => ?_⟩
  · obtain ⟨s, hs, he⟩ := ho x
    exact ⟨s, Nat.pos_of_ne_zero hs, he⟩
  · obtain ⟨p, _, hroute⟩ := hw s t hs.ne' ht hst
    exact route_sound h hroute

private def short (i : Board) (n : ℕ) (p : List Pos) : Prop :=
  p.length ≤ n ∧ ∀ x ∈ p, inside i x

-- Each row of the owner table and each path has at most `n` coordinates. Apply the
-- graph-colouring bound to each of these lists of pairs, accounting for the outer framing.
private theorem table_length {n : ℕ} (hm : rows i ≤ n) (hn : cols i ≤ n) (l : Table)
    (hs : ∀ p ∈ l, short i n p) :
    (bitEncode l).length ≤ l.length * (2 * (n * (6 * n + 3)) + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    obtain ⟨hl, hin⟩ := hs p List.mem_cons_self
    have hp := (GraphColoring.Verification.witness_length_le p n fun x hx =>
      ⟨(hin x hx).1.trans_le hm, (hin x hx).2.trans_le hn⟩).trans (Nat.mul_le_mul_right _ hl)
    have ht := ih fun q hq => hs _ (List.mem_cons_of_mem _ hq)
    change (delimit (bitEncode p) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul l.length, one_mul]
    omega

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let row := C 2 * (X * (C 6 * X + C 3)) + 1
  C 2 * ((X + 1) * (C 2 * (X + 1) + 1)) + 1 + (C 2 * (X * row) + 1 + X * X * row)

private theorem cert_length {n : ℕ} (hm : rows i ≤ n) (hn : cols i ≤ n) {l : Table}
    (ho : o.length ≤ n) (hso : ∀ p ∈ o, short i n p)
    (hl : l.length ≤ n * n) (hsl : ∀ p ∈ l, short i n p) :
    (bitEncode (List.range (n + 1), o, l)).length ≤ budget.eval n := by
  have hr := bounded_nat_list_encode_length_le (List.range (n + 1)) (n + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have ho' := (table_length hm hn o hso).trans (Nat.mul_le_mul_right _ ho)
  have hl' := (table_length hm hn l hsl).trans (Nat.mul_le_mul_right _ hl)
  change (delimit (bitEncode (List.range (n + 1))) ++
    (delimit (bitEncode o) ++ bitEncode l)).length ≤ _
  simp only [List.length_append, length_delimit, budget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  omega

private theorem cells_le {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i) :
    Fintype.card (Cell i) ≤ x.length := by
  have e : i.map List.length = i.map (fun _ => cols i) :=
    List.map_congr_left fun a ha => hw.2.2.1 a ha
  have h := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hx
  rw [e] at h
  simpa [Cell, rows] using h

private def pointers (f : Cell i → Cell i) : Table :=
  List.ofFn fun a => List.ofFn fun b => coord (f (a, b))

private theorem owner_pointers (f : Cell i → Cell i) (x : Cell i) :
    owner i (pointers f) (coord x) = square i (f x) := by
  simp [owner, pointers, coord, List.getD, entry, square]

private theorem complete {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : ZigZagNumberlinkFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ budget.eval x.length ∧ accepts i w := by
  classical
  have hc := cells_le hx hw
  have prod : rows i * cols i ≤ x.length := by simpa [Cell] using hc
  have hm := (Nat.le_mul_of_pos_right (rows i) hw.2.1).trans prod
  have hn := (Nat.le_mul_of_pos_left (cols i) hw.1).trans prod
  let indices := List.range (x.length + 1)
  have h : shape i indices := by
    refine ⟨?_, hw.1, hw.2.1, ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩,
      _, List.mem_range.mpr (Nat.lt_succ_of_le hn), rfl, hw.2.2.1⟩
    rintro (_ | k) hk
    · exact .inl rfl
    · exact .inr ⟨k, List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hk)), rfl⟩
  obtain ⟨labels, hlabels, paths⟩ := hf
  obtain ⟨f, hterminal⟩ := Classical.axiomOfChoice hlabels
  have own (a : Cell i) : owner i (pointers f) (coord a) = labels a :=
    (owner_pointers f a).trans (hterminal a).2
  -- Index by ordered endpoints, leaving an empty list for non-pairs. No orientation convention
  -- is needed and at most the square of the number of cells many lists are written.
  have choosePath (st : Cell i × Cell i) : ∃ p, short i x.length p ∧
      (square i st.1 ≠ 0 → square i st.2 = square i st.1 → st.1 ≠ st.2 →
        route i indices (pointers f) (coord st.1) (coord st.2) p) := by
    obtain ⟨s, t⟩ := st
    dsimp only
    by_cases ok : square i s ≠ 0 ∧ square i t = square i s ∧ s ≠ t
    · obtain ⟨w, hp, hs⟩ := paths s t (Nat.pos_of_ne_zero ok.1) ok.2.1 ok.2.2
      have hl := hp.support_nodup.length_le_card.trans hc
      refine ⟨w.support.map coord, ⟨by simpa only [List.length_map] using hl, ?_⟩,
        fun _ _ _ => route_complete h w hp ?_ ?_⟩
      · intro y hy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
        exact ⟨a.1.isLt, a.2.isLt⟩
      · rw [SimpleGraph.Walk.length_support] at hl
        exact List.mem_range.mpr (by omega)
      · intro a
        rw [own]
        exact hs a
    · exact ⟨[], by simp [short], fun a b c => (ok ⟨a, b, c⟩).elim⟩
  obtain ⟨path, hpath⟩ := Classical.axiomOfChoice choosePath
  let ps := Finset.univ.toList.map path
  refine ⟨(indices, pointers f, ps), cert_length hm hn ?_ ?_ ?_ ?_, h,
    (paired_iff h).mpr hw, ?_, ?_⟩
  · simpa [pointers] using hm
  · intro p hp
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨by simpa using hn, fun y hy => ?_⟩
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨(f (a, b)).1.isLt, (f (a, b)).2.isLt⟩
  · simpa [ps] using Nat.mul_le_mul hc hc
  · intro p hp
    obtain ⟨st, _, rfl⟩ := List.mem_map.mp hp
    exact (hpath st).1
  · exact (every_iff h).mpr fun a => (someCell_iff h).mpr
      ⟨f a, (hterminal a).1.ne', (hterminal a).2.trans (own a).symm⟩
  · refine (every_iff h).mpr fun s => (every_iff h).mpr fun t hs ht hst => ?_
    exact ⟨path (s, t), List.mem_map.mpr ⟨(s, t), by simp, rfl⟩,
      (hpath (s, t)).2 hs ht (fun e => hst (congrArg coord e))⟩

/-! ### The decision problem on arbitrary bit strings -/

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x y,
    v (x, y) = true ↔ ∃ (i : Board) (w : Cert),
      bitDecode x = some i ∧ bitDecode y = some w ∧ accepts i w := by
  obtain ⟨test, ht, he⟩ := check_accepts
  let v := fun z : Bits × Bits => (bitDecode (α := Board) z.1).isSome &&
    (bitDecode (α := Cert) z.2).isSome && test (delimit z.1 ++ z.2)
  refine ⟨v, ?_, fun x y => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have ha := polyFirstFrame.comp hu
    have hb := polyAfterFrame.comp hu
    have hi : PolyDecodable Board := polyDecodable_list (polyDecodable_list polyDecodable_nat)
    have table : PolyDecodable Table := polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    have hw : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod table table)
    refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ ha) (hw _ hb))
      ((polyPack ha hb).comp ht)) ?_
    rintro ⟨x, y⟩
    have e : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
    simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, v]
  · cases hx : bitDecode (α := Board) x with
    | none => simp [v, hx]
    | some i =>
      cases hy : bitDecode (α := Cert) y with
      | none => simp [v, hy]
      | some w => simp [v, hx, hy, he _ _ (pack_decode hx hy)]

/-- **ZIG-ZAG NUMBERLINK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem zigZagNumberlink_mem_NP :
    zigZagNumberlinkDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, he⟩ := verifier
  refine ⟨budget, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Board) x with
  | none => simp [zigZagNumberlinkDec, hx, he]
  | some i =>
    simp only [zigZagNumberlinkDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hl, ha⟩ := complete hx hw hf
      exact ⟨bitEncode w, hl, (he _ _).mpr ⟨i, w, hx, bitDecode_bitEncode _, ha⟩⟩
    · rintro ⟨y, _, hy⟩
      obtain ⟨j, w, hj, _, ha⟩ := (he _ _).mp hy
      exact Option.some.inj (hj.symm.trans hx) ▸ sound ha

end MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink
