/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MagnetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Perm.Subperm

/-!
# MAGNETS belongs to NP

The certificate contains enumerations of the two axes and a table of signs. The verifier
checks the enumerations against the lengths of the clue lists. Thus even on malformed inputs
no loop runs to a binary bound. On each axis it recognises consecutive coordinates by the
absence of an intermediate coordinate. It counts matching frames by emitting one empty frame
per match, both to check the clues and to check exact coverage by dominoes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Magnets

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (unframeBits polyBlocks polyAppend)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Test := Bits → Bits → Bool
private abbrev Fast (P : Test) := ∀ {c x : Bits → Bits}, IsPolyTime c → IsPolyTime x →
  IsPolyTime fun s => P (c s) (x s)

local notation "F" => firstFrame
local notation "A" => afterFrame
local notation "N" => decodeNat
private abbrev pack (a b : Bits) : Bits := delimit a ++ b

private theorem fastAll {P : Test} (h : Fast P) : Fast (allF P) :=
  fun hc hx => polyAllF (P := P) (h polyFirstFrame polyAfterFrame) hc hx

private theorem nat_of_decode {b : Bits} {n : ℕ} (h : bitDecode b = some n) : N b = n :=
  Option.some.inj h

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {P : Test} (hx : bitDecode x = some l) (Q : α → Prop)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode hx (Q := fun a => decide (Q a)) (by
    intro b a ha; exact Bool.eq_iff_iff.mpr (by simp [h b a ha]))]
  simp

/-! ### Counting frames satisfying a test -/

-- The state is the context, the remaining frames and a unary accumulator.
private def tick (P : Test) (s : Bits) : Bits :=
  let xs := F (A s)
  let acc := A (A s)
  pack (F s) (pack (A xs) (if !xs.isEmpty && P (F s) (F xs) then false :: acc else acc))

private def marks (P : Test) (c x : Bits) : Bits :=
  let s := pack c (pack x [])
  A (A ((tick P)^[(bitEncode s).length + 1] s))

private theorem polyMarks {P : Test} (h : Fast P) {c x : Bits → Bits}
    (hc : IsPolyTime c) (hx : IsPolyTime x) : IsPolyTime fun s => marks P (c s) (x s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hs := ha.comp hf
  have ht := ha.comp ha
  have hp : IsPolyTime (tick P) := polyPack hf (polyPack (hs.comp ha)
    (polyIte (combine Bool.and (polyNotB (hs.comp polyIsEmpty)) (h hf (hs.comp hf)))
      (polyAppend (polyConst [false]) ht) ht))
  have hi := IsPolyTime.iterate hp 9 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have := length_frames (A s)
    have := length_afterFrame_le (F (A s))
    simp only [tick, pack, List.length_append, length_delimit]
    split
    · rw [List.length_cons]; omega
    · omega)
  exact ((polyPack hc (polyPack hx (polyConst []))).comp hi).comp ht

private theorem marks_eq {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {P : Test} (hx : bitDecode x = some l) (q : α → Bool)
    (h : ∀ b a, bitDecode b = some a → P c b = q a) :
    marks P c x = List.replicate (l.countP q) false := by
  have run : ∀ (k : ℕ) (bs : List Bits) (as : List α) (m : ℕ),
      List.Forall₂ (fun b a => bitDecode b = some a) bs as → bs.length ≤ k →
      A (A ((tick P)^[k] (pack c (pack (bs.map delimit).flatten (List.replicate m false))))) =
        List.replicate (as.countP q + m) false := by
    intro k
    induction k with
    | zero =>
      intro bs as m hf hl
      have : bs = [] := by simpa using hl
      subst bs; cases hf; simp [pack]
    | succ k ih =>
      intro bs as m hf hl
      rw [Function.iterate_succ_apply]
      cases hf with
      | nil =>
        simpa [tick, pack] using ih [] [] m .nil (by simp)
      | @cons b a bs as he hf =>
        have hn : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
          simp only [List.isEmpty_eq_false_iff]
          intro hh
          have := congrArg List.length hh
          simp [length_delimit] at this
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hl
        simp only [List.map_cons, List.flatten_cons, tick, pack, firstFrame_delimit,
          afterFrame_delimit, hn, h b a he, Bool.not_false, Bool.true_and, List.countP_cons]
        cases hq : q a
        · simpa [pack] using ih bs as m hf hl
        · simpa [pack, List.replicate_succ, Nat.add_assoc, Nat.add_comm 1 m] using
            ih bs as (m + 1) hf hl
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hl := blocks_length_le (fuel := x.length) hb
  rw [blocks_decode_sound hb] at hl ⊢
  unfold marks
  dsimp only
  apply (run _ bs l 0 (List.mapM_eq_some_iff_forall₂.mp hm) _)
  rw [length_bitEncode_bits]
  simp only [pack, List.length_append, length_delimit]
  omega

private theorem count_eq (n : ℕ) (d : Bits) :
    frameCountEq d (List.replicate n false) = true ↔ n = N d := by
  have he : List.replicate n false = bitEncode (List.replicate n (0 : ℕ)) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, ih]; rfl
  rw [he, frameCountEq_decode (bitDecode_bitEncode _)]
  simp

/-! ### Certifying an enumeration of an axis -/

private def Axis (n : ℕ) (x : Bits) : Prop :=
  ∃ l : List ℕ, bitDecode x = some l ∧ l.Perm (List.range n)

private def same (a b : Bits) : Bool := decide (N b = N a)

private def axisEntry (c a : Bits) : Bool :=
  decide (N a < N (F c)) && frameCountEq (bitEncode (1 : ℕ)) (marks same a (A c))

private def axisOK (d x : Bits) : Bool :=
  (bitDecode (α := List ℕ) x).isSome && frameCountEq d x && allF axisEntry (pack d x) x

private theorem fastAxis : Fast axisOK := by
  have he : Fast axisEntry := fun hc ha => combine Bool.and (polyNatLt ha (hc.comp polyFirstFrame))
    (polyFrameCountEq (polyConst _) (polyMarks (P := same) (fun hu hv => polyNatEq hv hu)
      ha (hc.comp polyAfterFrame)))
  intro _ _ hd hx
  exact combine Bool.and (combine Bool.and
    (polyDecodable_list polyDecodable_nat _ hx) (polyFrameCountEq hd hx))
    (fastAll he (polyPack hd hx) hx)

private theorem axis_iff (d x : Bits) : axisOK d x = true ↔ Axis (N d) x := by
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [axisOK, Axis, hx]
  | some l =>
    have h : allF axisEntry (pack d x) x = true ↔ ∀ a ∈ l, a < N d ∧ l.count a = 1 := by
      apply all_iff hx
      intro b a ha
      simp only [axisEntry, pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        decide_eq_true_eq, nat_of_decode ha]
      rw [marks_eq hx (fun y => y == a) (by
        intro u y hy
        apply Bool.eq_iff_iff.mpr
        simp [same, nat_of_decode hy, nat_of_decode ha]), count_eq,
        ← List.count_eq_countP, nat_of_decode (bitDecode_bitEncode (1 : ℕ))]
    simp only [axisOK, Axis, hx, Option.isSome_some, Bool.and_eq_true, true_and,
      frameCountEq_decode hx, decide_eq_true_eq, h, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨hl, he⟩
      have hn := List.nodup_iff_count_eq_one.mpr fun a ha => (he a ha).2
      exact (List.subperm_of_subset hn fun a ha => List.mem_range.mpr (he a ha).1).perm_of_length_le
        (by simp [hl])
    · intro hp
      exact ⟨by simpa using hp.length_eq, fun a ha => ⟨List.mem_range.mp (hp.mem_iff.mp ha),
        List.nodup_iff_count_eq_one.mp (hp.nodup_iff.mpr List.nodup_range) a ha⟩⟩

private theorem Axis.all {n : ℕ} {x c : Bits} {P : Test} (hx : Axis n x) (Q : Fin n → Prop)
    (h : ∀ b (j : Fin n), N b = j.val → (P c b = true ↔ Q j)) :
    allF P c x = true ↔ ∀ j, Q j := by
  obtain ⟨l, hl, hp⟩ := hx
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hl
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hl
  have he : bs.map N = l := by
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hm hp hl hb
    induction hf with
    | nil => rfl
    | cons ha _ ih => simp [nat_of_decode ha, ih]
  simp only [allF, hb, List.all_eq_true]
  constructor
  · intro ht j
    have hj := hp.mem_iff.mpr (List.mem_range.mpr j.isLt)
    rw [← he, List.mem_map] at hj
    obtain ⟨b, hmem, heq⟩ := hj
    exact (h b j heq).mp (ht b hmem)
  · intro ht b hmem
    have hi : N b ∈ l := he ▸ List.mem_map_of_mem (f := N) hmem
    exact (h b ⟨N b, List.mem_range.mp (hp.mem_iff.mp hi)⟩ rfl).mpr (ht _)

private theorem Axis.count {n : ℕ} {x c : Bits} {P : Test} (hx : Axis n x) (d : Bits)
    (q : ℕ → Bool) (h : ∀ b, P c b = q (N b)) :
    frameCountEq d (marks P c x) = true ↔
      (Finset.univ.filter fun j : Fin n => q j.val = true).card = N d := by
  obtain ⟨l, hl, hp⟩ := hx
  have hr : List.range n = List.ofFn (fun j : Fin n => j.val) := by
    apply List.ext_getElem <;> simp
  rw [marks_eq hl q (fun b a ha => by rw [h, nat_of_decode ha]), count_eq,
    hp.countP_eq, hr, List.countP_ofFn]

/-! ### Traversal and adjacency -/

private abbrev Cell (i : MagnetsInstance) := Fin i.2.1 × Fin i.1
private abbrev Pos := ℕ × ℕ

private def pos (p : Bits) : Pos := (N (F p), N (A p))

private theorem pos_decode {p : Bits} {a : Pos} (h : bitDecode p = some a) : pos p = a := by
  obtain ⟨hr, hc⟩ := decode_pair_fields h
  exact Prod.ext (nat_of_decode hr) (nat_of_decode hc)

-- The first two fields of the witness enumerate rows and columns. Its remaining bits
-- are interpreted as a table (missing entries can be read as blanks).
private def Axes (i : MagnetsInstance) (w : Bits) : Prop := Axis i.2.1 (F w) ∧ Axis i.1 (F (A w))

private def cells (P : Test) (w c : Bits) : Bool :=
  allF (fun t r => allF (fun u k => P (F u) (pack (A u) k)) (pack (F t) r) (A t))
    (pack c (F (A w))) (F w)

private theorem fastCells {P : Test} (h : Fast P) : Fast (cells P) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  intro _ _ hw hc
  unfold cells
  apply fastAll _ (polyPack hc ((hw.comp ha).comp hf)) (hw.comp hf)
  intro _ _ ht hr
  apply fastAll _ (polyPack (ht.comp hf) hr) (ht.comp ha)
  intro _ _ hu hk
  exact h (hu.comp hf) (polyPack (hu.comp ha) hk)

private theorem Axes.cells_iff {i : MagnetsInstance} {w c : Bits} {P : Test} (hw : Axes i w)
    (Q : Cell i → Prop) (h : ∀ p a, pos p = toNatPair a → (P c p = true ↔ Q a)) :
    cells P w c = true ↔ ∀ a, Q a := by
  rw [Prod.forall]
  apply hw.1.all
  intro r j hr
  simp only [pack, firstFrame_delimit, afterFrame_delimit]
  apply hw.2.all
  intro k l hk
  simpa only [pack, firstFrame_delimit, afterFrame_delimit] using
    h (pack r k) (j, l) (by simp [pos, pack, toNatPair, hr, hk])

private def next (x a b : Bits) : Bool :=
  decide (N a < N b) && allF (fun t k => !(decide (N (F t) < N k) && decide (N k < N (A t))))
    (pack a b) x

private def adj (w p q : Bits) : Bool :=
  ((next (F w) (F p) (F q) || next (F w) (F q) (F p)) && decide (N (A p) = N (A q))) ||
  ((next (F (A w)) (A p) (A q) || next (F (A w)) (A q) (A p)) && decide (N (F p) = N (F q)))

private theorem polyNext {x a b : Bits → Bits} (hx : IsPolyTime x) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => next (x s) (a s) (b s) := by
  apply combine Bool.and (polyNatLt ha hb)
  apply fastAll _ (polyPack ha hb) hx
  intro _ _ ht hk
  exact polyNotB (combine Bool.and (polyNatLt (ht.comp polyFirstFrame) hk)
    (polyNatLt hk (ht.comp polyAfterFrame)))

private theorem polyAdj {w p q : Bits → Bits} (hw : IsPolyTime w) (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime fun s => adj (w s) (p s) (q s) := by
  have hr := hw.comp polyFirstFrame
  have hk := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hp₁ := hp.comp polyFirstFrame
  have hp₂ := hp.comp polyAfterFrame
  have hq₁ := hq.comp polyFirstFrame
  have hq₂ := hq.comp polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (combine Bool.or (polyNext hr hp₁ hq₁) (polyNext hr hq₁ hp₁))
      (polyNatEq hp₂ hq₂))
    (combine Bool.and (combine Bool.or (polyNext hk hp₂ hq₂) (polyNext hk hq₂ hp₂))
      (polyNatEq hp₁ hq₁))

private theorem Axis.next_iff {n : ℕ} {x a b : Bits} (hx : Axis n x) (hb : N b < n) :
    next x a b = true ↔ N a + 1 = N b := by
  unfold next
  rw [Bool.and_eq_true, decide_eq_true_eq, hx.all (fun j => ¬ (N a < j.val ∧ j.val < N b))
    (by intro k j hk; simp [pack, hk]; omega)]
  constructor
  · rintro ⟨hlt, h⟩
    have := h ⟨N a + 1, by omega⟩
    dsimp at this
    omega
  · intro h
    exact ⟨by omega, fun j => by omega⟩

private theorem Axes.adj_iff {i : MagnetsInstance} {w p q : Bits} {a b : Cell i} (hw : Axes i w)
    (hp : pos p = toNatPair a) (hq : pos q = toNatPair b) :
    adj w p q = true ↔ (Grid i).Adj a b := by
  obtain ⟨hp₁, hp₂⟩ := Prod.mk.inj hp
  obtain ⟨hq₁, hq₂⟩ := Prod.mk.inj hq
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    hw.1.next_iff (hq₁.symm ▸ b.1.isLt : N (F q) < i.2.1),
    hw.1.next_iff (hp₁.symm ▸ a.1.isLt : N (F p) < i.2.1),
    hw.2.next_iff (hq₂.symm ▸ b.2.isLt : N (A q) < i.1),
    hw.2.next_iff (hp₂.symm ▸ a.2.isLt : N (A p) < i.1), hp₁, hp₂, hq₁, hq₂,
    Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

/-! ### The signs and local constraints -/

private def signOf (n : ℕ) : SignType := if n = 1 then 1 else if n = 2 then -1 else 0

private def value (w : Bits) (a : Pos) : SignType :=
  signOf (N (frameAt (bitEncode a.2) (frameAt (bitEncode a.1) (A (A w)))))

private def assignment (i : MagnetsInstance) (w : Bits) (a : Cell i) := value w (toNatPair a)

private theorem value_pos (w p : Bits) : value w (pos p) =
    signOf (N (frameAt (A p) (frameAt (F p) (A (A w))))) := by
  simp only [value, pos, frameAt, nat_of_decode (bitDecode_bitEncode (N (A p))),
    nat_of_decode (bitDecode_bitEncode (N (F p)))]

private theorem polyCase {w p : Bits → Bits} (hw : IsPolyTime w) (hp : IsPolyTime p)
    (f : SignType → Bits → Bool) (hf : ∀ a, IsPolyTime (f a)) :
    IsPolyTime fun s => f (value (w s) (pos (p s))) s := by
  have ht := polyFrameAt (hp.comp polyAfterFrame) (polyFrameAt (hp.comp polyFirstFrame)
    ((hw.comp polyAfterFrame).comp polyAfterFrame))
  have h := polyIteB (polyNatEq ht (polyConst (bitEncode (1 : ℕ)))) (hf 1)
    (polyIteB (polyNatEq ht (polyConst (bitEncode (2 : ℕ)))) (hf (-1)) (hf 0))
  convert h using 2 with s
  simp only [value_pos, signOf, Function.comp_apply, nat_of_decode (bitDecode_bitEncode (1 : ℕ)),
    nat_of_decode (bitDecode_bitEncode (2 : ℕ)), decide_eq_true_eq]
  split
  · rfl
  · split <;> rfl

private theorem polySigns (f : SignType → SignType → Bool) {w p q : Bits → Bits}
    (hw : IsPolyTime w) (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => f (value (w s) (pos (p s))) (value (w s) (pos (q s))) := by
  apply polyCase hw hp (fun a s => f a (value (w s) (pos (q s))))
  intro a
  apply polyCase hw hq (fun b _ => f a b)
  intro b
  exact polyHead (polyConst [f a b])

private def within (w p : Bits) : Bool := frameLt (F p) (F w) && frameLt (A p) (F (A w))

private def domino (w d : Bits) : Bool :=
  within w (F d) && within w (A d) && adj w (F d) (A d) &&
    decide ((value w (pos (F d)) : ℤ) + (value w (pos (A d)) : ℤ) = 0)

private def neighbours (w p : Bits) : Bool :=
  cells (fun t q => !(adj (F t) (A t) q) ||
    decide ((value (F t) (pos (A t)) = 0 ∧ value (F t) (pos q) = 0) ∨
      value (F t) (pos (A t)) ≠ value (F t) (pos q))) w (pack w p)

private theorem fastDomino : Fast domino := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hi : Fast within := fun hw hp => combine Bool.and (polyFrameLt (hp.comp hf) (hw.comp hf))
    (polyFrameLt (hp.comp ha) ((hw.comp ha).comp hf))
  intro _ _ hw hd
  have hp := hd.comp hf
  have hq := hd.comp ha
  exact combine Bool.and (combine Bool.and (combine Bool.and (hi hw hp) (hi hw hq))
    (polyAdj hw hp hq)) (polySigns (fun a b => decide ((a : ℤ) + (b : ℤ) = 0)) hw hp hq)

private theorem fastNeighbours : Fast neighbours := by
  intro _ _ hw hp
  unfold neighbours
  apply fastCells _ hw (polyPack hw hp)
  intro _ _ ht hq
  have hw' := ht.comp polyFirstFrame
  have hp' := ht.comp polyAfterFrame
  exact combine Bool.or (polyNotB (polyAdj hw' hp' hq))
    (polySigns (fun a b => decide ((a = 0 ∧ b = 0) ∨ a ≠ b)) hw' hp' hq)

private theorem Axes.within_iff {i : MagnetsInstance} {w : Bits} (hw : Axes i w) (p : Bits) :
    within w p = true ↔ ∃ a : Cell i, toNatPair a = pos p := by
  obtain ⟨rs, hr, hpr⟩ := hw.1
  obtain ⟨cs, hc, hpc⟩ := hw.2
  simp only [within, Bool.and_eq_true, frameLt_decode hr, frameLt_decode hc,
    hpr.length_eq, hpc.length_eq, List.length_range, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, hb⟩; exact ⟨(⟨_, ha⟩, ⟨_, hb⟩), rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj ha
    exact ⟨h₁ ▸ a.1.isLt, h₂ ▸ a.2.isLt⟩

private def Valid (i : MagnetsInstance) : Prop :=
  ∀ d ∈ i.2.2.1, ∃ a b : Cell i, toNatPair a = d.1 ∧ toNatPair b = d.2 ∧ (Grid i).Adj a b

private def Balanced (i : MagnetsInstance) (v : Cell i → SignType) : Prop :=
  ∀ d ∈ i.2.2.1, ∀ a b : Cell i, toNatPair a = d.1 → toNatPair b = d.2 →
    (v a : ℤ) + (v b : ℤ) = 0

private def Compatible (i : MagnetsInstance) (v : Cell i → SignType) : Prop :=
  ∀ a b, (Grid i).Adj a b → (v a = 0 ∧ v b = 0) ∨ v a ≠ v b

private theorem Axes.dominoes_iff {i : MagnetsInstance} {w D : Bits} (hw : Axes i w)
    (hD : bitDecode D = some i.2.2.1) :
    allF domino w D = true ↔ Valid i ∧ Balanced i (assignment i w) := by
  let Q := fun d : Pos × Pos => (∃ a b : Cell i, toNatPair a = d.1 ∧ toNatPair b = d.2 ∧
    (Grid i).Adj a b) ∧ (value w d.1 : ℤ) + (value w d.2 : ℤ) = 0
  have he : allF domino w D = true ↔ ∀ d ∈ i.2.2.1, Q d := by
    apply all_iff hD
    intro p d hd
    obtain ⟨hp, hq⟩ := decode_pair_fields hd
    have h₁ := pos_decode hp
    have h₂ := pos_decode hq
    simp only [domino, Bool.and_eq_true, hw.within_iff, h₁, h₂, decide_eq_true_eq, Q]
    constructor
    · rintro ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hg⟩, hz⟩
      exact ⟨⟨a, b, ha, hb, (hw.adj_iff (h₁.trans ha.symm) (h₂.trans hb.symm)).mp hg⟩, hz⟩
    · rintro ⟨⟨a, b, ha, hb, hg⟩, hz⟩
      exact ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, (hw.adj_iff (h₁.trans ha.symm) (h₂.trans hb.symm)).mpr hg⟩, hz⟩
  rw [he]
  constructor
  · intro h
    refine ⟨fun d hd => (h d hd).1, fun d hd a b ha hb => ?_⟩
    simpa only [assignment, ha, hb] using (h d hd).2
  · rintro ⟨hg, hz⟩ d hd
    obtain ⟨a, b, ha, hb, _⟩ := hg d hd
    exact ⟨hg d hd, by simpa only [assignment, ha, hb] using hz d hd a b ha hb⟩

private theorem Axes.neighbours_iff {i : MagnetsInstance} {w : Bits} (hw : Axes i w) :
    cells neighbours w w = true ↔ Compatible i (assignment i w) := by
  apply hw.cells_iff
  intro p a hp
  unfold neighbours
  apply hw.cells_iff
  intro q b hq
  simp only [pack, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, hw.adj_iff hp hq, decide_eq_true_eq, hp, hq, assignment]
  tauto

/-! ### Every square is covered exactly once -/

private def eqPos (p q : Bits) : Bool := decide (N (F p) = N (F q)) && decide (N (A p) = N (A q))

private def covered (D p : Bits) : Bool :=
  frameCountEq (bitEncode (1 : ℕ)) (marks (fun t d => eqPos (F d) t) p D ++
    marks (fun t d => eqPos (A d) t) p D)

private theorem fastCovered : Fast covered := by
  have he : Fast eqPos := fun hp hq => combine Bool.and
    (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
    (polyNatEq (hp.comp polyAfterFrame) (hq.comp polyAfterFrame))
  intro _ _ hd hp
  exact polyFrameCountEq (polyConst _) (polyAppend
    (polyMarks (P := fun t d => eqPos (F d) t) (fun ht hd => he (hd.comp polyFirstFrame) ht) hp hd)
    (polyMarks (P := fun t d => eqPos (A d) t) (fun ht hd => he (hd.comp polyAfterFrame) ht) hp hd))

private theorem eqPos_eq (p q : Bits) : eqPos p q = (pos p == pos q) := by
  apply Bool.eq_iff_iff.mpr
  simp [eqPos, pos]

private def ends (ds : List (Pos × Pos)) := ds.flatMap fun d => [d.1, d.2]

private theorem count_ends (ds : List (Pos × Pos)) (a : Pos) :
    (ends ds).count a = ds.countP (fun d => d.1 == a) + ds.countP (fun d => d.2 == a) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (d.1 :: d.2 :: ends ds).count a = _
    rw [List.count_cons, List.count_cons, ih, List.countP_cons, List.countP_cons]
    omega

private def Tiling (i : MagnetsInstance) : Prop :=
  (ends i.2.2.1).Perm ((List.range i.2.1).product (List.range i.1))

private theorem Axes.covered_iff {i : MagnetsInstance} {w D : Bits} (hw : Axes i w)
    (hD : bitDecode D = some i.2.2.1) (hg : Valid i) : cells covered w D = true ↔ Tiling i := by
  have h : cells covered w D = true ↔ ∀ a : Cell i, (ends i.2.2.1).count (toNatPair a) = 1 := by
    apply hw.cells_iff
    intro p a hp
    unfold covered
    rw [marks_eq hD (fun d => d.1 == toNatPair a) (by
          intro b d hd; rw [eqPos_eq, hp, pos_decode (decode_pair_fields hd).1]),
        marks_eq hD (fun d => d.2 == toNatPair a) (by
          intro b d hd; rw [eqPos_eq, hp, pos_decode (decode_pair_fields hd).2]),
        ← List.replicate_add, count_eq, nat_of_decode (bitDecode_bitEncode (1 : ℕ)), count_ends]
  rw [h, Tiling]
  let grid := (List.range i.2.1).product (List.range i.1)
  have mem (a : Cell i) : toNatPair a ∈ grid :=
    List.mem_product.mpr ⟨List.mem_range.mpr a.1.isLt, List.mem_range.mpr a.2.isLt⟩
  have sub : ends i.2.2.1 ⊆ grid := by
    intro p hp
    obtain ⟨d, hd, hpd⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, b, ha, hb, _⟩ := hg d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpd
    rcases hpd with rfl | rfl
    · exact ha ▸ mem a
    · exact hb ▸ mem b
  have one : ∀ p ∈ grid, grid.count p = 1 :=
    List.nodup_iff_count_eq_one.mp (List.nodup_range.product List.nodup_range)
  constructor
  · intro hc
    apply List.perm_iff_count.mpr
    rintro ⟨r, c⟩
    by_cases hm : (r, c) ∈ grid
    · rw [one _ hm]
      obtain ⟨hr, hk⟩ := List.mem_product.mp hm
      exact hc (⟨r, List.mem_range.mp hr⟩, ⟨c, List.mem_range.mp hk⟩)
    · exact (List.count_eq_zero_of_not_mem (fun h => hm (sub h))).trans
        (List.count_eq_zero_of_not_mem hm).symm
  · intro hp a
    exact (hp.count_eq _).trans (one _ (mem a))

/-! ### Row and column clues -/

private def coord (row : Bool) (j k : ℕ) : Pos := if row then (j, k) else (k, j)

private def hasSign (row : Bool) (z : SignType) (t k : Bits) : Bool :=
  decide (value (F t) (pos (if row then pack (A t) k else pack k (A t))) = z)

-- The context carries the witness, the transverse axis and the list of clue pairs.
private def line (row : Bool) (t j : Bits) : Bool :=
  let u := pack (F t) j
  let clues := frameAt j (A (A t))
  frameCountEq (F clues) (marks (hasSign row 1) u (F (A t))) &&
    frameCountEq (A clues) (marks (hasSign row (-1)) u (F (A t)))

private theorem fastSign (row : Bool) (z : SignType) : Fast (hasSign row z) := by
  intro t k ht hk
  have hp : IsPolyTime fun s => if row then pack (A (t s)) (k s) else pack (k s) (A (t s)) := by
    cases row
    · exact polyPack hk (ht.comp polyAfterFrame)
    · exact polyPack (ht.comp polyAfterFrame) hk
  exact polyCase (ht.comp polyFirstFrame) hp (fun a _ => decide (a = z))
    (fun a => polyHead (polyConst [decide (a = z)]))

private theorem fastLine (row : Bool) : Fast (line row) := by
  intro _ _ ht hj
  have hu := polyPack (ht.comp polyFirstFrame) hj
  have hx := (ht.comp polyAfterFrame).comp polyFirstFrame
  have hc := polyFrameAt hj ((ht.comp polyAfterFrame).comp polyAfterFrame)
  exact combine Bool.and
    (polyFrameCountEq (hc.comp polyFirstFrame) (polyMarks (fastSign row 1) hu hx))
    (polyFrameCountEq (hc.comp polyAfterFrame) (polyMarks (fastSign row (-1)) hu hx))

private def Counts {n m : ℕ} (v : Fin n → Fin m → SignType) (l : List Pos) : Prop :=
  ∀ j, (Finset.univ.filter fun k => v j k = 1).card = (l.getD j.val (0, 0)).1 ∧
    (Finset.univ.filter fun k => v j k = -1).card = (l.getD j.val (0, 0)).2

private theorem lines_iff (row : Bool) {n m : ℕ} {x y b : Bits} {l : List Pos}
    (hx : Axis n x) (hy : Axis m y) (hb : bitDecode b = some l) (hl : l.length = n) (w : Bits) :
    allF (line row) (pack w (pack y b)) x = true ↔
      Counts (fun (j : Fin n) (k : Fin m) => value w (coord row j.val k.val)) l := by
  apply hx.all
  intro u j hj
  have hlt : N u < l.length := by rw [hj, hl]; exact j.isLt
  have he : pos (frameAt u b) = l.getD j.val (0, 0) := by
    rw [pos_decode (frameAt_decode hb hlt), ← hj, List.getD_eq_getElem _ _ hlt]
  have hc (z : SignType) (d : Bits) :
      frameCountEq d (marks (hasSign row z) (pack w u) y) = true ↔
        (Finset.univ.filter fun k : Fin m => value w (coord row j.val k.val) = z).card = N d := by
    rw [hy.count d (fun k => decide (value w (coord row j.val k) = z)) (by
      intro k; cases row <;> simp [hasSign, pos, pack, coord, hj])]
    simp
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp he
  simp only [pos] at h₁ h₂
  simp only [line, pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    show ∀ z d, frameCountEq d (marks (hasSign row z) (delimit w ++ u) y) = true ↔ _ from hc,
    h₁, h₂]

/-! ### Putting the checks together -/

private def check (x w : Bits) : Bool :=
  let D := F (A (A x))
  let R := F (A (A (A x)))
  let C := A (A (A (A x)))
  let rows := F w
  let cols := F (A w)
  (frameCountEq (F (A x)) R && frameCountEq (F x) C) &&
    (axisOK (F (A x)) rows && axisOK (F x) cols) &&
    (allF domino w D && cells covered w D && cells neighbours w w &&
      allF (line true) (pack w (pack cols R)) rows &&
      allF (line false) (pack w (pack rows C)) cols)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MagnetsInstance) q.1).isSome && check q.1 q.2

private theorem fastCheck : Fast check := by
  intro _ _ hx hw
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have ht := (hx.comp ha).comp ha
  have hd := ht.comp hf
  have hr := (ht.comp ha).comp hf
  have hc := (ht.comp ha).comp ha
  have hrows := hw.comp hf
  have hcols := (hw.comp ha).comp hf
  have hh := (hx.comp ha).comp hf
  have hb := hx.comp hf
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameCountEq hh hr) (polyFrameCountEq hb hc))
    (combine Bool.and (fastAxis hh hrows) (fastAxis hb hcols)))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (fastAll fastDomino hw hd) (fastCells fastCovered hw hd)) (fastCells fastNeighbours hw hw))
      (fastAll (fastLine true) (polyPack hw (polyPack hcols hr)) hrows))
      (fastAll (fastLine false) (polyPack hw (polyPack hrows hc)) hcols))

private theorem polyVerify : IsPolyTime verify := by
  have hpos := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable MagnetsInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hpos hpos))
      (polyDecodable_prod (polyDecodable_list hpos) (polyDecodable_list hpos))))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (hinst _ hx) (fastCheck hx hw)) fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

private def Solves (i : MagnetsInstance) (v : Cell i → SignType) : Prop :=
  Balanced i v ∧ Compatible i v ∧ Counts (fun r c => v (r, c)) i.2.2.2.1 ∧
    Counts (fun c r => v (r, c)) i.2.2.2.2

private theorem check_iff {x : Bits} {i : MagnetsInstance} (hx : bitDecode x = some i) (w : Bits) :
    check x w = true ↔ Axes i w ∧ WellFormed i ∧ Solves i (assignment i w) := by
  obtain ⟨hb, ht⟩ := decode_pair_fields hx
  obtain ⟨hh, ht⟩ := decode_pair_fields ht
  obtain ⟨hd, ht⟩ := decode_pair_fields ht
  obtain ⟨hr, hc⟩ := decode_pair_fields ht
  simp only [check, Bool.and_eq_true, frameCountEq_decode hr, frameCountEq_decode hc,
    decide_eq_true_eq, axis_iff, nat_of_decode hb, nat_of_decode hh]
  constructor
  · rintro ⟨⟨⟨hl, hk⟩, hw⟩, ⟨⟨⟨hD, hcover⟩, hn⟩, hrow⟩, hcol⟩
    have ha : Axes i w := hw
    obtain ⟨hg, hz⟩ := (ha.dominoes_iff hd).mp hD
    exact ⟨ha, ⟨hl, hk, hg, (ha.covered_iff hd hg).mp hcover⟩, hz, ha.neighbours_iff.mp hn,
      (lines_iff true ha.1 ha.2 hr hl w).mp hrow, (lines_iff false ha.2 ha.1 hc hk w).mp hcol⟩
  · rintro ⟨ha, ⟨hl, hk, hg, hcover⟩, hz, hn, hrow, hcol⟩
    exact ⟨⟨⟨hl, hk⟩, ha⟩, ⟨⟨⟨(ha.dominoes_iff hd).mpr ⟨hg, hz⟩,
      (ha.covered_iff hd hg).mpr hcover⟩, ha.neighbours_iff.mpr hn⟩,
      (lines_iff true ha.1 ha.2 hr hl w).mpr hrow⟩, (lines_iff false ha.2 ha.1 hc hk w).mpr hcol⟩

/-! ### A short certificate for each solution -/

private def code : SignType → ℕ
  | .pos => 1
  | .neg => 2
  | .zero => 0

private def table {i : MagnetsInstance} (v : Cell i → SignType) : List (List ℕ) :=
  List.ofFn fun r : Fin i.2.1 => List.ofFn fun c : Fin i.1 => code (v (r, c))

private def cert {i : MagnetsInstance} (v : Cell i → SignType) : Bits :=
  pack (bitEncode (List.range i.2.1)) (pack (bitEncode (List.range i.1)) (bitEncode (table v)))

private theorem cert_axes {i : MagnetsInstance} (v : Cell i → SignType) : Axes i (cert v) := by
  simp only [Axes, cert, pack, firstFrame_delimit, afterFrame_delimit]
  exact ⟨⟨_, bitDecode_bitEncode _, .refl _⟩, ⟨_, bitDecode_bitEncode _, .refl _⟩⟩

private theorem read_ofFn {α : Type} [BitstringEncoding α] {n : ℕ} {x : Bits} {f : Fin n → α}
    (hx : bitDecode x = some (List.ofFn f)) (j : Fin n) :
    bitDecode (frameAt (bitEncode j.val) x) = some (f j) := by
  have hj := nat_of_decode (bitDecode_bitEncode j.val)
  have hl : N (bitEncode j.val) < (List.ofFn f).length := by simp
  simpa [hj] using frameAt_decode hx hl

private theorem cert_assignment {i : MagnetsInstance} (v : Cell i → SignType) :
    assignment i (cert v) = v := by
  funext a
  have ht : bitDecode (bitEncode (table v)) = some (table v) := bitDecode_bitEncode _
  unfold table at ht
  have he := nat_of_decode (read_ofFn (read_ofFn ht a.1) a.2)
  simp only [assignment, value, toNatPair, cert, table, pack, afterFrame_delimit, he, Prod.mk.eta]
  cases v a <;> rfl

private theorem cert_length {i : MagnetsInstance} {x : Bits} (hx : bitDecode x = some i)
    (hg : WellFormed i) (v : Cell i → SignType) : (cert v).length ≤ 24 * (x.length + 1) ^ 2 := by
  have ht := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2
  have hu := (length_afterFrame_le (A (A x))).trans
    ((length_afterFrame_le (A x)).trans (length_afterFrame_le x))
  have hr : i.2.1 ≤ x.length := hg.1 ▸ (decoded_fst_list_length_le ht).trans hu
  have hc : i.1 ≤ x.length := hg.2.1 ▸ (decoded_snd_list_length_le ht).trans hu
  have bound (n : ℕ) (hn : n ≤ x.length) :
      (bitEncode (List.range n)).length ≤ x.length * (2 * x.length + 1) :=
    bounded_nat_list_encode_length_le _ _ (by simpa using hn)
      fun _ h => (List.mem_range.mp h).trans_le hn
  have hrow : ∀ l ∈ table v, (bitEncode l).length ≤ x.length * (2 * 2 + 1) := by
    intro l hl
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl
    refine (list_nat_encode_length_le _ 2 ?_).trans (Nat.mul_le_mul_right _ (by simpa using hc))
    intro e he
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
    cases v (r, c) <;> decide
  have ht' := MaximumLeafSpanningTree.length_encode_list_le _ hrow
  have hlen : (table v).length ≤ x.length := by simpa [table] using hr
  have ht'' := ht'.trans (Nat.mul_le_mul_right _ hlen)
  have h₁ := bound _ hr
  have h₂ := bound _ hc
  simp only [cert, pack, List.length_append, length_delimit]
  nlinarith

/-- **MAGNETS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem magnets_mem_NP :
    magnetsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MagnetsInstance) x with
  | none => simp [magnetsDec, verify, hx]
  | some i =>
    simp only [magnetsDec, hx, decide_eq_true_eq, verify, Option.isSome_some, Bool.true_and,
      check_iff hx]
    constructor
    · rintro ⟨hg, v, hv⟩
      refine ⟨cert v, by simpa using cert_length hx hg v, cert_axes v, hg, ?_⟩
      rw [cert_assignment]
      exact hv
    · rintro ⟨w, -, -, hg, hv⟩
      exact ⟨hg, assignment i w, hv⟩

end MetaMathlibExt.Complexity.NPComplete.Magnets
