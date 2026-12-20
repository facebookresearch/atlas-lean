/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BattleshipsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Enum
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Battleships belongs to NP

The certificate is the list of placements itself. The first cells are distinct and lie on
the board, so their number is at most the product of the lengths of the two tally lists.
The fleet list bounds the length of each ship, even though the multiplicities are binary.

The verifier counts entries satisfying a predicate of the entry and its index. It walks
frames with two binary counters: the current index and a running total. This also lets us
quantify over a list's indices and advance a coordinate by a bounded offset. No loop uses
a binary input number as its running time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Battleships

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan unframeBits polyBlocks)
open Cslib.Complexity.Karp.SSVerify (incB incB_encodeNat length_incB)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Counting with an index -/

private theorem polyInc : IsPolyTime (incB true) := by
  let step (c b : Bool) := (b && c, [b ^^ c])
  let finish (c : Bool) := if c then [true] else ([] : Bits)
  have h (c : Bool) : incB c = scan step finish c := by
    funext s
    induction s generalizing c with
    | nil => rfl
    | cons b s ih => simp [incB, scan, step, ih]
  rw [h]
  exact polyScan _ _ _

-- The fixed context, next index, running total and remaining frames.
private def registers (c j n xs : Bits) : Bits :=
  delimit c ++ (delimit j ++ (delimit n ++ xs))

private def tick (p : Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let j := firstFrame (afterFrame s)
  let n := firstFrame (afterFrame (afterFrame s))
  let xs := afterFrame (afterFrame (afterFrame s))
  if xs.isEmpty then s else
    registers c (incB true j)
      (if p (delimit c ++ (delimit (firstFrame xs) ++ j)) then incB true n else n)
      (afterFrame xs)

private theorem polyTick {p : Bits → Bool} (hp : IsPolyTime p) : IsPolyTime (tick p) := by
  have hj := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  have hn := ht.comp polyFirstFrame
  have hx := ht.comp polyAfterFrame
  have hb := (polyPack polyFirstFrame (polyPack (hx.comp polyFirstFrame) hj)).comp hp
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte (hx.comp polyIsEmpty) hid (polyPack polyFirstFrame (polyPack (hj.comp polyInc)
    (polyPack (polyIte hb (hn.comp polyInc) hn) (hx.comp polyAfterFrame))))

private theorem tick_bound (p : Bits → Bool) (s : Bits) :
    (bitEncode (tick p s)).length ≤ (bitEncode s).length + 21 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_afterFrame_le (afterFrame (afterFrame (afterFrame s)))
  have := length_incB true (firstFrame (afterFrame s))
  have := length_incB true (firstFrame (afterFrame (afterFrame s)))
  rw [length_bitEncode_bits, length_bitEncode_bits]
  simp only [tick, registers]
  split
  · omega
  · simp only [List.length_append, length_delimit]
    split <;> omega

section

variable {X α β : Type} [BitstringEncoding X] [BitstringEncoding α] [BitstringEncoding β]

private theorem decodePack {s t : Bits} {a : α} {b : β}
    (ha : bitDecode s = some a) (hb : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (u, v) => match bitDecode (α := α) u, bitDecode (α := β) v with
      | some x, some y => some (x, y)
      | _, _ => none) = _
  simp [ha, hb]

-- The maps need only agree with their specifications on strings that decode. They are
-- polynomial-time on all strings, including malformed inputs and noncanonical numerals.
private def Reads (f : X → α) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Tests (P : X → Prop) : Prop :=
  ∃ p : Bits → Bool, IsPolyTime p ∧ ∀ s x, bitDecode s = some x → (p s = true ↔ P x)

private theorem tick_correct {p : Bits → Bool} {c : Bits} {x : X}
    (hc : bitDecode c = some x) (q : α × ℕ → Bool)
    (hp : ∀ s y, bitDecode s = some (x, y) → p s = q y)
    (k : ℕ) {xs : Bits} {l : List α} (hl : bitDecode xs = some l) (hk : l.length ≤ k)
    (j n : ℕ) :
    (tick p)^[k] (registers c (encodeNat j) (encodeNat n) xs) =
      registers c (encodeNat (j + l.length)) (encodeNat (n + (l.zipIdx j).countP q)) [] := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some l at hl
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hl
  rw [blocks_decode_sound hps]
  clear hps
  have h := List.mapM_eq_some_iff_forall₂.mp hm
  clear hm hl
  induction h generalizing k j n with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero, List.zipIdx_nil,
      List.countP_nil]
    apply Function.iterate_fixed
    simp only [tick, registers, afterFrame_delimit, List.isEmpty_nil, ite_true]
  | @cons a b as bs ha _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons]
      have hne : (delimit a ++ (as.map delimit).flatten).isEmpty = false := by cases a <;> rfl
      have he := hp _ (b, j) (decodePack hc (decodePack ha (bitDecode_bitEncode j)))
      change p (delimit c ++ (delimit a ++ encodeNat j)) = q (b, j) at he
      have ht : tick p (registers c (encodeNat j) (encodeNat n)
          (delimit a ++ (as.map delimit).flatten)) =
          registers c (encodeNat (j + 1)) (encodeNat (n + (q (b, j)).toNat))
            (as.map delimit).flatten := by
        simp only [tick, registers, firstFrame_delimit, afterFrame_delimit, hne, he, incB_encodeNat]
        cases q (b, j) <;> rfl
      rw [ht, ih k (by simpa using hk : bs.length ≤ k)]
      simp only [List.length_cons, List.zipIdx_cons, List.countP_cons]
      cases q (b, j) <;> simp <;> congr 2 <;> omega

open Classical in
private theorem Reads.indexed {L : X → List α} {z : X → ℕ} {P : X → α × ℕ → Prop}
    (hl : Reads L) (hz : Reads z) (hp : Tests fun y : X × (α × ℕ) => P y.1 y.2) :
    Reads fun x => z x + (L x).zipIdx.countP (fun y => decide (P x y)) := by
  obtain ⟨r, hr, hL⟩ := hl
  obtain ⟨u, hu, hZ⟩ := hz
  obtain ⟨p, hpoly, hP⟩ := hp
  let start (s : Bits) := registers s [] (Cslib.Complexity.FramedCNF.normalizeNat (u s)) (r s)
  have hi : IsPolyTime start :=
    polyPack (f := fun s => s) ⟨Turing.idComputableInPolyTime bitEncode⟩
      (polyPack (polyConst []) (polyPack (hu.comp
        Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat) hr))
  have hloop := IsPolyTime.iterate (polyTick hpoly) 21 (tick_bound p)
  refine ⟨_, ((hi.comp hloop).comp (polyAfterFrame.comp polyAfterFrame)).comp polyFirstFrame,
    fun s x h => ?_⟩
  have hu' : decodeNat (u s) = z x := Option.some.inj (hZ s x h)
  have hi' : start s = registers s (encodeNat 0) (encodeNat (z x)) (r s) := by
    unfold start
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hu']
    rfl
  have hk : (L x).length ≤ (bitEncode (start s)).length + 1 := by
    have := decoded_list_length_le (hL s x h)
    simp only [length_bitEncode_bits, start, registers, List.length_append]
    omega
  have ht := tick_correct (p := p) h (fun y => decide (P x y))
    (fun t y hy => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hP t _ hy))
    _ (hL s x h) hk 0 (z x)
  simp only [Function.comp_apply, hi']
  rw [hi'] at ht
  rw [ht]
  simp only [registers, firstFrame_delimit, afterFrame_delimit]
  exact bitDecode_bitEncode _

/-! ### Expressions on decoded data -/

private theorem Reads.input : Reads (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (a : α) : Reads (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.fst {f : X → α × β} (h : Reads f) : Reads fun x => (f x).1 := by
  obtain ⟨r, hr, hf⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s x hx => (decode_pair_fields (hf s x hx)).1⟩

private theorem Reads.snd {f : X → α × β} (h : Reads f) : Reads fun x => (f x).2 := by
  obtain ⟨r, hr, hf⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s x hx => (decode_pair_fields (hf s x hx)).2⟩

private theorem Reads.lift {f : X → α} (h : Reads f) : Reads fun y : X × β => f y.1 := by
  obtain ⟨r, hr, hf⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun _ _ hx => hf _ _ (decode_pair_fields hx).1⟩

private theorem Reads.pair {f : X → α} {g : X → β} (h : Reads f) (k : Reads g) :
    Reads fun x => (f x, g x) := by
  obtain ⟨r, hr, hf⟩ := h
  obtain ⟨u, hu, hg⟩ := k
  exact ⟨_, polyPack hr hu, fun _ _ hx => decodePack (hf _ _ hx) (hg _ _ hx)⟩

private theorem Reads.cond {b : X → Bool} {f g : X → α} (hb : Reads b) (h : Reads f)
    (k : Reads g) : Reads fun x => if b x then f x else g x := by
  obtain ⟨t, ht, he⟩ := hb
  obtain ⟨r, hr, hf⟩ := h
  obtain ⟨u, hu, hg⟩ := k
  refine ⟨_, polyIte (polyHead ht) hr hu, fun s x hx => ?_⟩
  rw [bool_eq_of_decode (he s x hx)]
  dsimp only
  cases b x
  · exact hg _ _ hx
  · exact hf _ _ hx

private theorem Reads.isTrue {b : X → Bool} (hb : Reads b) : Tests fun x => b x = true := by
  obtain ⟨t, ht, he⟩ := hb
  refine ⟨_, polyHead ht, fun s x hx => ?_⟩
  rw [bool_eq_of_decode (he s x hx)]
  rfl

private theorem Reads.eq {f g : X → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun x => f x = g x := by
  obtain ⟨r, hr, hf⟩ := h
  obtain ⟨u, hu, hg⟩ := k
  refine ⟨_, polyNatEq hr hu, fun s x hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf s x hx), Option.some.inj (hg s x hx)]

private theorem Reads.lt {f g : X → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun x => f x < g x := by
  obtain ⟨r, hr, hf⟩ := h
  obtain ⟨u, hu, hg⟩ := k
  refine ⟨_, polyNatLt hr hu, fun s x hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf s x hx), Option.some.inj (hg s x hx)]

private theorem Reads.succ {f : X → ℕ} (h : Reads f) : Reads fun x => f x + 1 := by
  obtain ⟨r, hr, hf⟩ := h
  refine ⟨_, (hr.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
    polyInc, fun s x hx => ?_⟩
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    incB_encodeNat, Option.some.inj (hf s x hx)]
  exact bitDecode_bitEncode _

variable {P Q : X → Prop}

private theorem Tests.congr (h : Tests P) (he : ∀ x, P x ↔ Q x) : Tests Q :=
  (funext fun x => propext (he x)) ▸ h

private theorem Tests.and (h : Tests P) (k : Tests Q) : Tests fun x => P x ∧ Q x := by
  obtain ⟨p, hp, hP⟩ := h
  obtain ⟨q, hq, hQ⟩ := k
  exact ⟨_, combine Bool.and hp hq, fun s x hx => by rw [Bool.and_eq_true, hP s x hx, hQ s x hx]⟩

private theorem Tests.not (h : Tests P) : Tests fun x => ¬P x := by
  obtain ⟨p, hp, hP⟩ := h
  exact ⟨_, polyNotB hp, fun s x hx => by simp [← hP s x hx]⟩

private theorem Tests.imp (h : Tests P) (k : Tests Q) : Tests fun x => P x → Q x :=
  (h.and k.not).not.congr fun x => by simp

private theorem Tests.iff (h : Tests P) (k : Tests Q) : Tests fun x => P x ↔ Q x :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem Reads.le {f g : X → ℕ} (h : Reads f) (k : Reads g) : Tests fun x => f x ≤ g x :=
  (k.lt h).not.congr fun _ => not_lt

variable {L : X → List α}

private theorem Reads.allAt (hl : Reads L) {R : X → α → ℕ → Prop}
    (hp : Tests fun y : X × (α × ℕ) => R y.1 y.2.1 y.2.2) :
    Tests fun x => ∀ k : Fin (L x).length, R x (L x)[k] k := by
  classical
  have h := hl.indexed (P := fun x y => ¬R x y.1 y.2) (Reads.const 0) hp.not
  refine (h.eq (Reads.const 0)).congr fun x => ?_
  simp only [Nat.zero_add, List.countP_eq_zero, List.forall_mem_zipIdx', decide_eq_true_eq,
    not_not, Fin.forall_iff]
  rfl

private theorem Reads.allMem (hl : Reads L) {R : X → α → Prop}
    (hp : Tests fun y : X × (α × ℕ) => R y.1 y.2.1) :
    Tests fun x => ∀ a ∈ L x, R x a :=
  (hl.allAt (R := fun x a _ => R x a) hp).congr fun _ => List.forall_mem_iff_get.symm

private theorem Reads.anyMem (hl : Reads L) {R : X → α → Prop}
    (hp : Tests fun y : X × (α × ℕ) => R y.1 y.2.1) :
    Tests fun x => ∃ a ∈ L x, R x a :=
  (hl.allMem (R := fun x a => ¬R x a) hp.not).not.congr fun _ => by simp

private theorem Reads.allLt (hl : Reads L) {R : X → ℕ → Prop}
    (hp : Tests fun y : X × (α × ℕ) => R y.1 y.2.2) :
    Tests fun x => ∀ j < (L x).length, R x j :=
  (hl.allAt (R := fun x _ j => R x j) hp).congr fun _ => Fin.forall_iff

private theorem Reads.length (hl : Reads L) : Reads fun x => (L x).length := by
  classical
  have ht : Tests (fun _ : X × (α × ℕ) => True) :=
    ((Reads.const 0).eq (Reads.const 0)).congr fun _ => by simp
  simpa using hl.indexed (P := fun _ _ => True) (Reads.const 0) ht

private theorem Reads.count (hl : Reads L) {r : X → α → Bool}
    (hp : Tests fun y : X × (α × ℕ) => r y.1 y.2.1 = true) :
    Reads fun x => (L x).countP (r x) := by
  classical
  have h := hl.indexed (P := fun x y => r x y.1 = true) (Reads.const 0) hp
  have he (x : X) : (L x).countP (r x) = (L x).zipIdx.countP (fun y => r x y.1) := by
    simpa only [List.zipIdx_map_fst, Function.comp_def] using
      (List.countP_map (p := r x) (f := Prod.fst) (l := (L x).zipIdx))
  let q := fun x (y : α × ℕ) => @decide (r x y.1 = true) (Classical.propDecidable _)
  have hd (x : X) : (L x).zipIdx.countP (q x) = (L x).countP (r x) := by
    rw [he]
    exact List.countP_congr fun y _ => by simp only [q, decide_eq_true_eq]
  change Reads (fun x => 0 + (L x).zipIdx.countP (q x)) at h
  simpa only [hd, Nat.zero_add] using h

omit [BitstringEncoding α] in
open Classical in
private theorem index_card (l : List α) (R : ℕ → Prop) :
    l.zipIdx.countP (fun y => decide (R y.2)) = {j | j < l.length ∧ R j}.ncard := by
  let t := (List.range l.length).filter fun j => decide (R j)
  have he : {j | j < l.length ∧ R j} = (t.toFinset : Set ℕ) := by ext; simp [t]
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have h := List.countP_map (p := fun j => decide (R j)) (f := Prod.snd) (l := l.zipIdx)
  rw [List.zipIdx_map_snd, ← List.range_eq_range', List.countP_eq_length_filter] at h
  exact h.symm

private theorem Reads.cardFrom (hl : Reads L) {z : X → ℕ} (hz : Reads z) {R : X → ℕ → Prop}
    (hp : Tests fun y : X × (α × ℕ) => R y.1 y.2.2) :
    Reads fun x => z x + {j | j < (L x).length ∧ R x j}.ncard := by
  classical
  simpa only [index_card] using hl.indexed (P := fun x y => R x y.2) hz hp

private theorem Reads.card (hl : Reads L) {R : X → ℕ → Prop}
    (hp : Tests fun y : X × (α × ℕ) => R y.1 y.2.2) :
    Reads fun x => {j | j < (L x).length ∧ R x j}.ncard := by
  simpa only [Nat.zero_add] using hl.cardFrom (R := R) (Reads.const 0) hp

-- Add a bounded offset by counting the indices strictly below it.
private theorem Reads.advance (hl : Reads L) {z t : X → ℕ} (hz : Reads z) (ht : Reads t) :
    Reads fun x => z x + min (t x) (L x).length := by
  have he (x : X) : {j | j < (L x).length ∧ j < t x}.ncard = min (t x) (L x).length := by
    have hs : {j | j < (L x).length ∧ j < t x} =
        (Finset.range (min (t x) (L x).length) : Set ℕ) := by ext; simp [lt_min_iff, and_comm]
    rw [hs, Set.ncard_coe_finset, Finset.card_range]
  simpa only [he] using hl.cardFrom (R := fun x j => j < t x) hz
    (Reads.input.snd.snd.lt ht.lift)

end

/-! ### A finite check for the placement -/

private abbrev Cell := ℕ × ℕ

-- On long ships we deliberately inspect only the prefix indexed by the fleet list.
-- The fleet check independently rejects every such ship.
private def segment (F : List ℕ) (s : Ship) (t : ℕ) : Cell :=
  if s.2.1 then (s.1.1 + min t F.length, s.1.2) else (s.1.1, s.1.2 + min t F.length)

private def cells (F : List ℕ) (s : Ship) : Set Cell :=
  {p | ∃ t < F.length, t < s.2.2 ∧ p = segment F s t}

private def filled (F : List ℕ) (P : List Ship) (p : Cell) : Prop :=
  ∃ s ∈ P, p ∈ cells F s

private def fleet (F : List ℕ) (P : List Ship) : Prop :=
  (∀ k : Fin F.length, P.countP (fun s => s.2.2 = k.val + 1) = F[k]) ∧
    ∀ s ∈ P, s.2.2 ≤ F.length

private theorem fleet_iff (F : List ℕ) (P : List Ship) :
    fleet F P ↔ ∀ k, P.countP (fun s => s.2.2 = k + 1) = F.getD k 0 := by
  constructor
  · rintro ⟨h, hb⟩ k
    by_cases hk : k < F.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact h ⟨k, hk⟩
    · rw [List.getD_eq_default _ _ (by omega), List.countP_eq_zero]
      intro s hs
      have := hb s hs
      simp only [decide_eq_true_eq]
      omega
  · intro h
    constructor
    · intro k
      rw [h, List.getD_eq_getElem _ _ k.isLt]
      rfl
    · intro s hs
      by_contra! he
      have hp : 0 < P.countP (fun a => a.2.2 = (s.2.2 - 1) + 1) :=
        List.countP_pos_iff.mpr ⟨s, hs, by simp only [decide_eq_true_eq]; omega⟩
      rw [h, List.getD_eq_default _ _ (by omega)] at hp
      exact (lt_irrefl _ hp)

private def check (i : BattleshipsInstance) (P : List Ship) : Prop :=
  WellFormed i ∧ fleet i.2.2.1 P ∧
    (∀ s ∈ P, 0 < s.2.2 ∧ ∀ p ∈ cells i.2.2.1 s, p.1 < i.1.length ∧ p.2 < i.2.1.length) ∧
    (∀ c ∈ i.2.2.2, (filled i.2.2.1 P c.1 ↔ c.2 = true)) ∧
    (∀ a b : Fin P.length, a ≠ b →
      ∀ p ∈ cells i.2.2.1 P[a], ∀ q ∈ cells i.2.2.1 P[b], ¬Near p q) ∧
    (∀ r : Fin i.1.length, {c | c < i.2.1.length ∧ filled i.2.2.1 P (r, c)}.ncard = i.1[r]) ∧
    ∀ c : Fin i.2.1.length, {r | r < i.1.length ∧ filled i.2.2.1 P (r, c)}.ncard = i.2.1[c]

private theorem cells_eq {F : List ℕ} {s : Ship} (h : s.2.2 ≤ F.length) :
    cells F s = shipCells s := by
  ext p
  constructor
  · rintro ⟨t, ht, hs, rfl⟩
    exact ⟨t, hs, by simp only [segment, min_eq_left ht.le]⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht.trans_le h, ht, by simpa only [segment, min_eq_left (ht.le.trans h)] using he⟩

private theorem feasible_iff (i : BattleshipsInstance) :
    WellFormed i ∧ BattleshipsFeasible i ↔ ∃ P, check i P := by
  unfold BattleshipsFeasible check
  rw [← exists_and_left]
  refine exists_congr fun P => and_congr_right fun _ => ?_
  rw [← fleet_iff]
  refine and_congr_right fun hf => ?_
  have hc (s : Ship) (hs : s ∈ P) := cells_eq (hf.2 s hs)
  have ho : filled i.2.2.1 P = Occupied P := by
    funext p
    exact propext (exists_congr fun s => and_congr_right fun hs => by rw [hc s hs])
  have hi (j : Fin P.length) := hc P[j] (List.getElem_mem _)
  simp only [ho, hi]
  apply and_congr_left'
  exact forall_congr' fun s => forall_congr' fun hs => by rw [hc s hs]

/-! ### Polynomial time for each clause -/

section

variable {X : Type} [BitstringEncoding X] {F : X → List ℕ} {P : X → List Ship}
  {s : X → Ship} {p q : X → Cell}

private theorem Reads.sameCell (hp : Reads p) (hq : Reads q) : Tests fun x => p x = q x :=
  ((hp.fst.eq hq.fst).and (hp.snd.eq hq.snd)).congr fun _ => Prod.ext_iff.symm

private theorem Reads.near (hp : Reads p) (hq : Reads q) : Tests fun x => Near (p x) (q x) :=
  (hp.fst.le hq.fst.succ).and ((hq.fst.le hp.fst.succ).and
    ((hp.snd.le hq.snd.succ).and (hq.snd.le hp.snd.succ)))

private theorem Reads.segmentAt (hF : Reads F) (hs : Reads s) {t : X → ℕ} (ht : Reads t) :
    Reads fun x => segment (F x) (s x) (t x) :=
  hs.snd.fst.cond ((hF.advance hs.fst.fst ht).pair hs.fst.snd)
    (hs.fst.fst.pair (hF.advance hs.fst.snd ht))

private theorem Reads.allCells (hF : Reads F) (hs : Reads s) {R : X → Cell → Prop}
    (hp : Tests fun y : X × (ℕ × ℕ) => R y.1 (segment (F y.1) (s y.1) y.2.2)) :
    Tests fun x => ∀ a ∈ cells (F x) (s x), R x a := by
  have h := hF.allLt (R := fun x t => t < (s x).2.2 → R x (segment (F x) (s x) t))
    ((Reads.input.snd.snd.lt hs.lift.snd.snd).imp hp)
  refine h.congr fun x => ⟨?_, ?_⟩
  · rintro h _ ⟨t, ht, hlen, rfl⟩
    exact h t ht hlen
  · exact fun h t ht hlen => h _ ⟨t, ht, hlen, rfl⟩

private theorem Reads.inCells (hF : Reads F) (hs : Reads s) (hp : Reads p) :
    Tests fun x => p x ∈ cells (F x) (s x) := by
  have h := hF.allCells hs (R := fun x a => p x ≠ a)
    (hp.lift.sameCell (hF.lift.segmentAt hs.lift Reads.input.snd.snd)).not
  exact h.not.congr fun x => by
    constructor
    · exact fun hn => by_contra fun ha => hn fun a hmem he => ha (he.symm ▸ hmem)
    · exact fun hmem hn => hn _ hmem rfl

private theorem Reads.occupied (hF : Reads F) (hP : Reads P) (hp : Reads p) :
    Tests fun x => filled (F x) (P x) (p x) :=
  hP.anyMem (R := fun x a => p x ∈ cells (F x) a)
    (hF.lift.inCells Reads.input.snd.fst hp.lift)

private theorem Reads.fleetOk (hF : Reads F) (hP : Reads P) : Tests fun x => fleet (F x) (P x) := by
  apply Tests.and
  · apply hF.allAt (R := fun x n k => (P x).countP (fun a => a.2.2 = k + 1) = n)
    refine Reads.eq (Reads.count hP.lift
      (r := fun (y : X × ℕ × ℕ) a => decide (a.2.2 = y.2.2 + 1)) ?_) Reads.input.snd.fst
    exact (Reads.input.snd.fst.snd.snd.eq Reads.input.fst.snd.snd.succ).congr
      fun _ => by simp
  · exact hP.allMem (R := fun x a => a.2.2 ≤ (F x).length)
      (Reads.input.snd.fst.snd.snd.le hF.length.lift)

private theorem Reads.away (hF : Reads F) (hp : Reads p) (hs : Reads s) :
    Tests fun x => ∀ q ∈ cells (F x) (s x), ¬Near (p x) q :=
  hF.allCells hs (R := fun x q => ¬Near (p x) q)
    (hp.lift.near (hF.lift.segmentAt hs.lift Reads.input.snd.snd)).not

private theorem Reads.apart (hF : Reads F) (hs : Reads s) {t : X → Ship} (ht : Reads t) :
    Tests fun x => ∀ p ∈ cells (F x) (s x), ∀ q ∈ cells (F x) (t x), ¬Near p q :=
  hF.allCells hs (R := fun x p => ∀ q ∈ cells (F x) (t x), ¬Near p q)
    (hF.lift.away (hF.lift.segmentAt hs.lift Reads.input.snd.snd) ht.lift)

private theorem Reads.separated (hF : Reads F) (hP : Reads P) :
    Tests fun x => ∀ a b : Fin (P x).length, a ≠ b →
      ∀ p ∈ cells (F x) (P x)[a], ∀ q ∈ cells (F x) (P x)[b], ¬Near p q := by
  refine (hP.allAt (R := fun x s j => ∀ b : Fin (P x).length, j ≠ b.val →
    ∀ p ∈ cells (F x) s, ∀ q ∈ cells (F x) (P x)[b], ¬Near p q) ?_).congr
    (fun x => by simp only [ne_eq, Fin.val_inj])
  apply hP.lift.allAt (R := fun (y : X × Ship × ℕ) s j => y.2.2 ≠ j →
    ∀ p ∈ cells (F y.1) y.2.1, ∀ q ∈ cells (F y.1) s, ¬Near p q)
  exact (Reads.input.fst.snd.snd.eq Reads.input.snd.snd).not.imp
    (hF.lift.lift.apart Reads.input.fst.snd.fst Reads.input.snd.fst)

private theorem Reads.uniqueGivens {G : X → List (Cell × Bool)} (hg : Reads G) :
    Tests fun x => ((G x).map Prod.fst).Nodup := by
  refine (hg.allAt (R := fun x a j => ∀ b : Fin (G x).length, a.1 = (G x)[b].1 → j = b.val)
    ?_).congr ?_
  · apply hg.lift.allAt (R := fun (y : X × (Cell × Bool) × ℕ) b k =>
      y.2.1.1 = b.1 → y.2.2 = k)
    exact (Reads.input.fst.snd.fst.fst.sameCell Reads.input.snd.fst.fst).imp
      (Reads.input.fst.snd.snd.eq Reads.input.snd.snd)
  · intro x
    simp only [List.nodup_iff_injective_getElem, Function.Injective, Fin.forall_iff,
      List.length_map, List.getElem_map, Fin.mk.injEq]
    rfl

variable {i : X → BattleshipsInstance}

private theorem Reads.wellFormed (hi : Reads i) : Tests fun x => WellFormed (i x) := by
  refine Tests.and ?_ hi.snd.snd.snd.uniqueGivens
  apply hi.snd.snd.snd.allMem (R := fun x c =>
    c.1.1 < (i x).1.length ∧ c.1.2 < (i x).2.1.length)
  exact (Reads.input.snd.fst.fst.fst.lt hi.fst.length.lift).and
    (Reads.input.snd.fst.fst.snd.lt hi.snd.fst.length.lift)

private theorem Reads.inside (hi : Reads i) (hs : Reads s) : Tests fun x =>
    0 < (s x).2.2 ∧ ∀ p ∈ cells (i x).2.2.1 (s x),
      p.1 < (i x).1.length ∧ p.2 < (i x).2.1.length := by
  refine ((Reads.const 0).lt hs.snd.snd).and ?_
  apply hi.snd.snd.fst.allCells hs (R := fun x p =>
    p.1 < (i x).1.length ∧ p.2 < (i x).2.1.length)
  have h := (hi.snd.snd.fst.lift (β := ℕ × ℕ)).segmentAt hs.lift Reads.input.snd.snd
  exact (h.fst.lt hi.fst.length.lift).and (h.snd.lt hi.snd.fst.length.lift)

private theorem Reads.tallies (hi : Reads i) (hP : Reads P) : Tests fun x =>
    (∀ r : Fin (i x).1.length,
      {c | c < (i x).2.1.length ∧ filled (i x).2.2.1 (P x) (r, c)}.ncard = (i x).1[r]) ∧
    ∀ c : Fin (i x).2.1.length,
      {r | r < (i x).1.length ∧ filled (i x).2.2.1 (P x) (r, c)}.ncard = (i x).2.1[c] := by
  apply Tests.and
  · apply hi.fst.allAt (R := fun x n r =>
      {c | c < (i x).2.1.length ∧ filled (i x).2.2.1 (P x) (r, c)}.ncard = n)
    refine Reads.eq (hi.snd.fst.lift.card (R := fun (y : X × ℕ × ℕ) c =>
      filled (i y.1).2.2.1 (P y.1) (y.2.2, c)) ?_) Reads.input.snd.fst
    exact hi.snd.snd.fst.lift.lift.occupied hP.lift.lift
      (Reads.input.fst.snd.snd.pair Reads.input.snd.snd)
  · apply hi.snd.fst.allAt (R := fun x n c =>
      {r | r < (i x).1.length ∧ filled (i x).2.2.1 (P x) (r, c)}.ncard = n)
    refine Reads.eq (hi.fst.lift.card (R := fun (y : X × ℕ × ℕ) r =>
      filled (i y.1).2.2.1 (P y.1) (r, y.2.2)) ?_) Reads.input.snd.fst
    exact hi.snd.snd.fst.lift.lift.occupied hP.lift.lift
      (Reads.input.snd.snd.pair Reads.input.fst.snd.snd)

private theorem Reads.check (hi : Reads i) (hP : Reads P) : Tests fun x => check (i x) (P x) := by
  have hF := hi.snd.snd.fst
  refine hi.wellFormed.and ((hF.fleetOk hP).and (Tests.and ?_ (Tests.and ?_
    ((hF.separated hP).and (hi.tallies hP)))))
  · apply hP.allMem (R := fun x s => 0 < s.2.2 ∧ ∀ p ∈ cells (i x).2.2.1 s,
      p.1 < (i x).1.length ∧ p.2 < (i x).2.1.length)
    exact hi.lift.inside Reads.input.snd.fst
  · apply hi.snd.snd.snd.allMem (R := fun x c => filled (i x).2.2.1 (P x) c.1 ↔ c.2 = true)
    exact (hF.lift.occupied hP.lift Reads.input.snd.fst.fst).iff Reads.input.snd.fst.snd.isTrue

end

/-! ### The bit-string verifier -/

private def verify (p : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := BattleshipsInstance) q.1).isSome &&
    (bitDecode (α := List Ship) q.2).isSome && p (delimit q.1 ++ q.2)

private theorem polyVerify {p : Bits → Bool} (hp : IsPolyTime p) : IsPolyTime (verify p) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_list polyDecodable_nat
  have hc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable BattleshipsInstance := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_list (polyDecodable_prod hc polyDecodable_bool))))
  have hs : PolyDecodable (List Ship) := polyDecodable_list
    (polyDecodable_prod hc (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hs _ hw)) ((polyPack hx hw).comp hp)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### The certificate bound -/

private theorem first_mem {i : BattleshipsInstance} {P : List Ship} (h : check i P)
    {s : Ship} (hs : s ∈ P) : s.1 ∈ cells i.2.2.1 s := by
  rw [cells_eq (h.2.1.2 s hs)]
  exact ⟨0, (h.2.2.1 s hs).1, by simp⟩

-- Non-touching gives an injection into the grid even if the input asks for huge counts.
private theorem placements_le {i : BattleshipsInstance} {P : List Ship} (h : check i P) :
    P.length ≤ i.1.length * i.2.1.length := by
  have hmem (j : Fin P.length) : P[j].1 ∈ cells i.2.2.1 P[j] := first_mem h (List.getElem_mem _)
  have hb (j : Fin P.length) := (h.2.2.1 P[j] (List.getElem_mem _)).2 _ (hmem j)
  let pos : Fin P.length → Fin i.1.length × Fin i.2.1.length :=
    fun j => (⟨P[j].1.1, (hb j).1⟩, ⟨P[j].1.2, (hb j).2⟩)
  have hinj : Function.Injective pos := by
    intro a b he
    by_contra hne
    apply h.2.2.2.2.1 a b hne _ (hmem a) _ (hmem b)
    have hr : P[a].1.1 = P[b].1.1 := congrArg (fun t => t.1.val) he
    have hc : P[a].1.2 = P[b].1.2 := congrArg (fun t => t.2.val) he
    rw [Near, hr, hc]
    simp
  simpa using Fintype.card_le_of_injective pos hinj

private theorem certificate_bound {x : Bits} {i : BattleshipsInstance} {P : List Ship}
    (hx : bitDecode x = some i) (h : check i P) :
    (bitEncode P).length ≤ 14 * (x.length + 1) ^ 3 := by
  have hr := decoded_fst_list_length_le hx
  have hc := (decoded_fst_list_length_le (decode_pair_fields hx).2).trans (length_afterFrame_le x)
  have hf := (decoded_fst_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2).trans
    ((length_afterFrame_le _).trans (length_afterFrame_le x))
  have hp := (placements_le h).trans (Nat.mul_le_mul hr hc)
  have hs (s : Ship) (hs : s ∈ P) : (bitEncode s).length ≤ 7 * x.length + 6 := by
    have hb := (h.2.2.1 s hs).2 _ (first_mem h hs)
    have hsize (n : ℕ) (hn : n ≤ x.length) : n.size ≤ x.length :=
      Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
    have := hsize s.1.1 (hb.1.le.trans hr)
    have := hsize s.1.2 (hb.2.le.trans hc)
    have := hsize s.2.2 ((h.2.1.2 s hs).trans hf)
    change (delimit (bitEncode s.1) ++ (delimit [s.2.1] ++ encodeNat s.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
      BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.length_encodeNat]
    omega
  refine (MaximumLeafSpanningTree.length_encode_list_le P hs).trans ?_
  calc
    _ ≤ x.length * x.length * (2 * (7 * x.length + 6) + 1) := Nat.mul_le_mul_right _ hp
    _ ≤ 14 * (x.length + 1) ^ 3 := by nlinarith

/-- **BATTLESHIPS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem battleships_mem_NP :
    battleshipsDec ∈ Cslib.Complexity.NP := by
  classical
  have h : Tests (fun q : BattleshipsInstance × List Ship => check q.1 q.2) :=
    Reads.input.fst.check Reads.input.snd
  obtain ⟨p, hp, he⟩ := h
  refine ⟨Polynomial.C 14 * (Polynomial.X + 1) ^ 3, verify p, polyVerify hp, fun x => ?_⟩
  cases hx : bitDecode (α := BattleshipsInstance) x with
  | none => simp [battleshipsDec, hx, verify]
  | some i =>
    simp only [battleshipsDec, hx, decide_eq_true_eq, feasible_iff]
    constructor
    · rintro ⟨P, hc⟩
      refine ⟨bitEncode P, by simpa using certificate_bound hx hc, ?_⟩
      have hw := (he _ _ (decodePack hx (bitDecode_bitEncode P))).mpr hc
      simp [verify, hx, hw]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨P, hw⟩ := Option.isSome_iff_exists.mp hv.1.2
      exact ⟨P, (he _ _ (decodePack hx hw)).mp hv.2⟩

end MetaMathlibExt.Complexity.NPComplete.Battleships
