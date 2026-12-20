/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AkariDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.ProdSigma

/-!
# Akari belongs to NP

A certificate gives bulb positions and a list of indices covering both dimensions. Checking
successor closure up to each dimension lets us use frame loops for the whole board and for every
line of sight. We treat the bulbs as a set even if the list repeats positions: a numbered wall
gets one mark per direction in which there is a neighbouring bulb. Two extra marks account for
the offset of the wall label.

`Reads` and `Checks` keep track of the raw polynomial-time algorithms while letting the checks
refer to the decoded values. In particular they do not assume canonical encodings on input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Akari

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open StreamScan (polyAppend polyBlocks unframeBits unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

section Frames

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

-- A polynomial-time map on raw strings taking every code of `a` to a code of `f a`.
private def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ {s a}, bitDecode s = some a → bitDecode (g s) = some (f a)

-- A test on raw strings required to agree with `P` on every successful decode.
private def Checks (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ {s a}, bitDecode s = some a → (g s = true ↔ P a)

private theorem decodePair {s t : Bits} {a : A} {b : B}
    (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  unfold bitDecode BitstringEncoding.instProd
  simp [hs, ht]

private theorem Reads.input : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode _⟩

private theorem Reads.fst {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun ha => (decode_pair_fields (h ha)).1⟩

private theorem Reads.snd {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun ha => (decode_pair_fields (h ha)).2⟩

-- Preserve a reference to the outer input when entering a frame loop.
private theorem Reads.up {f : A → B} (h : Reads f) : Reads (fun p : A × D => f p.1) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun ha => h (decode_pair_fields ha).1⟩

private theorem Reads.item : Reads (fun p : A × B => p.2) := Reads.input.snd

private theorem Reads.getD {f : A → List B} {j : A → ℕ} (hf : Reads f) (hj : Reads j) (d : B) :
    Reads (fun a => (f a).getD (j a) d) := by
  obtain ⟨g, hg, hf⟩ := hf
  obtain ⟨k, hk, hj⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hg) (polyFrameAt hk hg) (polyConst (bitEncode d)), ?_⟩
  intro s a ha
  have he : decodeNat (k s) = j a := Option.some.inj (hj ha)
  dsimp only
  rw [frameLt_decode (hf ha), ← he]
  by_cases h : decodeNat (k s) < (f a).length
  · simpa only [h, decide_true, ite_true, List.getD_eq_getElem _ _ h] using
      frameAt_decode (hf ha) h
  · simp [h]

variable {P Q : A → Prop}

private theorem Checks.and (h : Checks P) (k : Checks Q) : Checks (fun a => P a ∧ Q a) := by
  obtain ⟨_, hg, h⟩ := h
  obtain ⟨_, hk, k⟩ := k
  exact ⟨_, combine Bool.and hg hk, fun ha => by simp only [Bool.and_eq_true, h ha, k ha]⟩

private theorem Checks.or (h : Checks P) (k : Checks Q) : Checks (fun a => P a ∨ Q a) := by
  obtain ⟨_, hg, h⟩ := h
  obtain ⟨_, hk, k⟩ := k
  exact ⟨_, combine Bool.or hg hk, fun ha => by simp only [Bool.or_eq_true, h ha, k ha]⟩

private theorem Checks.not (h : Checks P) : Checks (fun a => ¬P a) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, polyNotB hg, fun ha => by simp [← h ha]⟩

private theorem Checks.imp (h : Checks P) (k : Checks Q) : Checks (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using h.not.or k

private theorem Checks.all {f : A → List B} {R : A → B → Prop} (hf : Reads f)
    (h : Checks fun p : A × B => R p.1 p.2) : Checks fun a => ∀ b ∈ f a, R a b := by
  classical
  obtain ⟨g, hg, hf⟩ := hf
  obtain ⟨t, ht, h⟩ := h
  let test := fun (c b : Bits) => t (delimit c ++ b)
  have hp : IsPolyTime fun s => test (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp ht
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAllF hp hi hg, ?_⟩
  intro s a ha
  rw [allF_decode (Q := fun b => decide (R a b)) (hf ha) (fun b y hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact h (decodePair ha hb))]
  simp

private theorem Checks.any {f : A → List B} {R : A → B → Prop} (hf : Reads f)
    (h : Checks fun p : A × B => R p.1 p.2) : Checks fun a => ∃ b ∈ f a, R a b := by
  simpa using (Checks.all (R := fun a b => ¬R a b) hf h.not).not

variable {f g : A → ℕ}

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Checks (fun a => f a = g a) := by
  obtain ⟨_, hu, hf⟩ := hf
  obtain ⟨_, hv, hg⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun ha => by
    rw [decide_eq_true_eq, Option.some.inj (hf ha), Option.some.inj (hg ha)]⟩

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Checks (fun a => f a < g a) := by
  obtain ⟨_, hu, hf⟩ := hf
  obtain ⟨_, hv, hg⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun ha => by
    rw [decide_eq_true_eq, Option.some.inj (hf ha), Option.some.inj (hg ha)]⟩

private theorem Reads.succEq (hf : Reads f) (hg : Reads g) : Checks (fun a => f a + 1 = g a) := by
  obtain ⟨_, hu, hf⟩ := hf
  obtain ⟨_, hv, hg⟩ := hg
  exact ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hu (polyConst [true]) hv, fun ha => by
    rw [decide_eq_true_eq, Option.some.inj (hf ha), Option.some.inj (hg ha)]; rfl⟩

private theorem Reads.inBounds {l : A → List B} (hf : Reads f) (hl : Reads l) :
    Checks fun a => f a < (l a).length := by
  obtain ⟨_, hu, hf⟩ := hf
  obtain ⟨_, hv, hl⟩ := hl
  exact ⟨_, polyFrameLt hu hv, fun ha => by
    rw [frameLt_decode (hl ha), decide_eq_true_eq, Option.some.inj (hf ha)]⟩

private theorem Reads.sameLength {l r : A → List B} (hl : Reads l) (hr : Reads r) :
    Checks fun a => (l a).length = (r a).length := by
  obtain ⟨_, hu, hl⟩ := hl
  obtain ⟨_, hv, hr⟩ := hr
  have ht : IsPolyTime fun _ : Bits => true := polyHead (polyConst [true])
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) ht (polyConst []) hu hv, ?_⟩
  intro s a ha
  rw [all2_decode (Q := fun _ _ => true) (hl ha) (hr ha) (fun _ _ _ _ _ _ => rfl)]
  simp

end Frames

/-! ### Counting neighbouring bulbs without counting repeats -/

private abbrev Bulbs := List (ℕ × ℕ)

private def neighbours (l : Bulbs) (r c : ℕ) : ℕ :=
  (l.dedup.filter fun b => (b.1 == r + 1 && b.2 == c) || (b.1 + 1 == r && b.2 == c) ||
    (b.1 == r && b.2 == c + 1) || (b.1 == r && b.2 + 1 == c)).length

section Marks

variable {A : Type} [BitstringEncoding A]

-- Each `false` is a complete frame with an empty payload.
private def Marks (f : A → ℕ) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ {s a}, bitDecode s = some a → g s = List.replicate (f a) false

private theorem Marks.add {f g : A → ℕ} (hf : Marks f) (hg : Marks g) :
    Marks fun a => f a + g a := by
  obtain ⟨_, hu, hf⟩ := hf
  obtain ⟨_, hv, hg⟩ := hg
  exact ⟨_, polyAppend hu hv, fun ha => by simp only [hf ha, hg ha, List.replicate_add]⟩

private theorem Marks.wall {f g : A → ℕ} (hf : Marks f) (hg : Reads g) :
    Checks fun a => 2 + f a = g a := by
  have two : Marks (fun _ : A => 2) := ⟨_, polyConst [false, false], fun _ => rfl⟩
  obtain ⟨_, hu, hf⟩ := two.add hf
  obtain ⟨_, hv, hg⟩ := hg
  refine ⟨_, polyFrameCountEq hv hu, ?_⟩
  intro s a ha
  have dec (n : ℕ) : bitDecode (List.replicate n false) = some (List.replicate n (0 : ℕ)) := by
    have e : List.replicate n false = bitEncode (List.replicate n (0 : ℕ)) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, List.replicate_succ, ih]; rfl
    rw [e, bitDecode_bitEncode]
  rw [hf ha, frameCountEq_decode (dec _), List.length_replicate, decide_eq_true_eq,
    Option.some.inj (hg ha)]

variable {l : A → Bulbs} {p q : A → ℕ × ℕ → Bool}

-- A single direction contains at most one distinct bulb, so an existential test suffices.
private theorem Marks.direction (hl : Reads l)
    (hp : Checks fun u : A × (ℕ × ℕ) => p u.1 u.2 = true)
    (huniq : ∀ a x y, p a x = true → p a y = true → x = y) :
    Marks fun a => ((l a).dedup.filter (p a)).length := by
  obtain ⟨t, ht, he⟩ := Checks.any (R := fun a b => p a b = true) hl hp
  refine ⟨_, polyIte ht (polyConst [false]) (polyConst []), ?_⟩
  intro s a ha
  dsimp only
  rw [if_congr (he ha) rfl rfl]
  split
  · next h =>
      obtain ⟨x, hx, px⟩ := h
      have hm : x ∈ (l a).dedup.filter (p a) := List.mem_filter.mpr ⟨by simpa, px⟩
      have hu : ∀ y ∈ (l a).dedup.filter (p a), y = x :=
        fun y hy => huniq a y x (List.mem_filter.mp hy).2 px
      have hn := (List.nodup_dedup (l a)).filter (p a)
      generalize (l a).dedup.filter (p a) = ys at hm hu hn ⊢
      match ys with
      | [] => simp at hm
      | [_] => rfl
      | y :: z :: ys =>
        have hyz := (hu y (by simp)).trans (hu z (by simp)).symm
        exact (List.nodup_cons.mp hn).1 (by simp [hyz]) |>.elim
  · next h =>
      have hz : (l a).dedup.filter (p a) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        obtain ⟨hb, pb⟩ := List.mem_filter.mp hb
        exact h ⟨b, by simpa using hb, pb⟩
      rw [hz]; rfl

private theorem Marks.union (hp : Marks fun a => ((l a).dedup.filter (p a)).length)
    (hq : Marks fun a => ((l a).dedup.filter (q a)).length)
    (hd : ∀ a b, p a b = true → q a b = true → False) :
    Marks fun a => ((l a).dedup.filter fun b => p a b || q a b).length := by
  have e (a : A) (bs : Bulbs) : (bs.filter fun b => p a b || q a b).length =
      (bs.filter (p a)).length + (bs.filter (q a)).length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have := hd a b
      cases h : p a b <;> cases k : q a b <;> simp [h, k, ih] at * <;> omega
  simp_rw [e]
  exact hp.add hq

private theorem marks_neighbours {r c : A → ℕ} (hl : Reads l) (hr : Reads r) (hc : Reads c) :
    Marks fun a => neighbours (l a) (r a) (c a) := by
  unfold neighbours
  refine Marks.union (Marks.union (Marks.union ?_ ?_ ?_) ?_ ?_) ?_ ?_
  · refine Marks.direction hl ?_ ?_
    · simp only [Bool.and_eq_true, beq_iff_eq, eq_comm (a := Prod.fst _)]
      exact (hr.up.succEq Reads.item.fst).and (Reads.item.snd.eq hc.up)
    · simp only [Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]; intros; omega
  · refine Marks.direction hl ?_ ?_
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact (Reads.item.fst.succEq hr.up).and (Reads.item.snd.eq hc.up)
    · simp only [Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]; intros; omega
  · simp only [Bool.and_eq_true, beq_iff_eq]; intros; omega
  · refine Marks.direction hl ?_ ?_
    · simp only [Bool.and_eq_true, beq_iff_eq, eq_comm (a := Prod.snd _)]
      exact (Reads.item.fst.eq hr.up).and (hc.up.succEq Reads.item.snd)
    · simp only [Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]; intros; omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; intros; omega
  · refine Marks.direction hl ?_ ?_
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact (Reads.item.fst.eq hr.up).and (Reads.item.snd.succEq hc.up)
    · simp only [Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]; intros; omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; intros; omega

end Marks

/-! ### The certificate and its check -/

private abbrev Certificate := List ℕ × Bulbs

private abbrev firstRow (i : AkariInstance) := i.getD 0 []

private abbrev cell (i : AkariInstance) (r c : ℕ) := (i.getD r []).getD c 1

private def Covers (i : AkariInstance) (js : List ℕ) : Prop :=
  (∃ z ∈ js, z = 0) ∧ ∀ j ∈ js, j < i.length ∨ j < (firstRow i).length → ∃ k ∈ js, j + 1 = k

private def Sees (i : AkariInstance) (js : List ℕ) (b : ℕ × ℕ) (r c : ℕ) : Prop :=
  (b.1 = r ∧ ∀ k ∈ js, (min b.2 c < k ∧ k < max b.2 c) → cell i r k = 0) ∨
  (b.2 = c ∧ ∀ k ∈ js, (min b.1 r < k ∧ k < max b.1 r) → cell i k c = 0)

private def Placed (i : AkariInstance) (l : Bulbs) : Prop :=
  ∀ b ∈ l, b.1 < i.length ∧ b.2 < (firstRow i).length ∧ cell i b.1 b.2 = 0

private def Passes (i : AkariInstance) (js : List ℕ) (l : Bulbs) : Prop :=
  WellFormed i ∧ Covers i js ∧ Placed i l ∧
  (∀ b ∈ l, ∀ d ∈ l, b ≠ d → ¬Sees i js b d.1 d.2) ∧
  ∀ r ∈ js, ∀ c ∈ js, r < i.length → c < (firstRow i).length →
    (cell i r c = 0 → ∃ b ∈ l, Sees i js b r c) ∧
    (2 ≤ cell i r c → 2 + neighbours l r c = cell i r c)

section Tests

variable {A : Type} [BitstringEncoding A] {i : A → AkariInstance} {js : A → List ℕ}
  {l : A → Bulbs} {r c : A → ℕ}

private theorem Reads.row (hi : Reads i) : Reads (fun a => firstRow (i a)) :=
  hi.getD (.const 0) []

private theorem Reads.cell (hi : Reads i) (hr : Reads r) (hc : Reads c) :
    Reads (fun a => Akari.cell (i a) (r a) (c a)) := (hi.getD hr []).getD hc 1

private theorem checks_wellFormed (hi : Reads i) : Checks (fun a => WellFormed (i a)) := by
  unfold WellFormed
  simp only [← not_lt]
  exact .all hi (.all Reads.item (.and (((Reads.const 6).lt Reads.item).not)
    (.all hi.up.up (Reads.item.sameLength hi.row.up.up.up))))

private theorem checks_covers (hi : Reads i) (hj : Reads js) :
    Checks (fun a => Covers (i a) (js a)) := by
  unfold Covers
  exact .and (.any hj (Reads.item.eq (.const 0))) (.all hj
    (.imp (.or (Reads.item.inBounds hi.up) (Reads.item.inBounds hi.row.up))
      (.any hj.up (Reads.item.up.succEq Reads.item))))

private theorem checks_sees {b : A → ℕ × ℕ} (hi : Reads i) (hj : Reads js)
    (hb : Reads b) (hr : Reads r) (hc : Reads c) :
    Checks fun a => Sees (i a) (js a) (b a) (r a) (c a) := by
  simp only [Sees, min_lt_iff, lt_max_iff]
  exact .or
    (.and (hb.fst.eq hr) (.all hj (.imp
      (.and (.or (hb.snd.up.lt Reads.item) (hc.up.lt Reads.item))
        (.or (Reads.item.lt hb.snd.up) (Reads.item.lt hc.up)))
      ((hi.up.cell hr.up Reads.item).eq (.const 0)))))
    (.and (hb.snd.eq hc) (.all hj (.imp
      (.and (.or (hb.fst.up.lt Reads.item) (hr.up.lt Reads.item))
        (.or (Reads.item.lt hb.fst.up) (Reads.item.lt hr.up)))
      ((hi.up.cell Reads.item hc.up).eq (.const 0)))))

private theorem checks_cell (hi : Reads i) (hj : Reads js) (hl : Reads l)
    (hr : Reads r) (hc : Reads c) : Checks fun a =>
    r a < (i a).length → c a < (firstRow (i a)).length →
    (cell (i a) (r a) (c a) = 0 → ∃ b ∈ l a, Sees (i a) (js a) b (r a) (c a)) ∧
    (2 ≤ cell (i a) (r a) (c a) → 2 + neighbours (l a) (r a) (c a) = cell (i a) (r a) (c a)) := by
  have h := hi.cell hr hc
  simp only [← not_lt]
  exact .imp (hr.inBounds hi) (.imp (hc.inBounds hi.row) (.and
    (.imp (h.eq (.const 0)) (.any hl (checks_sees hi.up hj.up Reads.item hr.up hc.up)))
    (.imp (h.lt (.const 2)).not ((marks_neighbours hl hr hc).wall h))))

private theorem checks_passes (hi : Reads i) (hj : Reads js) (hl : Reads l) :
    Checks fun a => Passes (i a) (js a) (l a) := by
  simp only [Passes, Placed, ne_eq, Prod.ext_iff]
  exact .and (checks_wellFormed hi) (.and (checks_covers hi hj) (.and
    (.all hl (.and (Reads.item.fst.inBounds hi.up) (.and (Reads.item.snd.inBounds hi.row.up)
      ((hi.up.cell Reads.item.fst Reads.item.snd).eq (.const 0)))))
    (.and (.all hl (.all hl.up (.imp
      (.not (.and (Reads.item.up.fst.eq Reads.item.fst) (Reads.item.up.snd.eq Reads.item.snd)))
      (.not (checks_sees hi.up.up hj.up.up Reads.item.up Reads.item.fst Reads.item.snd)))))
      (.all hj (.all hj.up (checks_cell hi.up.up hj.up.up hl.up.up Reads.item.up Reads.item))))))

end Tests

/-! ### Soundness and completeness -/

variable {i : AkariInstance} {js : List ℕ} {l : Bulbs}

private theorem Covers.mem (h : Covers i js) {j : ℕ}
    (hj : j < i.length ∨ j < (firstRow i).length) : j ∈ js := by
  induction j with
  | zero => simpa using h.1
  | succ n ih =>
    have hn : n < i.length ∨ n < (firstRow i).length := by omega
    obtain ⟨k, hk, he⟩ := h.2 n (ih hn) hn
    exact he.symm ▸ hk

-- Between two legal endpoints every possible blocker has an index in the certificate.
private theorem sees_iff (h : Covers i js) {b : ℕ × ℕ} {r c : ℕ}
    (hb : b.1 < i.length) (hb' : b.2 < (firstRow i).length)
    (hr : r < i.length) (hc : c < (firstRow i).length) :
    Sees i js b r c ↔ Illuminates i b.1 b.2 r c := by
  unfold Sees Illuminates
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · exact ⟨fun H k hk => H k (h.mem (.inr (by omega))) hk, fun H k _ => H k⟩
  · exact ⟨fun H k hk => H k (h.mem (.inl (by omega))) hk, fun H k _ => H k⟩

private theorem sound (hp : Passes i js l) : WellFormed i ∧ AkariFeasible i := by
  obtain ⟨hw, h, placed, separate, cells⟩ := hp
  refine ⟨hw, l.dedup, List.nodup_dedup _, ?_, ?_, ?_, ?_⟩
  · exact fun b hb => placed b (List.mem_dedup.mp hb)
  · intro r hr c hc he
    obtain ⟨b, hb, hl⟩ := (cells r (h.mem (.inl hr)) c (h.mem (.inr hc)) hr hc).1 he
    obtain ⟨hr', hc', -⟩ := placed b hb
    exact ⟨b, List.mem_dedup.mpr hb, (sees_iff h hr' hc' hr hc).mp hl⟩
  · intro b hb d hd hne hl
    rw [List.mem_dedup] at hb hd
    obtain ⟨hr, hc, -⟩ := placed b hb
    obtain ⟨hr', hc', -⟩ := placed d hd
    exact separate b hb d hd hne ((sees_iff h hr hc hr' hc').mpr hl)
  · intro r hr c hc he
    change neighbours l r c = cell i r c - 2
    rw [← (cells r (h.mem (.inl hr)) c (h.mem (.inr hc)) hr hc).2 he, Nat.add_sub_cancel_left]

private theorem complete (hw : WellFormed i) (hf : AkariFeasible i)
    {n : ℕ} (hm : i.length ≤ n) (hw' : (firstRow i).length ≤ n) :
    ∃ l, l.Nodup ∧ Passes i (List.range (n + 1)) l := by
  obtain ⟨l, hn, hp, lit, sep, walls⟩ := hf
  have h : Covers i (List.range (n + 1)) := by
    refine ⟨⟨0, by simp, rfl⟩, fun j _ hj => ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩⟩
  refine ⟨l, hn, hw, h, hp, ?_, ?_⟩
  · intro b hb d hd hne hs
    obtain ⟨hr, hc, -⟩ := hp b hb
    obtain ⟨hr', hc', -⟩ := hp d hd
    exact sep b hb d hd hne ((sees_iff h hr hc hr' hc').mp hs)
  · intro r _ c _ hr hc
    constructor
    · intro he
      obtain ⟨b, hb, hl⟩ := lit r hr c hc he
      obtain ⟨hr', hc', -⟩ := hp b hb
      exact ⟨b, hb, (sees_iff h hr' hc' hr hc).mpr hl⟩
    · intro he
      rw [neighbours, hn.dedup, walls r hr c hc he]
      exact Nat.add_sub_of_le he

/-! ### Size of a complete certificate -/

private theorem firstRow_le {x : Bits} (hx : bitDecode x = some i) :
    (firstRow i).length ≤ x.length := by
  have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
  cases i with
  | nil => exact Nat.zero_le _
  | cons row rows =>
    simp only [List.map_cons, List.sum_cons] at hs
    exact (Nat.le_add_right row.length _).trans hs

private theorem short {n : ℕ} (hm : i.length ≤ n) (hw : (firstRow i).length ≤ n)
    (hn : l.Nodup) (hp : Placed i l) :
    (bitEncode (List.range (n + 1), l)).length ≤ 12 * (n + 1) ^ 3 := by
  have bounds (b) (hb : b ∈ l) : b.1 < n ∧ b.2 < n :=
    ⟨(hp b hb).1.trans_le hm, (hp b hb).2.1.trans_le hw⟩
  have sub : l ⊆ List.range n ×ˢ List.range n := by
    rintro ⟨r, c⟩ hb
    simpa using bounds (r, c) hb
  have hl : l.length ≤ n * n := by
    simpa [List.length_product] using (hn.subperm sub).length_le
  have code (b) (hb : b ∈ l) : (bitEncode b).length ≤ 3 * n + 1 := by
    obtain ⟨hr, hc⟩ := bounds b hb
    have h₁ := Nat.size_le.mpr (hr.trans Nat.lt_two_pow_self)
    have h₂ := Nat.size_le.mpr (hc.trans Nat.lt_two_pow_self)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hb := (MaximumWeightConnectedSubgraph.length_encode_list_le _ l code).trans
    (Nat.mul_le_mul_right _ hl)
  have hj := bounded_nat_list_encode_length_le (List.range (n + 1)) (n + 1) (by simp)
    (fun _ h => List.mem_range.mp h)
  change (delimit (bitEncode (List.range (n + 1))) ++ bitEncode l).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### Raw input and certificate validation -/

private def verify (t : Bits → Bool) (p : Bits × Bits) : Bool :=
  (bitDecode (α := AkariInstance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome && t (delimit p.1 ++ p.2)

private theorem polyVerify {t : Bits → Bool} (ht : IsPolyTime t) : IsPolyTime (verify t) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have board : PolyDecodable AkariInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (board _ hx) (cert _ hw)) ((polyPack hx hw).comp ht)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **AKARI (LIGHT UP) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem akari_mem_NP :
    akariDec ∈ Cslib.Complexity.NP := by
  classical
  have input : Reads (fun p : AkariInstance × Certificate => p) := Reads.input
  obtain ⟨t, ht, spec⟩ := checks_passes input.fst input.snd.fst input.snd.snd
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 3, verify t, polyVerify ht, fun x => ?_⟩
  cases hx : bitDecode (α := AkariInstance) x with
  | none => simp [akariDec, hx, verify]
  | some i =>
    simp only [akariDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hm := decoded_list_length_le hx
      have hc := firstRow_le hx
      obtain ⟨l, hn, hp⟩ := complete hw hf hm hc
      let c : Certificate := (List.range (x.length + 1), l)
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa [c] using short hm hc hn hp.2.2.1
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (spec (decodePair hx (bitDecode_bitEncode c))).mpr hp
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, hc] at hv
      | some c =>
        exact sound ((spec (decodePair hx hc)).mp (Bool.and_eq_true_iff.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.Akari
