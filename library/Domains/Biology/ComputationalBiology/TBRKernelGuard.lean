/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelDrop
public import Domains.Biology.ComputationalBiology.TBRKernelBarrier

/-!
# Detecting guarded links in polynomial time

A chain of five taxa is checked as two overlapping chains of four, with compatible starting
sides. The side before the first taxon is either empty or a listed split.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Complexity.PolynomialEncoding

section Programs

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

def anyIn (l : α → List β) (p : α × β → Bool) (z : α) : Bool :=
  decide (0 < ((l z).flatMap fun y => if p (z, y) then [true] else []).length)

omit [BitstringEncoding α] [BitstringEncoding β] in
theorem anyIn_iff {l : α → List β} {p : α × β → Bool} {z : α} :
    anyIn l p z = true ↔ ∃ y ∈ l z, p (z, y) = true := by
  unfold anyIn
  rw [decide_eq_true_eq, List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hv
    split_ifs at h with ht
    · exact ⟨y, hy, ht⟩
    · simp at h
  · rintro ⟨y, hy, ht⟩
    exact ⟨true, List.mem_flatMap.mpr ⟨y, hy, by simp [ht]⟩⟩

theorem rawAnyIn {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (anyIn l p) := by
  have ht := PolyRaw.listFlatMap (h := l) (f := fun z y => if p (z, y) then [true] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton (PolyRaw.const true)) PolyRaw.nil)
  exact PolyRaw.comp (g := fun r : ℕ × ℕ => decide (r.1 < r.2))
    (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.comp ht PolyRaw.length)) PolyRaw.natLt

theorem rawLeft {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun z => (f z).1) :=
  PolyRaw.comp h PolyRaw.fst

theorem rawRight {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun z => (f z).2) :=
  PolyRaw.comp h PolyRaw.snd

theorem rawIns {f : α → ℕ} {g : α → List ℕ} (h : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun z => insL (f z) (g z)) :=
  PolyRaw.comp (g := fun r : ℕ × List ℕ => insL r.1 r.2) (PolyRaw.pair h hg) polyRaw_insL

theorem rawMem {f : α → List ℕ} {g : α → List (List ℕ)} (h : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun z => memL (f z) (g z)) :=
  PolyRaw.comp (g := fun r : List ℕ × List (List ℕ) => memL r.1 r.2) (PolyRaw.pair h hg)
    polyRaw_memL

theorem rawAt {s : α → SInst} {l : α → List ℕ} {a b c d : α → ℕ}
    (hs : PolyRaw s) (hl : PolyRaw l) (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c)
    (hd : PolyRaw d) : PolyRaw (fun z => chainAt (s z).1 (s z).2.2.1 (l z) (a z) (b z) (c z)
      (d z)) := by
  exact PolyRaw.comp (f := fun z => (((s z).1, (s z).2.2.1), l z, a z, b z, c z, d z))
    (g := fun p : CArg => chainAt p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (PolyRaw.pair (PolyRaw.pair (rawLeft hs) (rawLeft (rawRight (rawRight hs))))
      (PolyRaw.pair hl (PolyRaw.pair ha (PolyRaw.pair hb (PolyRaw.pair hc hd))))) polyRaw_chainAt

end Programs

abbrev GuardArgs := ((SInst × Quad) × ℕ) × List ℕ

def guardAt (z : GuardArgs) : Bool :=
  let s := z.1.1.1
  let (x, a, b, c) := z.1.1.2
  let d := z.1.2
  chainAt s.1 s.2.2.1 z.2 d x a b && chainAt s.1 s.2.2.1 (insL d z.2) x a b c &&
    memL (insL x [d]) s.2.1 && memL (insL b [a]) s.2.1 && memL (insL c (insL b [a])) s.2.1

def guardOK : SInst × Quad → Bool :=
  anyIn (fun z => List.range (z.1.2.1.length + 1))
    (anyIn (fun z => [] :: z.1.1.2.2.1) guardAt)

theorem polyRaw_guardAt : PolyRaw guardAt := by
  have hz : PolyRaw (fun z : GuardArgs => z) := PolyRaw.id
  have hs := rawLeft (rawLeft (rawLeft hz))
  have hq := rawRight (rawLeft (rawLeft hz))
  have hx := rawLeft hq
  have ha := rawLeft (rawRight hq)
  have hb := rawLeft (rawRight (rawRight hq))
  have hc := rawRight (rawRight (rawRight hq))
  have hd := rawRight (rawLeft hz)
  have hl := rawLeft (rawRight hs)
  have h₁ := rawAt hs (rawRight hz) hd hx ha hb
  have h₂ := rawAt hs (rawIns hd (rawRight hz)) hx ha hb hc
  have h₃ := rawMem (rawIns hx (PolyRaw.singleton hd)) hl
  have h₄ := rawIns hb (PolyRaw.singleton ha)
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    (PolyRaw.boolOp (· && ·) h₁ h₂) h₃) (rawMem h₄ hl)) (rawMem (rawIns hc h₄) hl)

theorem polyRaw_guardOK : PolyRaw guardOK := by
  have hz : PolyRaw (fun z : SInst × Quad => z) := PolyRaw.id
  have hp : PolyRaw (fun z : (SInst × Quad) × ℕ => z) := PolyRaw.id
  have hl := rawLeft (rawRight (rawRight (rawLeft (rawLeft hp))))
  have h₁ := PolyRaw.cons (PolyRaw.const ([] : List ℕ)) (rawLeft (rawRight (rawLeft hz)))
  have h₂ := PolyRaw.comp (g := fun l : List (List ℕ) => List.range l.length) h₁ PolyRaw.rangeLength
  exact rawAnyIn (h₂.congr fun _ => rfl) (rawAnyIn (PolyRaw.cons (PolyRaw.const []) hl)
    polyRaw_guardAt)

section Correctness

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {d x a b c : X} {L : Finset X}

theorem guardedLink_iff : GuardedLink T T' L d x a b c ↔
    IsChain T' L [d, x, a, b] ∧ IsChain T' (insert d L) [x, a, b, c] ∧
      {x, d} ∈ edgeSplits T ∧ {b, a} ∈ edgeSplits T ∧ {c, b, a} ∈ edgeSplits T := by
  rw [isChain_four_iff, isChain_four_iff]
  constructor
  · rintro ⟨hd, hx, hch, h₀, h₁, ha, hb, hc, hpair, htriple, h₂, h₃, h₄, h₅⟩
    have h₂' : ChainCond T' (insert x (insert d L)) := fun _ _ => h₂
    have h₃' : ChainCond T' (insert a (insert x (insert d L))) := fun _ _ => h₃
    have h₄' : ChainCond T' (insert b (insert a (insert x (insert d L)))) := fun _ _ => h₄
    simp only [Finset.mem_insert, not_or] at hx ha hb hc
    refine ⟨⟨?_, hd, hx.2, ha.2.2, hb.2.2.2, h₀, h₁, h₂', h₃', h₄'⟩,
      ⟨?_, ?_, ?_, ?_, ?_, h₁, h₂', h₃', h₄', h₅⟩, hch, hpair, htriple⟩
    all_goals simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, Finset.mem_insert, or_false, and_true]; grind
  · rintro ⟨⟨-, hd, -, -, -, h₀, h₁, -⟩, ⟨hnd, hx, ha, hb, hc, -, h₂, h₃, h₄, h₅⟩,
      hch, hpair, htriple⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have ha' : a ∉ insert x (insert d L) := by simp [Ne.symm hnd.1.1, ha]
    have hb' : b ∉ insert a (insert x (insert d L)) := by
      simp [Ne.symm hnd.2.1.1, Ne.symm hnd.1.2.1, hb]
    have hc' : c ∉ insert b (insert a (insert x (insert d L))) := by
      simp [Ne.symm hnd.2.2.1, Ne.symm hnd.2.1.2, Ne.symm hnd.1.2.2, hc]
    exact ⟨hd, hx, hch, h₀, h₁, ha', hb', hc', hpair, htriple,
      h₂.mem (Finset.mem_insert_self _ _) ha', h₃.mem (Finset.mem_insert_self _ _) hb',
      h₄.mem (Finset.mem_insert_self _ _) hc', h₅⟩

end Correctness

def guardTest : LeafTest := fun I x => ∃ L d a b c, GuardedLink I.T I.T' L d x a b c

theorem guardRule_sound : (dropRule 0 guardTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨L, d, a, b, c, h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem guardAt_iff {s I} (hr : Rep s I) {L : List ℕ}
    (hL : L.Pairwise (· < ·) ∧ ∀ n ∈ L, n < I.m) (d x a b c : ℕ) :
    guardAt (((s, x, a, b, c), d), L) = true ↔ ∃ (hd : d < I.m) (hx : x < I.m)
      (ha : a < I.m) (hb : b < I.m) (hc : c < I.m),
      GuardedLink I.T I.T' (finsetOf I.m L) ⟨d, hd⟩ ⟨x, hx⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ := by
  obtain ⟨hm, hl, hl', -, h₁, h₂⟩ := hr
  rw [hm] at h₁ h₂
  have key : ∀ (hd : d < I.m) (hx : x < I.m) (ha : a < I.m) (hb : b < I.m) (hc : c < I.m),
      IsChain I.T' (finsetOf I.m L) [⟨d, hd⟩, ⟨x, hx⟩, ⟨a, ha⟩, ⟨b, hb⟩] →
      IsChain I.T' (insert ⟨d, hd⟩ (finsetOf I.m L)) [⟨x, hx⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] →
      ((memL (insL x [d]) s.2.1 = true ∧ memL (insL b [a]) s.2.1 = true ∧
        memL (insL c (insL b [a])) s.2.1 = true) ↔
        ({⟨x, hx⟩, ⟨d, hd⟩} : Finset (Fin I.m)) ∈ edgeSplits I.T ∧
        ({⟨b, hb⟩, ⟨a, ha⟩} : Finset (Fin I.m)) ∈ edgeSplits I.T ∧
        ({⟨c, hc⟩, ⟨b, hb⟩, ⟨a, ha⟩} : Finset (Fin I.m)) ∈ edgeSplits I.T) := by
    intro hd hx ha hb hc ch ch'
    obtain ⟨hdx, -⟩ := chain_facts ch
    obtain ⟨-, -, -, hab, hac, hbc, -⟩ := chain_facts ch'
    simp only [ne_eq, Fin.mk.injEq] at hdx hab hac hbc
    have hxd : x ∉ [d] := by simp [Ne.symm hdx]
    have hba : b ∉ [a] := by simp [Ne.symm hab]
    have hcba : c ∉ insL b [a] := by simp [mem_insL hba, Ne.symm hbc, Ne.symm hac]
    have hdx' := canon_insL (by simp [hd]) hx hxd
    have hab' := canon_insL (by simp [ha]) hb hba
    have hcb' := canon_insL hab' hc hcba
    have fs : ∀ (n) (h : n < I.m), finsetOf I.m [n] = {⟨n, h⟩} := fun n h => by
      ext i
      simp [mem_finsetOf, Fin.ext_iff]
    rw [memL_iff_mem_edgeSplits hl h₁ hdx', memL_iff_mem_edgeSplits hl h₁ hab',
      memL_iff_mem_edgeSplits hl h₁ hcb', finsetOf_insL hc hcba, finsetOf_insL hb hba,
      finsetOf_insL hx hxd, fs a ha, fs d hd]
  simp only [guardAt, Bool.and_eq_true, hm, chainAt_iff hl' h₂ hL d x a b, and_assoc]
  constructor
  · rintro ⟨⟨hd, hx, ha, hb, ch⟩, ct, ht⟩
    have hdL : d ∉ L := fun h => (chain_facts ch).2.2.2.2.2.2.1 (mem_finsetOf.mpr h)
    obtain ⟨_hx, _ha, _hb, hc, ch'⟩ := (chainAt_iff hl' h₂ (canon_insL hL hd hdL) x a b c).mp ct
    rw [finsetOf_insL hd hdL] at ch'
    exact ⟨hd, hx, ha, hb, hc, guardedLink_iff.mpr
      ⟨ch, ch', (key hd hx ha hb hc ch ch').mp ht⟩⟩
  · rintro ⟨hd, hx, ha, hb, hc, h⟩
    obtain ⟨ch, ch', ht⟩ := guardedLink_iff.mp h
    have hdL : d ∉ L := fun he => h.nd (mem_finsetOf.mpr he)
    refine ⟨⟨hd, hx, ha, hb, ch⟩, ?_, (key hd hx ha hb hc ch ch').mpr ht⟩
    exact (chainAt_iff hl' h₂ (canon_insL hL hd hdL) x a b c).mpr
      ⟨hx, ha, hb, hc, by rwa [finsetOf_insL hd hdL]⟩

theorem guardRule_simpl : ∃ f, (dropRule 0 guardTest).SImpl f := by
  refine ⟨_, dropRule_simpl 0 (polyRaw_quadList polyRaw_guardOK) ?_ ?_⟩
  · intro s I hr n
    have hl := hr.2.2.1
    have hc := hr.2.2.2.2.2
    rw [hr.1] at hc
    simp only [quadList, List.mem_flatMap]
    constructor
    · rintro ⟨⟨x, a, b, c⟩, -, ht⟩
      split_ifs at ht with hg
      · obtain ⟨d, -, h⟩ := anyIn_iff.mp hg
        obtain ⟨L, hL, h⟩ := anyIn_iff.mp h
        have hL' : L.Pairwise (· < ·) ∧ ∀ y ∈ L, y < I.m := by
          rcases List.mem_cons.mp hL with rfl | hL
          · simp
          · exact hc L hL
        obtain ⟨hd, hx, ha, hb, hc, h⟩ := (guardAt_iff hr hL' d x a b c).mp h
        exact ⟨⟨x, hx⟩, (List.mem_singleton.mp ht).symm, _, _, _, _, _, h⟩
      · simp at ht
    · rintro ⟨x, rfl, L, d, a, b, c, hg⟩
      have hc' := hr.2.2.2.2.1
      rw [hr.1] at hc'
      have hlen := m_le_length hr.2.1 hc'
      have hmem : ∀ u : Fin I.m, u.val ∈ List.range (s.2.1.length + 1) := fun u =>
        List.mem_range.mpr (by have := u.isLt; omega)
      refine ⟨(x.val, a.val, b.val, c.val), mem_quads.mpr ⟨hmem x, hmem a, hmem b, hmem c⟩, ?_⟩
      have hL : ∃ l ∈ ([] :: s.2.2.1), l.Pairwise (· < ·) ∧ (∀ z ∈ l, z < I.m) ∧
          finsetOf I.m l = L := by
        rcases L.eq_empty_or_nonempty with h | h
        · exact ⟨[], by simp, by simp, by simp, by ext; simp [mem_finsetOf, h]⟩
        · obtain ⟨l, hh, he⟩ := (hl L).mp (hg.before h ⟨d, Finset.mem_compl.mpr hg.nd⟩)
          exact ⟨l, List.mem_cons_of_mem _ hh, (hc l hh).1, (hc l hh).2, he⟩
      obtain ⟨l, hh, h₁, h₂, rfl⟩ := hL
      have ht : guardOK (s, x.val, a.val, b.val, c.val) = true := anyIn_iff.mpr
        ⟨d.val, hmem d, anyIn_iff.mpr ⟨l, hh, (guardAt_iff hr ⟨h₁, h₂⟩ d x a b c).mpr
          ⟨d.isLt, x.isLt, a.isLt, b.isLt, c.isLt, hg⟩⟩⟩
      simp [ht]
  · rintro I x ⟨L, d, a, b, c, hg⟩
    have := List.Nodup.length_le_card (guardedLink_iff.mp hg).1.1
    simp only [List.length_cons, List.length_nil, Fintype.card_fin] at this
    omega

def guardRule : Rule := (dropRule 0 guardTest).union (dropRule 0 guardTest).exchange

theorem guardRule_both : guardRule.Sound ∧ ∃ f, guardRule.SImpl f := by
  obtain ⟨f, hf⟩ := guardRule_simpl
  exact ⟨guardRule_sound.union guardRule_sound.exchange, _, hf.union hf.exchange⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
