/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelRules
public import Domains.Biology.ComputationalBiology.TBRKernelPendant
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Single-leaf rules with a parameter decrease

A split-list program enumerates allowed taxa, one of which is removed. The parameter is
lowered by the known change in the agreement forest number.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Complexity.PolynomialEncoding

abbrev LeafTest := (I : AbsInst) → Fin I.m → Prop

def dropRule (δ : ℕ) (P : LeafTest) : Rule := fun I J =>
  J.k + δ = I.k ∧ ∃ (x : Fin I.m) (e : Fin J.m ↪ Fin I.m), P I x ∧
    DeletesTo I.T x e J.T ∧ DeletesTo I.T' x e J.T'

theorem dropRule_sound {δ : ℕ} {P : LeafTest}
    (h : ∀ (I J : AbsInst) (x : Fin I.m) (e : Fin J.m ↪ Fin I.m), P I x →
      DeletesTo I.T x e J.T → DeletesTo I.T' x e J.T' →
      mafNumber I.T I.T' = mafNumber J.T J.T' + δ) : (dropRule δ P).Sound := by
  rintro I J ⟨hk, x, e, hp, hd, hd'⟩
  have hm := card_add_one_of_deletesTo hd.1
  simp only [Fintype.card_fin] at hm
  rw [h I J x e hp hd hd']
  omega

def lower (δ : ℕ) (s : SInst) : SInst := (s.1, s.2.1, s.2.2.1, s.2.2.2 - δ)

def dropStep (δ : ℕ) (L : SInst → List ℕ) (s : SInst) : Bool × SInst :=
  if decide (δ ≤ s.2.2.2) then delStep ((L s).take 1) (lower δ s) else (false, s)

theorem polyRaw_lower (δ : ℕ) : PolyRaw (lower δ) := by
  have hk : PolyRaw (fun s : SInst => s.2.2.2 - δ) := PolyRaw.comp
    (g := fun p : ℕ × ℕ => p.1 - p.2) (PolyRaw.pair polyRaw_s222 (PolyRaw.const δ))
    BinaryNatArith.natSub_raw
  exact PolyRaw.pair PolyRaw.fst (PolyRaw.pair polyRaw_s21 (PolyRaw.pair polyRaw_s221 hk))

theorem polyRaw_dropStep (δ : ℕ) {L : SInst → List ℕ} (hL : PolyRaw L) :
    PolyRaw (dropStep δ L) := by
  have hk : PolyRaw (fun s : SInst => decide (δ ≤ s.2.2.2)) := PolyRaw.comp
    (g := fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (PolyRaw.pair (PolyRaw.const δ) polyRaw_s222)
    BinaryNatArith.natLe_raw
  have hx : PolyRaw (fun s => (L s).take 1) := PolyRaw.comp (g := fun l => l.take 1) hL
    polyRaw_take_one
  exact PolyRaw.ite hk (PolyRaw.comp (g := fun p : List ℕ × SInst => delStep p.1 p.2)
    (PolyRaw.pair hx (polyRaw_lower δ)) polyRaw_delStep_s) (PolyRaw.pair (PolyRaw.const false)
      PolyRaw.id)

theorem dropStep_size (δ : ℕ) (L : SInst → List ℕ) (s : SInst) :
    (bitEncode (dropStep δ L s).2).length ≤ (bitEncode s).length := by
  unfold dropStep
  split_ifs
  · refine (len_delStep_le (List.length_take_le 1 (L s)) (lower δ s)).trans ?_
    simp only [lower, PolyRaw.encode_prod, List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size (Nat.sub_le s.2.2.2 δ)
    omega
  · exact le_rfl

theorem dropRule_simpl (δ : ℕ) {P : LeafTest} {L : SInst → List ℕ} (hL : PolyRaw L)
    (hs : ∀ s I, Rep s I → ∀ n, n ∈ L s ↔ ∃ x : Fin I.m, x.val = n ∧ P I x)
    (hb : ∀ I x, P I x → 3 ≤ I.m) : (dropRule δ P).SImpl (dropStep δ L) where
  isPolyTime := (polyRaw_dropStep δ hL).isPolyTime
  size := ⟨0, fun s => dropStep_size δ L s⟩
  applies := by
    rintro s I hI ⟨J, hk, x, e, hp, -, -⟩
    have hk' : δ ≤ s.2.2.2 := by rw [hI.2.2.2.1, ← hk]; omega
    have hx := (hs s I hI x.val).mpr ⟨x, rfl, hp⟩
    cases heq : L s with
    | nil => simp [heq] at hx
    | cons a l => simp [dropStep, hk', heq, delStep]
  spec := by
    intro s I hI hstep
    unfold dropStep at hstep ⊢
    split_ifs at hstep ⊢ with hk
    · cases heq : L s with
      | nil => simp [heq, delStep] at hstep
      | cons n ns =>
        have hn : n ∈ L s := heq.symm ▸ List.mem_cons_self
        obtain ⟨x, rfl, hp⟩ := (hs s I hI n).mp hn
        have hk' : δ ≤ I.k := by simpa [hI.2.2.2.1] using hk
        have hlo : Rep (lower δ s) { I with k := I.k - δ } :=
          ⟨hI.1, hI.2.1, hI.2.2.1, congrArg (· - δ) hI.2.2.2.1, hI.2.2.2.2⟩
        obtain ⟨-, J, hJ, e, hd, hd', hr⟩ := delStep_rep hlo (x := x.val) x.isLt (hb I x hp)
        exact ⟨J, ⟨hJ ▸ Nat.sub_add_cancel hk', x, e, hp, hd, hd'⟩, hr⟩

def pendantTest : LeafTest := fun I x => ∃ a b c, Pendant31 I.T I.T' a b c x

theorem pendantRule_sound : (dropRule 1 pendantTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨a, b, c, h⟩ hd hd'
  exact h.maf_eq hd hd'

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def pendantAt (p : SInst × Quad) : Bool :=
  chainAt p.1.1 p.1.2.2.1 [] p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 &&
    memL (insL p.2.2.2.1 [p.2.2.1]) p.1.2.1 &&
    memL (insL p.2.2.2.2 (insL p.2.2.2.1 [p.2.2.1])) p.1.2.1

def quadList (p : SInst × Quad → Bool) (s : SInst) : List ℕ :=
  (quads (List.range (s.2.1.length + 1))).flatMap fun q => if p (s, q) then [q.1] else []

theorem polyRaw_quadList {p : SInst × Quad → Bool} (hp : PolyRaw p) : PolyRaw (quadList p) := by
  have hr : PolyRaw (fun s : SInst => List.range (s.2.1.length + 1)) :=
    (PolyRaw.comp (f := fun s : SInst => ([] : List ℕ) :: s.2.1)
      (g := fun l : List (List ℕ) => List.range l.length)
      (PolyRaw.cons (PolyRaw.const []) polyRaw_s21) PolyRaw.rangeLength).congr fun _ => by simp
  have hx : PolyRaw (fun z : SInst × Quad => z.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  exact PolyRaw.listFlatMap (h := fun s : SInst => quads (List.range (s.2.1.length + 1)))
    (f := fun s q => if p (s, q) then [q.1] else []) (PolyRaw.comp (g := quads) hr polyRaw_quads)
    (PolyRaw.ite hp (PolyRaw.singleton hx) PolyRaw.nil)

theorem polyRaw_pendantAt : PolyRaw pendantAt := by
  have hq : PolyRaw (fun z : SInst × Quad => z.2) := PolyRaw.snd
  have hm : PolyRaw (fun z : SInst × Quad => z.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hl : PolyRaw (fun z : SInst × Quad => z.1.2.1) :=
    PolyRaw.comp (f := fun z : SInst × Quad => z.1) PolyRaw.fst polyRaw_s21
  have hl' : PolyRaw (fun z : SInst × Quad => z.1.2.2.1) :=
    PolyRaw.comp (f := fun z : SInst × Quad => z.1) PolyRaw.fst polyRaw_s221
  have hc : PolyRaw (fun z : SInst × Quad =>
      chainAt z.1.1 z.1.2.2.1 [] z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) :=
    PolyRaw.comp (f := fun z : SInst × Quad => ((z.1.1, z.1.2.2.1), ([] : List ℕ), z.2))
      (g := fun p : CArg => chainAt p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (PolyRaw.pair (PolyRaw.pair hm hl') (PolyRaw.pair (PolyRaw.const []) hq)) polyRaw_chainAt
  have ht : PolyRaw (fun z : SInst × Quad => z.2.2) := PolyRaw.comp hq PolyRaw.snd
  have ht' : PolyRaw (fun z : SInst × Quad => z.2.2.2) := PolyRaw.comp ht PolyRaw.snd
  have ins : ∀ {a : SInst × Quad → ℕ} {s : SInst × Quad → List ℕ}, PolyRaw a → PolyRaw s →
      PolyRaw (fun z => insL (a z) (s z)) := fun ha hs =>
    PolyRaw.comp (g := fun r : ℕ × List ℕ => insL r.1 r.2) (PolyRaw.pair ha hs) polyRaw_insL
  have mem : ∀ {s : SInst × Quad → List ℕ}, PolyRaw s → PolyRaw (fun z => memL (s z) z.1.2.1) :=
    fun hs => PolyRaw.comp (g := fun r : List ℕ × List (List ℕ) => memL r.1 r.2)
      (PolyRaw.pair hs hl) polyRaw_memL
  have hp := ins (PolyRaw.comp ht' PolyRaw.fst) (PolyRaw.singleton (PolyRaw.comp ht PolyRaw.fst))
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hc (mem hp))
    (mem (ins (PolyRaw.comp ht' PolyRaw.snd) hp))

theorem pendantAt_iff {s I} (hr : Rep s I) (x a b c : ℕ) :
    pendantAt (s, x, a, b, c) = true ↔ ∃ (hx : x < I.m) (ha : a < I.m) (hb : b < I.m)
      (hc : c < I.m), Pendant31 I.T I.T' ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨x, hx⟩ := by
  obtain ⟨hm, hl, hl', -, hL, hL'⟩ := hr
  rw [hm] at hL hL'
  have hempty : finsetOf I.m [] = ∅ := by ext; simp [mem_finsetOf]
  have key : ∀ (hx : x < I.m) (ha : a < I.m) (hb : b < I.m) (hc : c < I.m),
      [(⟨x, hx⟩ : Fin I.m), ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩].Nodup →
      (memL (insL b [a]) s.2.1 = true ↔ ({⟨b, hb⟩, ⟨a, ha⟩} : Finset (Fin I.m)) ∈ edgeSplits I.T) ∧
      (memL (insL c (insL b [a])) s.2.1 = true ↔
        ({⟨c, hc⟩, ⟨b, hb⟩, ⟨a, ha⟩} : Finset (Fin I.m)) ∈ edgeSplits I.T) := by
    intro hx ha hb hc hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Fin.mk.injEq] at hnd
    obtain ⟨-, ⟨hab, hac⟩, hbc, -⟩ := hnd
    have h₁ : [a].Pairwise (· < ·) ∧ ∀ z ∈ [a], z < I.m := by simp [ha]
    have hba : b ∉ [a] := by simp [Ne.symm hab]
    have hcba : c ∉ insL b [a] := by simp [mem_insL hba, Ne.symm hbc, Ne.symm hac]
    have h₂ := canon_insL h₁ hb hba
    have h₃ := canon_insL h₂ hc hcba
    have hsing : finsetOf I.m [a] = {⟨a, ha⟩} := by ext; simp [mem_finsetOf, Fin.ext_iff]
    rw [memL_iff_mem_edgeSplits hl hL h₂, memL_iff_mem_edgeSplits hl hL h₃,
      finsetOf_insL hc hcba, finsetOf_insL hb hba, hsing]
    trivial
  simp only [pendantAt, Bool.and_eq_true, hm, chainAt_iff hl' hL' (L := []) (by simp), hempty]
  constructor
  · rintro ⟨⟨⟨hx, ha, hb, hc, hch⟩, h₁⟩, h₂⟩
    obtain ⟨hnd, -, -, -, -, -, -, hp, ht, hf⟩ := (isChain_four_iff _ _ _ _ _ _).mp hch
    obtain ⟨e₁, e₂⟩ := key hx ha hb hc hnd
    refine ⟨hx, ha, hb, hc, hnd, e₁.mp h₁, e₂.mp h₂, ?_, ?_, hf⟩
    · apply hp.mem (Finset.mem_insert_self _ _) (q := ⟨b, hb⟩)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      simp [Ne.symm hnd.2.1.1, Ne.symm hnd.1.2.1]
    · apply ht.mem (Finset.mem_insert_self _ _) (q := ⟨c, hc⟩)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      simp [Ne.symm hnd.2.2.1, Ne.symm hnd.2.1.2, Ne.symm hnd.1.2.2]
  · rintro ⟨hx, ha, hb, hc, h⟩
    obtain ⟨e₁, e₂⟩ := key hx ha hb hc h.nodup
    refine ⟨⟨⟨hx, ha, hb, hc, (isChain_four_iff _ _ _ _ _ _).mpr ?_⟩, e₁.mpr h.pair⟩,
      e₂.mpr h.triple⟩
    exact ⟨h.nodup, by simp, by simp, by simp, by simp, fun h => (Finset.not_nonempty_empty h).elim,
      fun _ _ => singleton_mem_edgeSplits _ _, fun _ _ => h.pair', fun _ _ => h.triple', h.four'⟩

theorem pendantRule_simpl : ∃ f, (dropRule 1 pendantTest).SImpl f := by
  refine ⟨_, dropRule_simpl 1 (polyRaw_quadList polyRaw_pendantAt) ?_ ?_⟩
  · intro s I hr n
    simp only [quadList, List.mem_flatMap]
    constructor
    · rintro ⟨⟨x, a, b, c⟩, -, he⟩
      split_ifs at he with ht
      · obtain ⟨hx, ha, hb, hc, h⟩ := (pendantAt_iff hr x a b c).mp ht
        exact ⟨⟨x, hx⟩, (List.mem_singleton.mp he).symm, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, h⟩
      · simp at he
    · rintro ⟨x, rfl, a, b, c, h⟩
      have hc := hr.2.2.2.2.1
      rw [hr.1] at hc
      have hlen := m_le_length hr.2.1 hc
      have hmem : ∀ u : Fin I.m, u.val ∈ List.range (s.2.1.length + 1) := fun u =>
        List.mem_range.mpr (by have := u.isLt; omega)
      refine ⟨(x.val, a.val, b.val, c.val), mem_quads.mpr ⟨hmem x, hmem a, hmem b, hmem c⟩, ?_⟩
      have ht := (pendantAt_iff hr x a b c).mpr ⟨x.isLt, a.isLt, b.isLt, c.isLt, h⟩
      simp [ht]
  · rintro I x ⟨a, b, c, h⟩
    have := List.Nodup.length_le_card h.nodup
    simp only [List.length_cons, List.length_nil, Fintype.card_fin] at this
    omega

def AbsInst.exchange (I : AbsInst) : AbsInst := ⟨I.m, I.T', I.T, I.k⟩

def exchangeS (s : SInst) : SInst := (s.1, s.2.2.1, s.2.1, s.2.2.2)

theorem Rep.exchange {s I} (h : Rep s I) : Rep (exchangeS s) I.exchange :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

def Rule.exchange (ρ : Rule) : Rule := fun I J => ρ I.exchange J.exchange

theorem Rule.Sound.exchange {ρ : Rule} (h : ρ.Sound) : ρ.exchange.Sound := by
  intro I J hr
  obtain ⟨hm, hk, ha⟩ := h _ _ hr
  refine ⟨hm, hk, ?_⟩
  rw [(mafNumber_isMetric I.T I.T' I.T).2.1, (mafNumber_isMetric J.T J.T' J.T).2.1]
  exact ha

theorem Rule.SImpl.exchange {ρ : Rule} {f : SInst → Bool × SInst} (h : ρ.SImpl f) :
    ρ.exchange.SImpl (fun s => ((f (exchangeS s)).1, exchangeS (f (exchangeS s)).2)) where
  isPolyTime := by
    have hp : IsPolyTime exchangeS := (show PolyRaw exchangeS from
      PolyRaw.pair PolyRaw.fst (PolyRaw.pair polyRaw_s221
        (PolyRaw.pair polyRaw_s21 polyRaw_s222))).isPolyTime
    exact (hp.comp h.isPolyTime).comp (PolyTime.pair PolyTime.fst (IsPolyTime.comp PolyTime.snd hp))
  size := by
    have he : ∀ s, (bitEncode (exchangeS s)).length = (bitEncode s).length := by
      intro s
      simp only [exchangeS, PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    obtain ⟨c, hc⟩ := h.size
    refine ⟨c, fun s => ?_⟩
    simp only [he]
    simpa only [he] using hc (exchangeS s)
  applies := by
    rintro s I hs ⟨J, hr⟩
    exact h.applies _ _ hs.exchange ⟨J.exchange, hr⟩
  spec := by
    intro s I hs ht
    obtain ⟨J, hr, hj⟩ := h.spec _ _ hs.exchange ht
    exact ⟨J.exchange, hr, hj.exchange⟩

def pendantRule : Rule := (dropRule 1 pendantTest).union (dropRule 1 pendantTest).exchange

theorem pendantRule_both : pendantRule.Sound ∧ ∃ f, pendantRule.SImpl f := by
  obtain ⟨f, hf⟩ := pendantRule_simpl
  exact ⟨pendantRule_sound.union pendantRule_sound.exchange, _, hf.union hf.exchange⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
