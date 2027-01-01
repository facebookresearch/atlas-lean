/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelDouble

/-!
# Detecting the two ends of a double break
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Complexity.PolynomialEncoding

section Tests

variable {α : Type} [BitstringEncoding α]

theorem rawNE {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun z => !decide (x z = y z)) :=
  PolyRaw.boolOp (fun a _ => !a) (PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2))
    (PolyRaw.pair hx hy) PolyRaw.natEq) (PolyRaw.const false)

theorem rawLT {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun z => decide (x z < y z)) :=
  PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hx hy) PolyRaw.natLt

def endAt (m : ℕ) (l l' : List (List ℕ)) (x a b : ℕ) : Bool :=
  decide (x < m) && decide (a < m) && decide (b < m) && !decide (x = a) && !decide (x = b) &&
    !decide (a = b) && memL (insL a [x]) l && memL (insL b (insL a [x])) l &&
    memL (insL a [b]) l'

theorem rawEndAt {m x a b : α → ℕ} {l l' : α → List (List ℕ)} (hm : PolyRaw m)
    (hl : PolyRaw l) (hl' : PolyRaw l') (hx : PolyRaw x) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun z => endAt (m z) (l z) (l' z) (x z) (a z) (b z)) := by
  have hax := rawIns ha (PolyRaw.singleton hx)
  have and : ∀ {f g : α → Bool}, PolyRaw f → PolyRaw g → PolyRaw (fun z => f z && g z) :=
    fun hf hg => PolyRaw.boolOp (· && ·) hf hg
  exact and (and (and (and (and (and (and (and (rawLT hx hm) (rawLT ha hm)) (rawLT hb hm))
    (rawNE hx ha)) (rawNE hx hb)) (rawNE ha hb)) (rawMem hax hl)) (rawMem (rawIns hb hax) hl))
    (rawMem (rawIns ha (PolyRaw.singleton hb)) hl')

abbrev FiveArgs := (SInst × Quad) × ℕ

def doubleAt (z : FiveArgs) : Bool :=
  let s := z.1.1
  let (x, a, b, c) := z.1.2
  let d := z.2
  endAt s.1 s.2.1 s.2.2.1 x a b && endAt s.1 s.2.2.1 s.2.1 x c d &&
    !decide (a = c) && !decide (a = d) && !decide (b = c) && !decide (b = d)

theorem polyRaw_doubleAt : PolyRaw doubleAt := by
  have hz : PolyRaw (fun z : FiveArgs => z) := PolyRaw.id
  have hs := rawLeft (rawLeft hz)
  have hm := rawLeft hs
  have hl := rawLeft (rawRight hs)
  have hl' := rawLeft (rawRight (rawRight hs))
  have hq := rawRight (rawLeft hz)
  have hx := rawLeft hq
  have ha := rawLeft (rawRight hq)
  have hb := rawLeft (rawRight (rawRight hq))
  have hc := rawRight (rawRight (rawRight hq))
  have hd := rawRight hz
  have and : ∀ {f g : FiveArgs → Bool}, PolyRaw f → PolyRaw g → PolyRaw (fun z => f z && g z) :=
    fun hf hg => PolyRaw.boolOp (· && ·) hf hg
  exact and (and (and (and (and (rawEndAt hm hl hl' hx ha hb) (rawEndAt hm hl' hl hx hc hd))
    (rawNE ha hc)) (rawNE ha hd)) (rawNE hb hc)) (rawNE hb hd)

def fiveList (p : FiveArgs → Bool) : SInst → List ℕ :=
  quadList (anyIn (fun z => List.range (z.1.2.1.length + 1)) p)

theorem polyRaw_fiveList {p : FiveArgs → Bool} (hp : PolyRaw p) : PolyRaw (fiveList p) := by
  have hz : PolyRaw (fun z : SInst × Quad => z) := PolyRaw.id
  have h₁ := PolyRaw.cons (PolyRaw.const ([] : List ℕ)) (rawLeft (rawRight (rawLeft hz)))
  have h₂ := PolyRaw.comp (g := fun l : List (List ℕ) => List.range l.length) h₁ PolyRaw.rangeLength
  exact polyRaw_quadList (rawAnyIn (h₂.congr fun _ => rfl) hp)

end Tests

theorem endAt_iff {m : ℕ} {T T' : UnrootedBinaryTree (Fin m)} {l l' : List (List ℕ)}
    (hl : ListsSplits l T) (hl' : ListsSplits l' T') (hc : Canon m l) (hc' : Canon m l')
    (x a b : ℕ) : endAt m l l' x a b = true ↔ ∃ (hx : x < m) (ha : a < m) (hb : b < m),
      EndPair T T' ⟨x, hx⟩ ⟨a, ha⟩ ⟨b, hb⟩ := by
  have key : ∀ (hx : x < m) (ha : a < m) (hb : b < m), x ≠ a → x ≠ b → a ≠ b →
      ((memL (insL a [x]) l = true ∧ memL (insL b (insL a [x])) l = true ∧
        memL (insL a [b]) l' = true) ↔
        ({⟨a, ha⟩, ⟨x, hx⟩} : Finset (Fin m)) ∈ edgeSplits T ∧
        ({⟨b, hb⟩, ⟨a, ha⟩, ⟨x, hx⟩} : Finset (Fin m)) ∈ edgeSplits T ∧
        ({⟨a, ha⟩, ⟨b, hb⟩} : Finset (Fin m)) ∈ edgeSplits T') := by
    intro hx ha hb hxa hxb hab
    have ha' : a ∉ [x] := by simp [hxa.symm]
    have hb' : b ∉ insL a [x] := by simp [mem_insL ha', hab.symm, hxb.symm]
    have ha'' : a ∉ [b] := by simp [hab]
    have c₁ := canon_insL (by simp [hx]) ha ha'
    have c₂ := canon_insL c₁ hb hb'
    have c₃ := canon_insL (by simp [hb]) ha ha''
    have fs : ∀ (n) (h : n < m), finsetOf m [n] = {⟨n, h⟩} := fun n h => by
      ext i
      simp [mem_finsetOf, Fin.ext_iff]
    rw [memL_iff_mem_edgeSplits hl hc c₁, memL_iff_mem_edgeSplits hl hc c₂,
      memL_iff_mem_edgeSplits hl' hc' c₃, finsetOf_insL hb hb', finsetOf_insL ha ha',
      finsetOf_insL ha ha'', fs x hx, fs b hb]
  simp only [endAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    and_assoc]
  constructor
  · rintro ⟨hx, ha, hb, hxa, hxb, hab, ht⟩
    obtain ⟨h₁, h₂, h₃⟩ := (key hx ha hb hxa hxb hab).mp ht
    exact ⟨hx, ha, hb, fun h => hxa (Fin.mk.inj h), fun h => hxb (Fin.mk.inj h),
      fun h => hab (Fin.mk.inj h), h₁, h₂, h₃⟩
  · rintro ⟨hx, ha, hb, h⟩
    have hxa : x ≠ a := fun e => h.xa (Fin.ext e)
    have hxb : x ≠ b := fun e => h.xb (Fin.ext e)
    have hab : a ≠ b := fun e => h.ab (Fin.ext e)
    exact ⟨hx, ha, hb, hxa, hxb, hab, (key hx ha hb hxa hxb hab).mpr ⟨h.edge, h.triple, h.pair⟩⟩

theorem doubleAt_iff {s I} (hr : Rep s I) (x a b c d : ℕ) :
    doubleAt ((s, x, a, b, c), d) = true ↔
    ∃ (hx : x < I.m) (ha : a < I.m) (hb : b < I.m) (hc : c < I.m) (hd : d < I.m),
      DoubleLink I.T I.T' ⟨x, hx⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ := by
  obtain ⟨hm, hl, hl', -, h₁, h₂⟩ := hr
  rw [hm] at h₁ h₂
  simp only [doubleAt, hm, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    endAt_iff hl hl' h₁ h₂, endAt_iff hl' hl h₂ h₁, and_assoc]
  constructor
  · rintro ⟨⟨hx, ha, hb, h⟩, ⟨_hx, hc, hd, h'⟩, na, nb, nc, nd⟩
    refine ⟨hx, ha, hb, hc, hd, h, h', ?_⟩
    simp [Ne.symm na, Ne.symm nb, Ne.symm nc, Ne.symm nd]
  · rintro ⟨hx, ha, hb, hc, hd, h⟩
    have he := h.disj
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk.injEq, not_or] at he
    exact ⟨⟨hx, ha, hb, h.left⟩, ⟨hx, hc, hd, h.right⟩, he.1.1, he.1.2, he.2.1, he.2.2⟩

def doubleTest : LeafTest := fun I x => ∃ a b c d, DoubleLink I.T I.T' x a b c d

theorem doubleRule_sound : (dropRule 1 doubleTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨a, b, c, d, h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem doubleRule_simpl : ∃ f, (dropRule 1 doubleTest).SImpl f := by
  refine ⟨_, dropRule_simpl 1 (polyRaw_fiveList polyRaw_doubleAt) ?_ ?_⟩
  · intro s I hr n
    simp only [fiveList, quadList, List.mem_flatMap]
    constructor
    · rintro ⟨⟨x, a, b, c⟩, -, ht⟩
      split_ifs at ht with hg
      · obtain ⟨d, -, h⟩ := anyIn_iff.mp hg
        obtain ⟨hx, ha, hb, hc, hd, h⟩ := (doubleAt_iff hr x a b c d).mp h
        exact ⟨⟨x, hx⟩, (List.mem_singleton.mp ht).symm, _, _, _, _, h⟩
      · simp at ht
    · rintro ⟨x, rfl, a, b, c, d, hg⟩
      have hc' := hr.2.2.2.2.1
      rw [hr.1] at hc'
      have hlen := m_le_length hr.2.1 hc'
      have hmem : ∀ u : Fin I.m, u.val ∈ List.range (s.2.1.length + 1) := fun u =>
        List.mem_range.mpr (by have := u.isLt; omega)
      refine ⟨(x.val, a.val, b.val, c.val), mem_quads.mpr ⟨hmem x, hmem a, hmem b, hmem c⟩, ?_⟩
      have ht : anyIn (fun z : SInst × Quad => List.range (z.1.2.1.length + 1)) doubleAt
          (s, x.val, a.val, b.val, c.val) = true := anyIn_iff.mpr
        ⟨d.val, hmem d, (doubleAt_iff hr x a b c d).mpr
          ⟨x.isLt, a.isLt, b.isLt, c.isLt, d.isLt, hg⟩⟩
      simp [ht]
  · rintro I x ⟨a, b, c, d, hg⟩
    have := Finset.card_le_univ ({a, b} ∪ {c, d} : Finset (Fin I.m))
    rw [Finset.card_union_of_disjoint hg.disj, Finset.card_pair hg.left.ab,
      Finset.card_pair hg.right.ab, Fintype.card_fin] at this
    omega

end WantedExt.Biology.TBRKernelWanted.Kernel
