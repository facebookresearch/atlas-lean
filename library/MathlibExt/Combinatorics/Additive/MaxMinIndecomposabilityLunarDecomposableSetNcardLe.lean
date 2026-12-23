/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposability
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarHoeffdingExtremalSetNcardLe
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelBound
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelDecomposableSetNcardLe
import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelSupport
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting decomposable lunar numbers

`MetaMathlibExt.lunarDecomposableSet_ncard_le` bounds the number of products of two
nonmonomial lunar numbers.
-/

namespace MetaMathlibExt

@[expose] public section

open Pointwise

section Helpers

-- Adapt the support encoding from the level-decomposable bound to level one.
-- Here the first factor has a prescribed degree bound m, independent of n.
private def levelSupport {n b : ℕ} (a : ℕ) (f : Fin (n + 1) → Fin b) : Finset ℕ :=
  (Finset.univ.filter fun j => a ≤ (f j : ℕ)).map ⟨Fin.val, Fin.val_injective⟩

private theorem mem_levelSupport {n b a t : ℕ} (ha : 0 < a) (f : Fin (n + 1) → Fin b) :
    t ∈ levelSupport a f ↔ a ≤ digitSeq f t := by
  unfold levelSupport
  by_cases ht : t < n + 1
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, digitSeq, dite_eq_left ht]
    constructor
    · rintro ⟨j, hj, hjt⟩
      have heq : j = ⟨t, ht⟩ := Fin.ext hjt
      simpa only [heq] using hj
    · intro h
      exact ⟨⟨t, ht⟩, h, rfl⟩
  · rw [digitSeq_of_le f (Nat.le_of_not_gt ht)]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact (ht j.isLt).elim
    · intro h
      omega

private theorem card_levelSupport {n b : ℕ} (a : ℕ) (f : Fin (n + 1) → Fin b) :
    (levelSupport a f).card = lunarLevelCount a f := by
  simp [levelSupport, lunarLevelCount]

private theorem levelSupport_add {n b a : ℕ} (ha : 0 < a) {f g h : Fin (n + 1) → Fin b}
    (hfg : maxMinMul (digitSeq f) (digitSeq g) = digitSeq h) :
    levelSupport a f + levelSupport a g = levelSupport a h := by
  ext t
  rw [Finset.mem_add, mem_levelSupport ha h, ← hfg, maxMinMul]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    have hle := le_min ((mem_levelSupport ha f).mp hi) ((mem_levelSupport ha g).mp hj)
    exact hle.trans (Finset.le_sup (f := fun p : ℕ × ℕ => min (digitSeq f p.1) (digitSeq g p.2))
      (b := (i, j)) (Finset.mem_antidiagonal.mpr rfl))
  · intro hle
    by_contra! hnone
    have hlt :
        (Finset.antidiagonal t).sup (fun p => min (digitSeq f p.1) (digitSeq g p.2)) < a := by
      apply (Finset.sup_lt_iff ha).mpr
      intro p hp
      by_contra! hp'
      exact hnone p.1 ((mem_levelSupport ha f).mpr (hp'.trans (min_le_left _ _))) p.2
        ((mem_levelSupport ha g).mpr (hp'.trans (min_le_right _ _)))
        (Finset.mem_antidiagonal.mp hp)
    exact (not_lt_of_ge hle) hlt

private theorem levelSupport_subset_range {n b : ℕ} (a : ℕ) (f : Fin (n + 1) → Fin b) :
    levelSupport a f ⊆ Finset.range (n + 1) := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
  exact Finset.mem_range.mpr i.isLt

private def exceptions (A B : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (A + B) \ (A ∪ B.image (k + ·))

private theorem card_union_translate_ge (A B : Finset ℕ) (k : ℕ)
    (hA : ∀ x ∈ A, x ≤ k) : A.card + B.card ≤ (A ∪ B.image (k + ·)).card + 1 := by
  have hi : (A ∩ B.image (k + ·)).card ≤ 1 := by
    calc
      _ ≤ ({k} : Finset ℕ).card := Finset.card_le_card (by
        intro t ht
        obtain ⟨htA, htB⟩ := Finset.mem_inter.mp ht
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp htB
        have := hA _ htA
        exact Finset.mem_singleton.mpr (by omega))
      _ = 1 := Finset.card_singleton _
  have hc : (B.image (k + ·)).card = B.card :=
    Finset.card_image_of_injective _ (fun a b h => by omega)
  have he := Finset.card_union_add_card_inter A (B.image (k + ·))
  omega

private theorem union_translate_subset_add (A B : Finset ℕ) {k : ℕ} (hk : k ∈ A)
    (hB0 : 0 ∈ B) : A ∪ B.image (k + ·) ⊆ A + B := by
  intro t ht
  rcases Finset.mem_union.mp ht with h | h
  · exact Finset.mem_add.mpr ⟨t, h, 0, hB0, Nat.add_zero _⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_add.mpr ⟨k, hk, b, hb, rfl⟩

private theorem exceptions_card_le {A B : Finset ℕ} {k : ℕ} (hk : k ∈ A) (hB0 : 0 ∈ B)
    (hA : ∀ x ∈ A, x ≤ k) {d : ℝ} (hD : ((A + B).card : ℝ) ≤ A.card + B.card + d) :
    ((exceptions A B k).card : ℝ) ≤ d + 1 := by
  have hsize := Finset.card_sdiff_add_card_eq_card (union_translate_subset_add A B hk hB0)
  have hs : ((exceptions A B k).card : ℝ) + (A ∪ B.image (k + ·)).card = (A + B).card := by
    exact_mod_cast hsize
  have hmin : (A.card : ℝ) + B.card ≤ (A ∪ B.image (k + ·)).card + 1 := by
    exact_mod_cast card_union_translate_ge A B k hA
  linarith

private theorem exception_lt {n k l : ℕ} {A B : Finset ℕ}
    (hA : ∀ x ∈ A, x ≤ k) (hB : ∀ x ∈ B, x ≤ l) (hl : l ∈ B) (hn : k + l ≤ n)
    {t : ℕ} (ht : t ∈ exceptions A B k) : t < n := by
  have h := Finset.mem_sdiff.mp ht
  obtain ⟨x, hx, y, hy, e⟩ := Finset.mem_add.mp h.1
  have hx' := hA x hx
  have hy' := hB y hy
  have hn' : t ≠ k + l := by
    intro ht'
    apply h.2
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, ht'.symm⟩)
  omega

private theorem zero_not_mem_exceptions {A B : Finset ℕ} {k : ℕ} (hA0 : 0 ∈ A) :
    0 ∉ exceptions A B k := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hA0)

private def pad {m q z : ℕ} (hz : z < m) (E : Finset ℕ)
    (hE : ∀ t ∈ E, t < m) : Fin q → Fin m :=
  fun i => if hi : i.val < E.card then
    ⟨E.orderEmbOfFin rfl ⟨i, hi⟩, hE _ (E.orderEmbOfFin_mem rfl ⟨i, hi⟩)⟩
  else ⟨z, hz⟩

private theorem mem_iff_pad {m q z : ℕ} (hz : z < m) (E : Finset ℕ)
    (hE : ∀ t ∈ E, t < m) (hcard : E.card ≤ q) (hnz : z ∉ E) (t : ℕ) :
    t ∈ E ↔ t ≠ z ∧ ∃ i : Fin q, (pad hz E hE i : ℕ) = t := by
  constructor
  · intro ht
    have hmem : t ∈ Set.range (E.orderEmbOfFin (k := E.card) rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, hi⟩ := hmem
    refine ⟨fun e => hnz (e ▸ ht), ⟨⟨i, i.isLt.trans_le hcard⟩, ?_⟩⟩
    simpa only [pad, dite_eq_left i.isLt] using hi
  · rintro ⟨ht, i, hi⟩
    by_cases hsmall : i.val < E.card
    · rw [pad, dite_eq_left hsmall] at hi
      rw [← hi]
      exact E.orderEmbOfFin_mem rfl ⟨i, hsmall⟩
    · exact (ht (by simpa [pad, hsmall] using hi.symm)).elim

private theorem mem_second_of_first {t : ℕ} {C F G : Finset ℕ}
    (hF : F ⊆ C) (hG : G ⊆ C) :
    t ∈ G ↔ t ∉ C \ G ∧ (t ∈ F ∨ t ∈ C \ F) := by
  simp only [Finset.mem_sdiff, not_and, not_not]
  constructor
  · intro ht
    refine ⟨fun _ => ht, ?_⟩
    by_cases h : t ∈ F
    · exact Or.inl h
    · exact Or.inr ⟨hG ht, h⟩
  · rintro ⟨hf, hg | ⟨hc, _⟩⟩
    · exact hf (hF hg)
    · exact hf hc

private theorem reconstruct_second {k l : ℕ} (hk : 0 < k) (A B B' : Finset ℕ)
    (hB : ∀ x ∈ B, x ≤ l) (hB' : ∀ x ∈ B', x ≤ l)
    (h0 : 0 ∈ A) (hB0 : 0 ∈ B) (hB0' : 0 ∈ B')
    (h1 : k ∈ A) (h2 : l ∈ B) (h2' : l ∈ B')
    (hX : exceptions A B k = exceptions A B' k)
    (hY : exceptions B A l = exceptions B' A l) : B = B' := by
  let F (S : Finset ℕ) := A ∪ S.image (k + ·)
  let G (S : Finset ℕ) := S ∪ A.image (l + ·)
  have hGsub (S : Finset ℕ) (hl : l ∈ S) : G S ⊆ A + S := by
    rw [add_comm]
    exact union_translate_subset_add _ _ hl h0
  have hGiff (S : Finset ℕ) (hl : l ∈ S) {t : ℕ} (ht : t < l) : t ∈ G S ↔ t ∈ S := by
    change t ∈ S ∪ A.image (l + ·) ↔ t ∈ S
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact h
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
        omega
    · exact Finset.mem_union_left _
  have hXeq (t : ℕ) : t ∈ exceptions A B k ↔ t ∈ exceptions A B' k := by rw [hX]
  have hYeq (t : ℕ) : t ∈ (A + B) \ G B ↔ t ∈ (A + B') \ G B' := by
    rw [add_comm A B, add_comm A B']
    exact Iff.of_eq (congrArg (t ∈ ·) hY)
  ext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    obtain ht | rfl | ht := lt_trichotomy t l
    · have hf : t ∈ F B ↔ t ∈ F B' := by
        by_cases ha : t ∈ A
        · simp [F, ha]
        · simp only [F, Finset.mem_union, ha, false_or, Finset.mem_image]
          constructor
          · rintro ⟨b, hb, rfl⟩
            exact ⟨b, (ih b (by omega)).mp hb, rfl⟩
          · rintro ⟨b, hb, rfl⟩
            exact ⟨b, (ih b (by omega)).mpr hb, rfl⟩
      have recover (S : Finset ℕ) (h0S : 0 ∈ S) (hl : l ∈ S) :
          t ∈ G S ↔ t ∉ (A + S) \ G S ∧ (t ∈ F S ∨ t ∈ exceptions A S k) :=
        mem_second_of_first (union_translate_subset_add _ _ h1 h0S) (hGsub _ hl)
      rw [← hGiff B h2 ht, ← hGiff B' h2' ht, recover B hB0 h2, recover B' hB0' h2',
        hf, hXeq t, hYeq t]
    · simp [h2, h2']
    · simp [show t ∉ B from fun h => (not_le_of_gt ht) (hB _ h),
        show t ∉ B' from fun h => (not_le_of_gt ht) (hB' _ h)]

private structure FactorCodeInput (n m : ℕ) (d : ℝ) where
  shift : ℕ
  k : ℕ
  l : ℕ
  small : Finset ℕ
  large : Finset ℕ
  k_pos : 0 < k
  k_le_m : k ≤ m
  degree_le : shift + k + l ≤ n
  small_zero : 0 ∈ small
  large_zero : 0 ∈ large
  small_top : k ∈ small
  large_top : l ∈ large
  small_le : ∀ t ∈ small, t ≤ k
  large_le : ∀ t ∈ large, t ≤ l
  small_excess : ((small + large).card : ℝ) ≤ small.card + large.card + d

private abbrev FactorCode (n m q : ℕ) :=
  Fin n × Fin n × (Fin m → Bool) × (Fin q → Fin n) × (Fin q → Fin n)

private noncomputable def encode {n m : ℕ} {d : ℝ} (p : FactorCodeInput n m d) :
    FactorCode n m ⌊d + 1⌋₊ :=
  ⟨⟨p.shift, by have := p.k_pos; have := p.degree_le; omega⟩,
    ⟨p.k + p.l - 1, by have := p.k_pos; have := p.degree_le; omega⟩,
    (fun i => decide (i.val + 1 ∈ p.small)),
    pad (by have := p.k_pos; have := p.degree_le; omega : 0 < n)
      (exceptions p.small p.large p.k) (fun _ => exception_lt p.small_le p.large_le p.large_top
        (by have := p.degree_le; omega)),
    pad (by have := p.k_pos; have := p.degree_le; omega : 0 < n)
      (exceptions p.large p.small p.l) (fun _ => exception_lt p.large_le p.small_le p.small_top
        (by have := p.degree_le; omega))⟩

private theorem encode_injective {n m : ℕ} {d : ℝ} (hd : 0 < d) :
    Function.Injective (encode (n := n) (m := m) (d := d)) := by
  intro p r e
  have es := congrArg (fun c : FactorCode n m ⌊d + 1⌋₊ => c.1.val) e
  have em := congrArg (fun c : FactorCode n m ⌊d + 1⌋₊ => c.2.1.val) e
  have eA : p.small = r.small := by
    ext t
    rcases t with _ | t
    · simp [p.small_zero, r.small_zero]
    by_cases ht : t < m
    · have hc := congrFun (congrArg (fun c : FactorCode n m ⌊d + 1⌋₊ => c.2.2.1) e)
        (⟨t, ht⟩ : Fin m)
      change decide (t + 1 ∈ p.small) = decide (t + 1 ∈ r.small) at hc
      simpa only [decide_eq_decide] using hc
    · have hp : t + 1 ∉ p.small := fun h => by
        have := (p.small_le _ h).trans p.k_le_m
        omega
      have hr : t + 1 ∉ r.small := fun h => by
        have := (r.small_le _ h).trans r.k_le_m
        omega
      simp [hp, hr]
  have ek : p.k = r.k := by
    have h₁ := p.small_le _ (eA.symm ▸ r.small_top)
    have h₂ := r.small_le _ (eA ▸ p.small_top)
    omega
  have el : p.l = r.l := by
    change p.k + p.l - 1 = r.k + r.l - 1 at em
    have := p.k_pos
    have := r.k_pos
    omega
  have pad_inj {E F : Finset ℕ} (hE : ∀ t ∈ E, t < n) (hF : ∀ t ∈ F, t < n)
      (zE : 0 ∉ E) (zF : 0 ∉ F) (bE : (E.card : ℝ) ≤ d + 1)
      (bF : (F.card : ℝ) ≤ d + 1) (hn : 0 < n)
      (h : pad (q := ⌊d + 1⌋₊) hn E hE = pad hn F hF) : E = F := by
    ext t
    rw [mem_iff_pad hn E hE ((Nat.le_floor_iff (by positivity : 0 ≤ d + 1)).mpr bE) zE,
      mem_iff_pad hn F hF ((Nat.le_floor_iff (by positivity : 0 ≤ d + 1)).mpr bF) zF, h]
  have deg (x : FactorCodeInput n m d) : x.k + x.l ≤ n := by
    have := x.degree_le
    omega
  have eX : exceptions p.small p.large p.k = exceptions r.small r.large r.k := by
    apply pad_inj (fun _ => exception_lt p.small_le p.large_le p.large_top (deg p))
      (fun _ => exception_lt r.small_le r.large_le r.large_top (deg r))
      (zero_not_mem_exceptions p.small_zero) (zero_not_mem_exceptions r.small_zero)
      (exceptions_card_le p.small_top p.large_zero p.small_le p.small_excess)
      (exceptions_card_le r.small_top r.large_zero r.small_le r.small_excess)
    exact congrArg (fun c : FactorCode n m ⌊d + 1⌋₊ => c.2.2.2.1) e
  have eY : exceptions p.large p.small p.l = exceptions r.large r.small r.l := by
    apply pad_inj
      (fun _ => exception_lt p.large_le p.small_le p.small_top (by simpa [add_comm] using deg p))
      (fun _ => exception_lt r.large_le r.small_le r.small_top (by simpa [add_comm] using deg r))
      (zero_not_mem_exceptions p.large_zero) (zero_not_mem_exceptions r.large_zero)
    · exact exceptions_card_le p.large_top p.small_zero p.large_le
        (by simpa only [add_comm p.large p.small, add_comm (p.large.card : ℝ) p.small.card]
          using p.small_excess)
    · exact exceptions_card_le r.large_top r.small_zero r.large_le
        (by simpa only [add_comm r.large r.small, add_comm (r.large.card : ℝ) r.small.card]
          using r.small_excess)
    · exact congrArg (fun c : FactorCode n m ⌊d + 1⌋₊ => c.2.2.2.2) e
  have eB : p.large = r.large :=
    reconstruct_second p.k_pos p.small p.large r.large p.large_le
      (el.symm ▸ r.large_le) p.small_zero p.large_zero r.large_zero p.small_top p.large_top
      (el.symm ▸ r.large_top) (by rwa [← eA, ← ek] at eX) (by rwa [← eA, ← el] at eY)
  change p.shift = r.shift at es
  cases p
  cases r
  simp_all

private def supportProduct {n m : ℕ} {d : ℝ} (p : FactorCodeInput n m d) : Finset ℕ :=
  (p.small + p.large).image (p.shift + ·)

private theorem normalize_pair {n m : ℕ} {d : ℝ} {A B : Finset ℕ}
    (hM : ∀ x ∈ A, x ≤ m) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hN : ∀ t ∈ A + B, t ≤ n)
    (hD : ((A + B).card : ℝ) ≤ A.card + B.card + d) :
    ∃ p : FactorCodeInput n m d, supportProduct p = A + B := by
  let a := A.min' (Finset.card_pos.mp (by omega : 0 < A.card))
  let b := B.min' (Finset.card_pos.mp (by omega : 0 < B.card))
  have ha : a ∈ A := Finset.min'_mem _ _
  have hb : b ∈ B := Finset.min'_mem _ _
  have hamin {x : ℕ} (hx : x ∈ A) : a ≤ x := Finset.min'_le _ x hx
  have hbmin {x : ℕ} (hx : x ∈ B) : b ≤ x := Finset.min'_le _ x hx
  let F := A.image (· - a)
  let G := B.image (· - b)
  have hF0 : 0 ∈ F := Finset.mem_image.mpr ⟨a, ha, Nat.sub_self a⟩
  have hG0 : 0 ∈ G := Finset.mem_image.mpr ⟨b, hb, Nat.sub_self b⟩
  have hF : F.card = A.card := Finset.card_image_of_injOn (fun _ hx _ hy h => by
    have := hamin hx
    have := hamin hy
    omega)
  have hG : G.card = B.card := Finset.card_image_of_injOn (fun _ hx _ hy h => by
    have := hbmin hx
    have := hbmin hy
    omega)
  let k := F.max' ⟨0, hF0⟩
  let l := G.max' ⟨0, hG0⟩
  have hk : k ∈ F := Finset.max'_mem _ _
  have hl : l ∈ G := Finset.max'_mem _ _
  have hkmax {x : ℕ} (hx : x ∈ F) : x ≤ k := Finset.le_max' _ x hx
  have hlmax {x : ℕ} (hx : x ∈ G) : x ≤ l := Finset.le_max' _ x hx
  have hkp : 0 < k := by
    by_contra! e
    have hsub : F ⊆ {0} := fun _ hx => Finset.mem_singleton.mpr (by have := hkmax hx; omega)
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hh
    omega
  have he : (F + G).image ((a + b) + ·) = A + B := by
    ext t
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨_, hx, _, hy, rfl⟩, rfl⟩
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx', y, hy', by have := hamin hx'; have := hbmin hy'; omega⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨(x - a) + (y - b), ⟨x - a, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        y - b, Finset.mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      have := hamin hx
      have := hbmin hy
      omega
  have hdeg : a + b + k + l ≤ n := by
    have ht : (a + b) + (k + l) ∈ A + B := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨k + l, Finset.mem_add.mpr ⟨k, hk, l, hl, rfl⟩, rfl⟩
    simpa only [add_assoc] using hN _ ht
  have hfg : (F + G).card = (A + B).card := by
    rw [← he, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  have hexc : ((F + G).card : ℝ) ≤ F.card + G.card + d := by rwa [hfg, hF, hG]
  have hkm : k ≤ m := by
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hk
    have := hM x hx
    omega
  exact ⟨⟨a + b, k, l, F, G, hkp, hkm, hdeg, hF0, hG0, hk, hl,
    fun _ => hkmax, fun _ => hlmax, hexc⟩, he⟩

private theorem count_supports {n m : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) :
    ((Set.range (supportProduct (n := n) (m := m) (d := d))).ncard : ℝ) ≤
      (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ (m : ℝ) := by
  let : Finite (FactorCodeInput n m d) := Finite.of_injective _ (encode_injective hd)
  have hc : Nat.card (FactorCodeInput n m d) ≤
      n * (n * (2 ^ m * (n ^ ⌊d + 1⌋₊ * n ^ ⌊d + 1⌋₊))) := by
    have h := Nat.card_le_card_of_injective _ (encode_injective (n := n) (m := m) hd)
    simpa [FactorCode, Nat.card_eq_fintype_card] using h
  have hr := Set.ncard_image_le (s := (Set.univ : Set (FactorCodeInput n m d)))
    (f := supportProduct)
  rw [Set.image_univ, Set.ncard_univ] at hr
  have hb : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (⌊d + 1⌋₊ : ℝ) ≤ d + 1 := Nat.floor_le (by positivity)
  have hc' : ((Set.range (supportProduct (n := n) (m := m) (d := d))).ncard : ℝ) ≤
      (n : ℝ) * ((n : ℝ) * ((2 : ℝ) ^ m *
        ((n : ℝ) ^ ⌊d + 1⌋₊ * (n : ℝ) ^ ⌊d + 1⌋₊))) := by
    exact_mod_cast hr.trans hc
  refine hc'.trans ?_
  calc
    _ = (n : ℝ) ^ (2 + (⌊d + 1⌋₊ : ℝ) + (⌊d + 1⌋₊ : ℝ)) *
        (2 : ℝ) ^ (m : ℝ) := by
      simp only [Real.rpow_add (by positivity : 0 < (n : ℝ)), Real.rpow_two,
        Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hb (by linarith))
      (le_refl _) (by positivity) (by positivity)

private theorem val_mem_support_iff {n b a : ℕ} (f : Fin (n + 1) → Fin b) (i : Fin (n + 1)) :
    i.val ∈ levelSupport a f ↔ a ≤ (f i : ℕ) := by
  constructor
  · intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
    have he : j = i := Fin.ext hji
    subst j
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

private theorem ncard_fiber_le {b n a : ℕ} (ha : a ≤ b) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (n + 1)) :
    {f : Fin (n + 1) → Fin b | levelSupport a f = S}.ncard ≤
      a ^ (n + 1 - S.card) * (b - a) ^ S.card := by
  classical
  let X := {f : Fin (n + 1) → Fin b | levelSupport a f = S}
  let K (i : Fin (n + 1)) : ℕ := if i.val ∈ S then b - a else a
  let enc (f : X) (i : Fin (n + 1)) : Fin (K i) :=
    if hp : i.val ∈ S then ⟨(f.val i).val - a, by
      have hx : a ≤ (f.val i).val := (val_mem_support_iff _ i).1 (f.prop.symm ▸ hp)
      have hlt := (f.val i).isLt
      simp only [K, ite_eq_left hp]
      omega⟩
    else ⟨(f.val i).val, by
      have hx : ¬ a ≤ (f.val i).val := fun h => hp (f.prop ▸ (val_mem_support_iff _ i).2 h)
      simpa [K, hp] using Nat.lt_of_not_ge hx⟩
  have hf : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hvals := congrArg (fun e : (j : Fin (n + 1)) → Fin (K j) => (e i).val) h
    by_cases hp : i.val ∈ S
    · have hx := (val_mem_support_iff f.val i).1 (f.prop.symm ▸ hp)
      have hy := (val_mem_support_iff g.val i).1 (g.prop.symm ▸ hp)
      simp only [enc, dite_eq_left hp] at hvals
      omega
    · simpa [enc, hp] using hvals
  have hcard := Nat.card_le_card_of_injective enc hf
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_pi] at hcard
  simp only [Fintype.card_fin, K] at hcard
  let T := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val ∈ S)
  have hTS : T.map ⟨Fin.val, Fin.val_injective⟩ = S := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
      exact (Finset.mem_filter.mp hi).2
    · intro ht
      have ht' := Finset.mem_range.mp (hS ht)
      exact Finset.mem_map.mpr ⟨⟨t, ht'⟩, by simp [T, ht], rfl⟩
  have htc : T.card = S.card := by simpa only [Finset.card_map] using congrArg Finset.card hTS
  have hTc : Tᶜ.card = n + 1 - S.card := by simp [Finset.card_compl, htc]
  have hprod : (∏ i : Fin (n + 1), if i.val ∈ S then b - a else a) =
      a ^ (n + 1 - S.card) * (b - a) ^ S.card := by
    rw [← Finset.prod_mul_prod_compl T]
    have h₁ : (∏ i ∈ T, if i.val ∈ S then b - a else a) = (b - a) ^ S.card := by
      rw [← htc, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun _ hi => ite_eq_left ((Finset.mem_filter.mp hi).2))
    have h₂ : (∏ i ∈ Tᶜ, if i.val ∈ S then b - a else a) = a ^ (n + 1 - S.card) := by
      rw [← hTc, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun i hi => ite_eq_right (fun h => (Finset.mem_compl.mp hi)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
    rw [h₁, h₂, mul_comm]
  simpa only [hprod] using hcard

-- The b - 1 choices for each positive digit save enough to pay for the two
-- endpoints recorded in the support code.
private lemma fiber_constant {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n k : ℕ) (d : ℝ), 0 < d →
      (k : ℝ) ≤ ((b : ℝ) - 1) * n / b + d / 2 →
      (n : ℝ) ^ 2 * ((b : ℝ) - 1) ^ k ≤
        K * (b : ℝ) ^ (n + 1) * (b : ℝ) ^ (d / 2 - n / b) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have ha : 1 ≤ (b : ℝ) - 1 := by linarith
  let r := (b : ℝ) / (b - 1 : ℝ)
  have hr : 1 < r := (one_lt_div (by linarith : 0 < (b : ℝ) - 1)).mpr (by linarith)
  have hl := Real.log_pos hr
  refine ⟨(4 / Real.log r) ^ 2, by positivity, ?_⟩
  intro n k d hd hk
  let x := ((b : ℝ) - 1) * n / b + d / 2
  have hx : (n : ℝ) / 2 ≤ x := by
    have h : (n : ℝ) / 2 ≤ ((b : ℝ) - 1) * n / b := by
      rw [le_div_iff₀ hb0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb') (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    dsimp [x]
    linarith
  have hn : (n : ℝ) ≤ 4 / Real.log r * Real.exp (Real.log r * x / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith [Real.add_one_le_exp (Real.log r * x / 2)]
  have hn2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves,
    ← Real.rpow_def_of_pos (by linarith : 0 < r)] at hn2
  calc
    _ ≤ ((4 / Real.log r) ^ 2 * r ^ x) * ((b : ℝ) - 1) ^ x :=
      mul_le_mul hn2 (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le ha hk)
        (by positivity) (by positivity)
    _ = (4 / Real.log r) ^ 2 * (b : ℝ) ^ x := by
      rw [mul_assoc, ← Real.mul_rpow (by linarith : 0 ≤ r) (by linarith),
        show r * ((b : ℝ) - 1) = b from div_mul_cancel₀ _ (by linarith)]
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_natCast (b : ℝ) (n + 1), ← Real.rpow_add hb0]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      dsimp [x]
      rw [sub_mul, one_mul, sub_div, mul_comm (b : ℝ), mul_div_cancel_right₀ _ hb0.ne']
      linarith

private def shortProducts (b n m : ℕ) (d : ℝ) : Set (Fin (n + 1) → Fin b) :=
  {h | h ∉ lunarHoeffdingExtremalSet b n d ∧
    ∃ f g : Fin (n + 1) → Fin b, 2 ≤ lunarLevelCount 1 f ∧ 2 ≤ lunarLevelCount 1 g ∧
      maxMinMul (digitSeq f) (digitSeq g) = digitSeq h ∧ ∀ t ∈ levelSupport 1 f, t ≤ m}

private lemma short_bound {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n → ∀ d v : ℝ, 0 < d → 0 < v →
      ((shortProducts b n ⌊v⌋₊ d).ncard : ℝ) ≤ K * (b : ℝ) ^ (n + 1) *
        (v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v * (b : ℝ) ^ (d / 2 - n / b)) := by
  classical
  obtain ⟨K, hK, hbound⟩ := fiber_constant hb
  refine ⟨K, hK, ?_⟩
  intro n hn d v hd hv
  let D := shortProducts b n ⌊v⌋₊ d
  have hs h (hh : h ∈ D) :
      levelSupport 1 h ∈ Set.range (supportProduct (n := n) (m := ⌊v⌋₊) (d := d)) := by
    obtain ⟨hH, f, g, hf, hg, hfg, hm⟩ := hh
    have heq := levelSupport_add (show 0 < 1 by decide) hfg
    have ht : ∀ t ∈ levelSupport 1 f + levelSupport 1 g, t ≤ n := by
      rw [heq]
      exact fun t ht => Nat.le_of_lt_succ (Finset.mem_range.mp (levelSupport_subset_range 1 h ht))
    have hD := lunarLevelCount_le_of_not_mem_lunarHoeffdingExtremalSet hfg hH
      (le_refl 1) (by omega)
    rw [← card_levelSupport, ← heq, ← card_levelSupport, ← card_levelSupport] at hD
    obtain ⟨p, hp⟩ := normalize_pair hm (by rwa [card_levelSupport])
      (by rwa [card_levelSupport]) ht hD
    exact ⟨p, hp.trans heq⟩
  by_cases hD : D = ∅
  · change (D.ncard : ℝ) ≤ _
    rw [hD, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨h, hh⟩ := Set.nonempty_iff_ne_empty.mpr hD
  obtain ⟨p, _⟩ := hs h hh
  have hv1 : 1 ≤ v := by
    have : (1 : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast p.k_pos.trans_le p.k_le_m
    exact this.trans (Nat.floor_le hv.le)
  have hnp : 0 < n := by omega
  let a := 1
  let U := D.toFinite.toFinset
  let I := U.image (levelSupport a)
  have hU : U.card = D.ncard := by rw [Set.ncard_eq_toFinset_card D D.toFinite]
  have hsubset : (I : Set (Finset ℕ)) ⊆
      Set.range (supportProduct (n := n) (m := ⌊v⌋₊) (d := d)) := by
    intro t ht
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ht
    exact hs _ (D.toFinite.mem_toFinset.mp hh)
  let _ : Finite (FactorCodeInput n ⌊v⌋₊ d) := Finite.of_injective _ (encode_injective hd)
  have hI : (I.card : ℝ) ≤ (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ (⌊v⌋₊ : ℝ) := by
    have hc := Set.ncard_le_ncard hsubset (Set.finite_range _)
    rw [Set.ncard_coe_finset] at hc
    exact (Nat.cast_le.mpr hc).trans (count_supports hnp hd)
  let M := K * (b : ℝ) ^ (n + 1) * (b : ℝ) ^ (d / 2 - n / b)
  have hF (S : Finset ℕ) (hS : S ∈ I) :
      ((U.filter fun h => levelSupport a h = S).card : ℝ) ≤ M / (n : ℝ) ^ 2 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
    have hH := (D.toFinite.mem_toFinset.mp hy : y ∈ D).1
    have haux := (abs_le.mp ((notMem_lunarHoeffdingExtremalSet_iff.mp hH) 1
      le_rfl (by omega)).1).2
    have hfib : ((U.filter fun f => levelSupport a f = levelSupport a y) :
        Set (Fin (n + 1) → Fin b)) ⊆ {f | levelSupport a f = levelSupport a y} := by
      intro f hf
      exact (Finset.mem_filter.mp hf).2
    have hc := (Set.ncard_le_ncard hfib).trans
      (ncard_fiber_le (show 1 ≤ b by omega) (levelSupport_subset_range 1 y))
    rw [Set.ncard_coe_finset, one_pow, one_mul, card_levelSupport] at hc
    apply (Nat.cast_le.mpr hc).trans
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one,
      le_div_iff₀ (by positivity), mul_comm]
    apply hbound n _ d hd
    simp only [Nat.cast_one] at haux
    linarith
  have hpart : (U.card : ℝ) = ∑ S ∈ I, ((U.filter fun h => levelSupport a h = S).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (levelSupport a) U
  change (D.ncard : ℝ) ≤ _
  rw [← hU, hpart]
  calc
    _ ≤ ∑ _S ∈ I, M / (n : ℝ) ^ 2 := Finset.sum_le_sum hF
    _ = (I.card : ℝ) * (M / (n : ℝ) ^ 2) := by simp
    _ ≤ ((n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ v) * (M / (n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [M]; positivity)
      exact hI.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hv.le)) (by positivity))
    _ = (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v * M := by
      rw [show 2 * d + 4 = 2 * d + 2 + 2 by ring, Real.rpow_add (by positivity : 0 < (n : ℝ)),
        Real.rpow_two, ← mul_div_assoc, div_eq_iff (by positivity)]
      ring
    _ ≤ v * ((n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v * M) :=
      le_mul_of_one_le_left (by dsimp [M]; positivity) hv1
    _ = _ := by dsimp [M]; ring

private abbrev LongCode (b n k : ℕ) :=
  Fin (n + 1) × Fin b × (Fin (k + 1) → Fin (b / 2)) × (Fin (n - k + 1) → Fin b)

private def decode {b n k : ℕ} (c : LongCode b n k) : ℕ → ℕ :=
  maxMinMul (fun i => if i = c.1.val then c.2.1.val else digitSeq c.2.2.1 i)
    (digitSeq c.2.2.2)

private def longProducts (b n : ℕ) (v : ℝ) (k : Fin (n + 1)) :
    Set (Fin (n + 1) → Fin b) :=
  {h | v ≤ k.val ∧ digitSeq h ∈ Set.range (decode (b := b) (n := n) (k := k.val))}

private lemma long_mem {b n k : ℕ} (hb : 2 ≤ b) {v : ℝ} (hk : k ≤ n) (hv : v ≤ k)
    {f g h : Fin (n + 1) → Fin b} (hf : lunarLevelCount (b / 2) f ≤ 1)
    (hfg : maxMinMul (digitSeq f) (digitSeq g) = digitSeq h)
    (hF : ∀ t ∈ levelSupport 1 f, t ≤ k) (hG : ∀ t ∈ levelSupport 1 g, t ≤ n - k) :
    h ∈ longProducts b n v ⟨k, by omega⟩ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), ∀ i, i ≠ j → (f i : ℕ) < b / 2 := by
    by_cases he : ∃ j, b / 2 ≤ (f j : ℕ)
    · obtain ⟨j, hj⟩ := he
      refine ⟨j, fun i hi => lt_of_not_ge fun h' => hi ?_⟩
      exact Finset.card_le_one_iff.mp hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, fun i _ => lt_of_not_ge fun h' => he ⟨i, h'⟩⟩
  let u : Fin (k + 1) → Fin (b / 2) := fun i =>
    ⟨min (digitSeq f i) (b / 2 - 1), by omega⟩
  let w : Fin (n - k + 1) → Fin b := fun i =>
    g (i.castLE (Nat.add_le_add_right (Nat.sub_le n k) 1))
  have h₁ : (fun i => if i = j.val then (f j).val else digitSeq u i) = digitSeq f := by
    funext i
    by_cases he : i = j.val
    · subst i
      simp only [digitSeq, dite_eq_left j.isLt, ite_true]
    rw [ite_eq_right he]
    by_cases hi : i < k + 1
    · have hin : i < n + 1 := by omega
      have hlt := hj ⟨i, hin⟩ (fun e => he (congrArg Fin.val e))
      simp only [digitSeq, hi, hin, dite_eq_left, u]
      omega
    · have hh : ¬ 1 ≤ digitSeq f i := fun h' =>
        hi (Nat.lt_succ_of_le (hF i ((mem_levelSupport (by decide : 0 < 1) f).mpr h')))
      rw [digitSeq_of_le _ (by omega)]
      omega
  have h₂ : digitSeq w = digitSeq g := by
    funext i
    by_cases hi : i < n - k + 1
    · simp [w, digitSeq, hi, show i < n + 1 by omega]
    · have hh : ¬ 1 ≤ digitSeq g i := fun h' =>
        hi (Nat.lt_succ_of_le (hG i ((mem_levelSupport (by decide : 0 < 1) g).mpr h')))
      rw [digitSeq_of_le _ (by omega)]
      omega
  refine ⟨hv, ⟨j, f j, u, w⟩, ?_⟩
  change maxMinMul (fun i => if i = j.val then (f j).val else digitSeq u i) (digitSeq w) = _
  rw [h₁, h₂, hfg]

private lemma long_bound {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) (v : ℝ) :
    ((⋃ k, longProducts b n v k).ncard : ℝ) ≤
      (4 * (b : ℝ) ^ 2) * (b : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (-v)) := by
  have hb0 : 0 < b := by omega
  let M := ((n : ℝ) + 1) * (b : ℝ) ^ (n + 3) * (2 : ℝ) ^ (-v)
  have hM (k : Fin (n + 1)) : ((longProducts b n v k).ncard : ℝ) ≤ M := by
    by_cases hv : v ≤ k.val
    · have hi : Function.Injective (digitSeq (n := n + 1) (b := b)) := by
        intro f g e
        funext i
        exact Fin.ext (by simpa only [digitSeq, dite_eq_left i.isLt] using congrFun e i.val)
      have hs : digitSeq '' longProducts b n v k ⊆
          Set.range (decode (b := b) (n := n) (k := k.val)) := by
        rintro _ ⟨h, hh, rfl⟩
        exact hh.2
      have hr := Set.ncard_image_le (s := (Set.univ : Set (LongCode b n k.val))) (f := decode)
      rw [Set.image_univ, Set.ncard_univ] at hr
      have hc := (Set.ncard_le_ncard hs (Set.finite_range _)).trans hr
      rw [Set.ncard_image_of_injective _ hi] at hc
      simp only [LongCode, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin] at hc
      have ha : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast Nat.div_mul_le_self b 2
      refine (Nat.cast_le.mpr hc).trans ?_
      push_cast
      calc
        _ ≤ ((n : ℝ) + 1) * (b * (((b : ℝ) / 2) ^ (k.val + 1) *
              (b : ℝ) ^ (n - k.val + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (by positivity)
        _ = ((n : ℝ) + 1) * (b : ℝ) ^ (n + 3) * (2 : ℝ) ^ (-((k.val + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_pow,
            show n + 3 = k.val + 1 + (n - k.val + 1) + 1 by omega, pow_succ, pow_add,
            div_eq_mul_inv]
          ring
        _ ≤ M := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
    · have he : longProducts b n v k = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hv h.1
      rw [he, Set.ncard_empty, Nat.cast_zero]
      dsimp [M]
      positivity
  have hc : ((⋃ k, longProducts b n v k).ncard : ℝ) ≤
      ∑ k, ((longProducts b n v k).ncard : ℝ) := by
    exact_mod_cast Set.ncard_iUnion_le_of_fintype (longProducts b n v)
  refine (hc.trans (Finset.sum_le_sum fun i _ => hM i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ = ((n : ℝ) + 1) ^ 2 * ((b : ℝ) ^ (n + 3) * (2 : ℝ) ^ (-v)) := by dsimp [M]; ring
    _ ≤ (2 * (n : ℝ)) ^ 2 * ((b : ℝ) ^ (n + 3) * (2 : ℝ) ^ (-v)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by rw [show n + 3 = n + 1 + 2 by omega, pow_add]; ring

private lemma product_comm (f g : ℕ → ℕ) : maxMinMul f g = maxMinMul g f := by
  have h (a b : ℕ → ℕ) (t : ℕ) : maxMinMul a b t ≤ maxMinMul b a t := by
    apply Finset.sup_le
    rintro ⟨i, j⟩ hij
    change min (a i) (b j) ≤ _
    rw [min_comm]
    apply Finset.le_sup (f := fun p : ℕ × ℕ => min (b p.1) (a p.2)) (b := (j, i))
    rw [Finset.mem_antidiagonal, add_comm]
    exact Finset.mem_antidiagonal.mp hij
  exact funext fun t => le_antisymm (h f g t) (h g f t)

private lemma cover {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (d v : ℝ) :
    lunarDecomposableSet b n ⊆ lunarHoeffdingExtremalSet b n d ∪
      (lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d) ∪
      shortProducts b n ⌊v⌋₊ d ∪ ⋃ k, longProducts b n v k := by
  rintro h ⟨f, g, hf, hg, hfg⟩
  by_cases hH : h ∈ lunarHoeffdingExtremalSet b n d
  · exact Or.inl (Or.inl (Or.inl hH))
  by_cases hL : h ∈ lunarLevelDecomposableSet b n
  · exact Or.inl (Or.inl (Or.inr ⟨hL, hH⟩))
  obtain ⟨u, w, hu, hw, he, hlow⟩ : ∃ u w : Fin (n + 1) → Fin b,
      2 ≤ lunarLevelCount 1 u ∧ 2 ≤ lunarLevelCount 1 w ∧
      maxMinMul (digitSeq u) (digitSeq w) = digitSeq h ∧ lunarLevelCount (b / 2) u ≤ 1 := by
    by_cases h' : 2 ≤ lunarLevelCount (b / 2) f
    · have h'' : ¬ 2 ≤ lunarLevelCount (b / 2) g := fun H => hL ⟨f, g, h', H, hfg⟩
      exact ⟨g, f, hg, hf, (product_comm _ _).trans hfg, by omega⟩
    · exact ⟨f, g, hf, hg, hfg, by omega⟩
  have hne : (levelSupport 1 u).Nonempty := Finset.card_pos.mp (by rw [card_levelSupport]; omega)
  let k := (levelSupport 1 u).max' hne
  have htop : k ∈ levelSupport 1 u := Finset.max'_mem _ _
  have hk : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (levelSupport_subset_range 1 u htop))
  have hu' : ∀ t ∈ levelSupport 1 u, t ≤ k := fun t ht => Finset.le_max' _ t ht
  by_cases hm : k ≤ ⌊v⌋₊
  · exact Or.inl (Or.inr ⟨hH, u, w, hu, hw, he, fun t ht => (hu' t ht).trans hm⟩)
  have hv : v ≤ k := le_of_lt (lt_of_lt_of_le (Nat.lt_floor_add_one v)
    (by exact_mod_cast Nat.lt_of_not_ge hm))
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, long_mem hb hk hv hlow he hu' ?_⟩)
  intro t ht
  have hsum : k + t ∈ levelSupport 1 h := by
    rw [← levelSupport_add (by decide : 0 < 1) he]
    exact Finset.mem_add.mpr ⟨k, htop, t, ht, rfl⟩
  have := Finset.mem_range.mp (levelSupport_subset_range 1 h hsum)
  omega

private lemma union_bound {α : Type} [Finite α] {S T : Set α} {x y : ℝ}
    (hs : (S.ncard : ℝ) ≤ x) (ht : (T.ncard : ℝ) ≤ y) :
    ((S ∪ T).ncard : ℝ) ≤ x + y := by
  exact le_trans (by exact_mod_cast Set.ncard_union_le S T) (add_le_add hs ht)

private lemma adjust_level (n : ℕ) (d : ℝ) :
    (2 : ℝ) ^ (d / 2 - n / 3) ≤ 2 * (2 : ℝ) ^ (d / 2 - (n + 1) / 3) := by
  conv_rhs => lhs; rw [← Real.rpow_one 2]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Helpers

/-- **Upper bound on the number of decomposable lunar numbers.** Fix an integer $b \ge 2$. There
is a constant $C > 0$ such that for every integer $n \ge 2$ and all reals $d > 0$ and $v > 0$, the
set $\Sigma_b^n$ of decomposable lunar numbers of base $b$ and degree at most $n$ satisfies
$$|\Sigma_b^n| \le C b^{n+1} \Big(n^2 e^{-d^2/(4(n+2))} + n^{2d+4} 2^{d/2-(n+1)/3} +
v n^{2d+2} 2^v b^{d/2-n/b} + n^2 2^{-v}\Big).$$

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7,
Proposition 21 (`jis-2025-25.2.7-prop-21`). -/
public theorem lunarDecomposableSet_ncard_le {b : ℕ} (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ d v : ℝ, 0 < d → 0 < v →
      ((lunarDecomposableSet b n).ncard : ℝ) ≤ C * (b : ℝ) ^ (n + 1) *
        ((n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2))) +
          (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ (d / 2 - (n + 1) / 3) +
          v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v * (b : ℝ) ^ (d / 2 - n / b) +
          (n : ℝ) ^ 2 * (2 : ℝ) ^ (-v))
    := by
  obtain ⟨A, hA, hH⟩ := lunarHoeffdingExtremalSet_ncard_le hb
  obtain ⟨K, hK, hS⟩ := short_bound hb
  let C := A + 2 + K + 4 * (b : ℝ) ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n hn d v hd hv
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hC : A ≤ C ∧ 2 ≤ C ∧ K ≤ C ∧ 4 * (b : ℝ) ^ 2 ≤ C := by
    dsimp [C]
    exact ⟨by linarith [sq_nonneg (b : ℝ)], by linarith [sq_nonneg (b : ℝ)],
      by linarith [sq_nonneg (b : ℝ)], by linarith⟩
  have h₁ : ((lunarHoeffdingExtremalSet b n d).ncard : ℝ) ≤
      C * (b : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2)))) := by
    refine (hH n (by omega) d hd).trans ?_
    rw [show A * (n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2))) * (b : ℝ) ^ n =
      A * (b : ℝ) ^ n * ((n : ℝ) ^ 2 * Real.exp (-d ^ 2 / (4 * (n + 2)))) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hC.1
      (pow_le_pow_right₀ hb' (Nat.le_succ n)) (by positivity) (hA.le.trans hC.1)) (by positivity)
  have h₂ : ((lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d).ncard : ℝ) ≤
      C * (b : ℝ) ^ (n + 1) * ((n : ℝ) ^ (2 * d + 4) *
        (2 : ℝ) ^ (d / 2 - (n + 1) / 3)) := by
    refine (lunarLevelDecomposableSet_diff_ncard_le hb n hd).trans ?_
    calc
      _ ≤ (n : ℝ) ^ (2 * d + 4) * (2 * (2 : ℝ) ^ (d / 2 - (n + 1) / 3)) *
          (b : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (adjust_level n d) (by positivity)) (by positivity)
      _ = 2 * (b : ℝ) ^ (n + 1) * ((n : ℝ) ^ (2 * d + 4) *
          (2 : ℝ) ^ (d / 2 - (n + 1) / 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC.2.1 (by positivity)) (by positivity)
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard (cover hb n d v))).trans ?_
  rw [mul_add, mul_add (C * _) (_ + _), mul_add (C * _) (_ * _)]
  refine union_bound (union_bound (union_bound h₁ h₂) ?_) ?_
  · exact (hS n hn d v hd hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC.2.2.1 (by positivity)) (by positivity))
  · exact (long_bound hb hn v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC.2.2.2 (by positivity)) (by positivity))

end

end MetaMathlibExt
