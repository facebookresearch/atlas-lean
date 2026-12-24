/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist
public import MathlibExt.Combinatorics.Enumerative.CatalanCapacityRecurrence

/-!
# Capacity of smooth words ending at their maximum

Cut just after the penultimate visit to the maximum. In a nonempty intervening block,
smoothness forces both endpoint heights to be one below the maximum. Its contribution to
capacity is the area of the enclosing rectangle minus the sum of its letters. The cut adapts
the Catalan-word decomposition in `CatalanCapacityRecurrence` to steps of size at most one
in either direction.
-/

namespace MetaMathlibExt.SmoothTerminal

open Finset Polynomial LaurentPolynomial catalanCapacityDist_recurrence

private abbrev Word (n : ℕ) := Fin n → ℕ
private abbrev Step (a b : ℕ) := b ≤ a + 1 ∧ a ≤ b + 1
private abbrev Walk {n} (w : Word n) := ∀ a b : Fin n, b.val = a.val + 1 → Step (w a) (w b)
private abbrev bounded {n} (w : Word n) (i : ℕ) := ∀ k, w k ≤ i
private abbrev ending (n i : ℕ) := wordsBoundedBy (wordsEndingIn (smoothWords n) i) i
private abbrev prior (n i : ℕ) := (smoothWords (n + 1)).filter fun w ↦
  bounded w i ∧ i ≤ w (Fin.last n) + 1
private abbrev low (n i : ℕ) := (prior n i).filter fun w ↦ ∀ k, w k < i
private noncomputable def gaps (n i m : ℕ) := by
  classical
  exact (prior n i).filter (IsGap i m)

private lemma end_mem {n i : ℕ} {w : Word (n + 1)} : w ∈ ending (n + 1) i ↔
    w ∈ smoothWords (n + 1) ∧ w (Fin.last n) = i ∧ bounded w i := by
  simp only [ending, wordsBoundedBy, ending_succ, mem_filter, and_assoc, bounded]

private lemma walk_append {p m : ℕ} (v : Word (p + 1)) (u : Word (m + 1)) :
    Walk (Fin.append v u) ↔ Walk v ∧ Walk u ∧ Step (v (Fin.last p)) (u 0) := by
  constructor
  · intro h
    exact ⟨fun a b he ↦ by simpa using h (a.castAdd _) (b.castAdd _) he,
      fun a b he ↦ by simpa using h (a.natAdd _) (b.natAdd _) (by simp [he, Nat.add_assoc]),
      by simpa using h ((Fin.last p).castAdd _) ((0 : Fin (m + 1)).natAdd _) rfl⟩
  · rintro ⟨hl, hr, join⟩
    unfold Walk
    rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
    constructor <;> intro a <;> rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)] <;>
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
    · refine ⟨hl a, fun b he ↦ ?_⟩
      have ha : a = Fin.last p := Fin.ext (by have := a.isLt; simp; omega)
      have hb : b = 0 := Fin.ext (by change b.val = 0; have := a.isLt; omega)
      simpa [ha, hb] using join
    · exact ⟨fun b he ↦ by have := b.isLt; omega, fun b he ↦ hr a b (by omega)⟩

private lemma smooth_iff {n} (w : Word (n + 1)) : w ∈ smoothWords (n + 1) ↔
    (∀ k, 1 ≤ w k) ∧ w 0 = 1 ∧ Walk w := by
  rw [mem_smoothWords_iff]
  constructor
  · rintro ⟨hp, hz, hs⟩; exact ⟨hp, hz 0 rfl, hs⟩
  · rintro ⟨hp, hz, hs⟩; exact ⟨hp, fun j hj ↦ (show j = 0 from Fin.ext hj) ▸ hz, hs⟩

private lemma smooth_append {p m} (v : Word (p + 1)) (u : Word (m + 1)) :
    Fin.append v u ∈ smoothWords (p + 1 + (m + 1)) ↔
      v ∈ smoothWords (p + 1) ∧ (∀ b, 1 ≤ u b) ∧ Walk u ∧ Step (v (Fin.last p)) (u 0) := by
  calc
    _ ↔ _ := smooth_iff (n := p + 1 + m) (Fin.append (m := p + 1) (n := m + 1) v u)
    _ ↔ _ := by
      change (∀ k : Fin ((p + 1) + (m + 1)), 1 ≤ Fin.append v u k) ∧ _ ↔ _
      rw [walk_append, Fin.forall_fin_add (m := p + 1) (n := m + 1), smooth_iff]
      have hz : Fin.append v u 0 = v 0 := by
        exact (congrArg (Fin.append v u) (show (0 : Fin ((p + 1) + (m + 1))) =
          (0 : Fin (p + 1)).castAdd (m + 1) from Fin.ext (by simp))).trans (Fin.append_left ..)
      simp only [Fin.append_left, Fin.append_right, hz]; tauto

private lemma snoc_mem {n i} (hi : 1 ≤ i) (v : Word (n + 1)) :
    Fin.snoc (α := fun _ ↦ ℕ) v i ∈ ending (n + 2) i ↔ v ∈ prior n i := by
  let u : Word 1 := fun _ ↦ i
  have eq : Fin.append v u = Fin.snoc (α := fun _ ↦ ℕ) v i := Fin.append_right_eq_snoc ..
  rw [end_mem, Fin.snoc_last, ← eq, smooth_append]
  simp only [bounded, Fin.forall_fin_add (m := n + 1) (n := 1), Fin.append_left,
    Fin.append_right, u, Walk, Step, hi, forall_const, le_rfl, and_true, true_and, prior,
    mem_filter]
  grind

private lemma sum_prior (n i : ℕ) (hi : 1 ≤ i) : toLaurent (smoothMaxEndCapacityDist (n + 2) i) =
    ∑ w ∈ prior n i, snocWeight i w := by
  simp only [smoothMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow]
  symm
  refine sum_nbij' (Fin.snoc (α := fun _ ↦ ℕ) · i) Fin.init
    (fun w hw ↦ (snoc_mem hi w).mpr hw) ?_ (fun _ _ ↦ Fin.init_snoc ..) ?_ (fun _ _ ↦ rfl)
  · intro w hw; apply (snoc_mem hi _).mp
    have eq : Fin.snoc (α := fun _ ↦ ℕ) (Fin.init w) i = w := by
      rw [← (end_mem.mp hw).2.1, Fin.snoc_init_self]
    rwa [eq]
  · intro w hw; rw [← (end_mem.mp hw).2.1, Fin.snoc_init_self]

private lemma end_sum (n i : ℕ) :
    (∑ w ∈ ending n i, (T (wordCapacity w : ℤ) : LaurentPolynomial ℤ)) =
      toLaurent (smoothMaxEndCapacityDist n i) := by
  simp only [smoothMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow]

private lemma low_sum (n i : ℕ) : (∑ w ∈ low n i, snocWeight i w) =
    toLaurent (smoothMaxEndCapacityDist (n + 1) (i - 1)) := by
  have eq : low n i = ending (n + 1) (i - 1) := by
    ext w
    rw [end_mem]; simp only [low, prior, mem_filter, bounded]
    constructor
    · rintro ⟨⟨hw, _, hl⟩, hlt⟩
      exact ⟨hw, by have := hlt (Fin.last n); omega, fun j ↦ by have := hlt j; omega⟩
    · rintro ⟨hw, he, hb⟩
      have hpos := ((mem_smoothWords_iff w).mp hw).1 (Fin.last n)
      exact ⟨⟨hw, fun j ↦ (hb j).trans (Nat.sub_le ..), by omega⟩, fun j ↦ by have := hb j; omega⟩
  rw [eq, ← end_sum]; apply sum_congr rfl; intro w hw
  obtain ⟨_, hl, hb⟩ := end_mem.mp hw
  rw [snocWeight, capacity_snoc w i (Or.inl (hl ▸ hb))]

private lemma zero_sum (n i : ℕ) : (∑ w ∈ gaps n i 0, snocWeight i w) =
    toLaurent (smoothMaxEndCapacityDist (n + 1) i) := by
  classical
  have eq : gaps n i 0 = ending (n + 1) i := by
    ext w
    rw [end_mem]; simp only [gaps, prior, mem_filter, IsGap, Nat.add_zero]
    constructor
    · rintro ⟨⟨hw, hb, _⟩, a, ha, hi, _⟩
      have he : a = Fin.last n := Fin.ext ha
      exact ⟨hw, le_antisymm (hb _) (he ▸ hi), hb⟩
    · rintro ⟨hw, he, hb⟩
      exact ⟨⟨hw, hb, by omega⟩, Fin.last n, rfl, he.ge,
        fun j hj ↦ ((Fin.le_last j).not_gt hj).elim⟩
  rw [eq, ← end_sum]; apply sum_congr rfl; intro w hw
  rw [snocWeight, capacity_snoc w i (Or.inr (end_mem.mp hw).2.1.ge)]

private lemma split_prior (n i : ℕ) : (∑ w ∈ prior n i, snocWeight i w) =
    (∑ w ∈ low n i, snocWeight i w) +
      ∑ m ∈ Icc 0 (n + 1 - i), ∑ w ∈ gaps n i m, snocWeight i w := by
  classical
  have cover : prior n i = low n i ∪ (Icc 0 (n + 1 - i)).biUnion (gaps n i) := by
    ext w; constructor
    · intro hw
      let hits := univ.filter fun k ↦ i ≤ w k
      by_cases h : hits.Nonempty
      · let k := hits.max' h
        have hki : i ≤ w k := (mem_filter.mp (hits.max'_mem h)).2
        obtain ⟨hp, hz, hs⟩ := (mem_smoothWords_iff w).mp (mem_filter.mp hw).1
        have ht := height_le_index ((mem_catalanWords_iff w).mpr
          ⟨hp, hz, fun a b h ↦ (hs a b h).1⟩) k
        refine mem_union_right _ (mem_biUnion.mpr ⟨n - k.val, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
          mem_filter.mpr ⟨hw, k, by have := k.isLt; omega, hki, ?_⟩⟩)
        intro a ha
        exact lt_of_not_ge fun hh ↦ ha.not_ge (hits.le_max' _ (mem_filter.mpr ⟨mem_univ _, hh⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, fun a ↦ lt_of_not_ge fun hh ↦
          h ⟨a, mem_filter.mpr ⟨mem_univ _, hh⟩⟩⟩)
    · intro h
      rcases mem_union.mp h with hl | hg
      · exact (mem_filter.mp hl).1
      · obtain ⟨m, _, hm⟩ := mem_biUnion.mp hg; exact (mem_filter.mp hm).1
  rw [cover, sum_union, sum_biUnion]
  · intro m _ m' _ h; exact disjoint_left.mpr fun w hw hw' ↦
      h (gap_unique (mem_filter.mp hw).2 (mem_filter.mp hw').2)
  · apply disjoint_left.mpr; intro w hw h
    obtain ⟨_, _, hg⟩ := mem_biUnion.mp h
    obtain ⟨k, _, hk, _⟩ := (mem_filter.mp hg).2
    exact ((mem_filter.mp hw).2 k).not_ge hk

-- The letters of a gap form a smooth walk from i-1 to itself below height i.
private abbrev plateau (m j : ℕ) := wordsEndingIn
  ((Fintype.piFinset (fun _ : Fin m ↦ Icc 1 j)).filter fun u ↦
    (∀ a : Fin m, a.val = 0 → u a = j) ∧ Walk u) j

private lemma plateau_mem {m j} {u : Word (m + 1)} : u ∈ plateau (m + 1) j ↔
    (∀ b, 1 ≤ u b ∧ u b ≤ j) ∧ u 0 = j ∧ Walk u ∧ u (Fin.last m) = j := by
  simp only [plateau, ending_succ, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨⟨hb, hf, hs⟩, hl⟩; exact ⟨hb, hf 0 rfl, hs, hl⟩
  · rintro ⟨hb, hf, hs, hl⟩
    exact ⟨⟨hb, fun k hk ↦ (show k = 0 from Fin.ext hk) ▸ hf, hs⟩, hl⟩

private lemma gap_append {p m i : ℕ} (v : Word (p + 1)) (u : Word (m + 1)) :
    IsGap (n := p + 1 + m) i (m + 1) (Fin.append (m := p + 1) (n := m + 1) v u) ↔
      i ≤ v (Fin.last p) ∧ ∀ b, u b < i := by
  let k := (Fin.last p).castAdd (m + 1)
  have hk : k.val = p := rfl
  constructor
  · rintro ⟨a, ha, hv, hu⟩
    have ea : a = k := Fin.ext (by omega)
    subst a
    exact ⟨by simpa only [k, Fin.append_left] using hv, fun b ↦ by
      simpa only [Fin.append_right] using hu (b.natAdd _) (castAdd_lt_natAdd _ _)⟩
  · rintro ⟨hv, hu⟩
    refine ⟨k, by omega, by simpa [k] using hv, ?_⟩
    change ∀ a : Fin ((p + 1) + (m + 1)), k < a → Fin.append (m := p + 1) (n := m + 1) v u a < i
    rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
    exact ⟨fun a h ↦ ((Fin.le_last a).not_gt (show Fin.last p < a from h)).elim,
      fun b _ ↦ by simpa only [Fin.append_right] using hu b⟩

private lemma append_gap {p m i : ℕ} (hi : 1 < i) (v : Word (p + 1)) (u : Word (m + 1)) :
    Fin.append (m := p + 1) (n := m + 1) v u ∈ gaps (p + 1 + m) i (m + 1) ↔
      v ∈ ending (p + 1) i ∧ u ∈ plateau (m + 1) (i - 1) := by
  classical
  have ht : Fin.append (m := p + 1) (n := m + 1) v u (Fin.last (p + 1 + m)) = u (Fin.last m) := by
    rw [← Fin.natAdd_last]; exact Fin.append_right ..
  have hb : bounded (Fin.append (m := p + 1) (n := m + 1) v u) i ↔ bounded v i ∧ bounded u i := by
    unfold bounded; rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
    simp only [Fin.append_left, Fin.append_right]
  simp only [gaps, prior, mem_filter, gap_append v u, ht, end_mem, plateau_mem]
  have ha := smooth_append v u
  change (Fin.append (m := p + 1) (n := m + 1) v u ∈ smoothWords (p + 1 + (m + 1)) ∧ _) ∧ _ ↔ _
  rw [ha]; unfold bounded Step; grind

private lemma weighted_gap (p m i : ℕ) (hi : 1 < i) :
    (∑ w ∈ gaps (p + 1 + m) i (m + 1), snocWeight i w) =
      T (((m + 1) * i : ℕ) : ℤ) * toLaurent (smoothMaxEndCapacityDist (p + 1) i) *
        invert (toLaurent (smoothPlateauAreaDist (m + 1) (i - 1))) := by
  rw [← end_sum]
  change _ = _ * _ * invert (toLaurent (areaDist (plateau (m + 1) (i - 1))))
  simp only [areaDist, map_sum, toLaurent_X_pow, invert_T, mul_sum, sum_mul]
  rw [sum_comm, ← sum_product (f := fun z : Word (p + 1) × Word (m + 1) ↦
    T (((m + 1) * i : ℕ) : ℤ) * T (wordCapacity z.1 : ℤ) * T (-(wordArea z.2 : ℤ)))]
  symm
  refine sum_nbij' (fun z ↦ Fin.append (m := p + 1) (n := m + 1) z.1 z.2)
    (fun w ↦ (fun a ↦ w (a.castAdd (m + 1)), fun b ↦ w (b.natAdd (p + 1)))) ?_ ?_ ?_ ?_ ?_
  · intro z hz; exact (append_gap hi ..).mpr (mem_product.mp hz)
  · intro w hw; apply mem_product.mpr; apply (append_gap hi ..).mp; rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨v, u⟩ _; simp only [Fin.append_left, Fin.append_right]
  · exact fun _ _ ↦ Fin.append_castAdd_natAdd
  · rintro ⟨v, u⟩ hz
    obtain ⟨hv, hu⟩ := mem_product.mp hz
    have hend := (end_mem.mp hv).2.1
    have bound (b) : u b ≤ i := ((plateau_mem.mp hu).1 b).2.trans (Nat.sub_le ..)
    rw [snocWeight, capacity_append_snoc v u hend.ge bound, Nat.cast_add,
      Nat.cast_sub (area_le_mul u bound), ← T_add, ← T_add]
    congr 1; abel

private lemma positive_sum {n i m : ℕ} (hi : 1 < i) (hm : m ∈ Icc 1 (n + 1 - i)) :
    (∑ w ∈ gaps n i m, snocWeight i w) =
      T ((m * i : ℕ) : ℤ) * toLaurent (smoothMaxEndCapacityDist (n + 1 - m) i) *
        invert (toLaurent (smoothPlateauAreaDist m (i - 1))) := by
  obtain ⟨_, _⟩ := mem_Icc.mp hm
  have e := weighted_gap (n - m) (m - 1) i hi
  rwa [show n - m + 1 = n + 1 - m by omega,
    show n + 1 - m + (m - 1) = n by omega, show m - 1 + 1 = m by omega] at e

end MetaMathlibExt.SmoothTerminal

namespace MetaMathlibExt

open Polynomial LaurentPolynomial

/-- **Recurrence for the capacity distribution of smooth words ending in their largest letter.**
Let $s(n, i; q)$ be the capacity distribution of the smooth words of length $n$ that end in $i$ and
have largest letter $i$, and let $t(m, j; q)$ be the area distribution (the area of a word is the
sum of its letters) of the words of length $m$ over $\{1, \dots, j\}$ that begin and end with $j$
and whose adjacent letters differ by at most $1$. For $1 < i < n$, in the ring
$\mathbb{Z}[q, q^{-1}]$ of Laurent polynomials,
$$
s(n, i; q) = s(n - 1, i; q) + s(n - 1, i - 1; q) +
\sum_{m=1}^{n-i-1} q^{mi}\, s(n - m - 1, i; q)\, t(m, i - 1; 1/q).
$$

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 7 (`integers-2025-A5-lem-7`). -/
public theorem smoothMaxEndCapacityDist_recurrence (n i : ℕ) (hi : 1 < i) (hin : i < n) :
    toLaurent (smoothMaxEndCapacityDist n i) =
      toLaurent (smoothMaxEndCapacityDist (n - 1) i) +
        toLaurent (smoothMaxEndCapacityDist (n - 1) (i - 1)) +
        ∑ m ∈ Finset.Icc 1 (n - i - 1),
          T ((m * i : ℕ) : ℤ) * toLaurent (smoothMaxEndCapacityDist (n - m - 1) i) *
            invert (toLaurent (smoothPlateauAreaDist m (i - 1))) := by
  classical
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have range_eq : Finset.Icc 0 (p + 1 - i) = insert 0 (Finset.Icc 1 (p + 1 - i)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [SmoothTerminal.sum_prior p i (by omega), SmoothTerminal.split_prior, range_eq,
    Finset.sum_insert (by simp), SmoothTerminal.zero_sum, SmoothTerminal.low_sum]
  simp only [show p + 2 - 1 = p + 1 by omega, show p + 2 - i - 1 = p + 1 - i by omega,
    show ∀ m, p + 2 - m - 1 = p + 1 - m from fun m ↦ by omega]
  rw [add_left_comm, ← add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun m hm ↦ SmoothTerminal.positive_sum hi hm

end MetaMathlibExt
