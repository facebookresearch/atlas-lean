/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothWordCount
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.CatalanCapacityRecurrence

/-!
# Restricted smooth words ending at their maximum

Remove the last `j + 1`. If it was the first occurrence, the prefix ends at its maximum `j`.
Otherwise split at the previous `j + 1`: the intervening block is empty or a restricted plateau
from `j` to `j`. Its capacity contribution is its length times `j + 1` minus its area. We use
the gap and capacity lemmas of `CatalanCapacityRecurrence` and adapt the block decomposition
of `SmoothCapacityRecurrence` to the forbidden step from `1` to `1`.
-/

namespace MetaMathlibExt

open Polynomial LaurentPolynomial

@[expose] public section

/-- **Capacity distribution of restricted smooth words ending in their largest letter.** For
natural numbers $n$ and $i$, $s^*(n, i; q)$ is the polynomial $\sum_w q^{\mathrm{cap}(w)}$ in
$\mathbb{Z}[q]$, where $w$ ranges over the restricted smooth words of length $n$ (smooth words
with no two adjacent letters equal to $1$) whose last letter is $i$ and all of whose letters are
at most $i$, and $\mathrm{cap}(w)$ is the capacity of $w$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 4, definition of `s*(n, i; q)`
(not read; unverified). -/
public noncomputable def restrictedSmoothMaxEndCapacityDist (n i : ℕ) : ℤ[X] :=
  capacityDist (wordsBoundedBy (wordsEndingIn (restrictedSmoothWords n) i) i)

/-- **Area polynomial of restricted smooth words between two top letters.** For natural numbers
$m$ and $j$, let $\mathcal{T}^*_{m,j}$ be the set of words $w = w_1 \cdots w_m$ over
$\{1, \dots, j\}$ with $w_1 = w_m = j$, $w_{k+1} \le w_k + 1$ and $w_k \le w_{k+1} + 1$ for
$1 \le k < m$, and no two adjacent letters both equal to $1$ (so $\mathcal{T}^*_{0,j}$ is empty).
Then $t^*(m, j; q)$ is the polynomial $\sum_{w \in \mathcal{T}^*_{m,j}} q^{w_1 + \cdots + w_m}$ in
$\mathbb{Z}[q]$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 4, definition of `t*(m, j; q)`
(not read; unverified). -/
public noncomputable def restrictedSmoothPlateauAreaDist (m j : ℕ) : ℤ[X] :=
  areaDist (wordsEndingIn ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 j).filter fun w =>
    (∀ i : Fin m, i.val = 0 → w i = j) ∧
      ∀ i k : Fin m, k.val = i.val + 1 →
        w k ≤ w i + 1 ∧ w i ≤ w k + 1 ∧ ¬(w i = 1 ∧ w k = 1)) j)

end

namespace RestrictedSmoothMaxEnd

open Finset catalanCapacityDist_recurrence

private abbrev tops (n i : ℕ) :=
  wordsBoundedBy (wordsEndingIn (restrictedSmoothWords n) i) i

private theorem mem_tops {n i : ℕ} {w : Fin (n + 1) → ℕ} :
    w ∈ tops (n + 1) i ↔ w ∈ restrictedSmoothWords (n + 1) ∧ w (Fin.last n) = i ∧
      ∀ a, w a ≤ i := by
  simp only [tops, wordsBoundedBy, ending_succ, mem_filter, and_assoc]

private abbrev plateaus (m j : ℕ) :=
  wordsEndingIn ((Fintype.piFinset fun _ : Fin m => Icc 1 j).filter fun w =>
    (∀ i : Fin m, i.val = 0 → w i = j) ∧
      ∀ i k : Fin m, k.val = i.val + 1 →
        w k ≤ w i + 1 ∧ w i ≤ w k + 1 ∧ ¬(w i = 1 ∧ w k = 1)) j

private theorem mem_plateaus {m j : ℕ} (u : Fin (m + 1) → ℕ) :
    u ∈ plateaus (m + 1) j ↔ (∀ b, 1 ≤ u b ∧ u b ≤ j) ∧ u 0 = j ∧
      (∀ a b : Fin (m + 1), b.val = a.val + 1 →
        u b ≤ u a + 1 ∧ u a ≤ u b + 1 ∧ ¬(u a = 1 ∧ u b = 1)) ∧ u (Fin.last m) = j := by
  simp only [plateaus, ending_succ, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨⟨hb, h0, hs⟩, hl⟩
    exact ⟨hb, h0 0 rfl, hs, hl⟩
  · rintro ⟨hb, h0, hs, hl⟩
    exact ⟨⟨hb, fun a ha => by rwa [show a = 0 from Fin.ext ha], hs⟩, hl⟩

-- Each adjacent pair lies in one block or crosses the join.
private theorem append_mem_restricted {p m : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin (m + 1) → ℕ) :
    Fin.append v u ∈ restrictedSmoothWords (p + 1 + (m + 1)) ↔
      v ∈ restrictedSmoothWords (p + 1) ∧ (∀ b, 1 ≤ u b) ∧
      (∀ a b : Fin (m + 1), b.val = a.val + 1 →
        u b ≤ u a + 1 ∧ u a ≤ u b + 1 ∧ ¬(u a = 1 ∧ u b = 1)) ∧
      u 0 ≤ v (Fin.last p) + 1 ∧ v (Fin.last p) ≤ u 0 + 1 ∧
      ¬(v (Fin.last p) = 1 ∧ u 0 = 1) := by
  rw [mem_restrictedSmoothWords_iff, mem_restrictedSmoothWords_iff]
  constructor
  · rintro ⟨hpos, hzero, hstep⟩
    refine ⟨⟨fun a => ?_, fun a ha => ?_, fun a b hab => ?_⟩, fun b => ?_, fun a b hab => ?_, ?_⟩
    · simpa using hpos (a.castAdd (m + 1))
    · simpa using hzero (a.castAdd (m + 1)) ha
    · simpa using hstep (a.castAdd (m + 1)) (b.castAdd (m + 1)) hab
    · simpa using hpos (b.natAdd (p + 1))
    · simpa using hstep (a.natAdd (p + 1)) (b.natAdd (p + 1)) (by simp [hab, Nat.add_assoc])
    · simpa using hstep ((Fin.last p).castAdd (m + 1)) ((0 : Fin (m + 1)).natAdd (p + 1)) rfl
  · rintro ⟨⟨hp, hz, hs⟩, ht, hs', hj⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      simpa only [Fin.append_left, Fin.append_right] using And.intro hp ht
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
      exact ⟨hz, fun _ h => by omega⟩
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      constructor <;> intro a <;> rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)] <;>
        simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
      · refine ⟨hs a, ?_⟩
        intro b hab
        have ea : a = Fin.last p := Fin.ext (by have := a.isLt; simp; omega)
        have eb : b = 0 := Fin.ext (by rw [Fin.val_zero]; have := a.isLt; omega)
        rw [ea, eb]
        exact hj
      · exact ⟨fun b hab => by have := b.isLt; omega, fun b hab => hs' a b (by omega)⟩

-- Prefixes to which we can append the maximum `j + 1`, for `j ≥ 1`.
private def prefixes (n j : ℕ) :=
  (restrictedSmoothWords (n + 1)).filter fun w => j ≤ w (Fin.last n) ∧ ∀ a, w a ≤ j + 1

private theorem snoc_mem_tops {n j : ℕ} (hj : 1 ≤ j) (v : Fin (n + 1) → ℕ) :
    Fin.snoc (α := fun _ => ℕ) v (j + 1) ∈ tops (n + 2) (j + 1) ↔ v ∈ prefixes n j := by
  let u : Fin 1 → ℕ := fun _ => j + 1
  have e : Fin.append v u = Fin.snoc (α := fun _ => ℕ) v (j + 1) := Fin.append_right_eq_snoc ..
  rw [mem_tops, Fin.snoc_last, Fin.forall_fin_succ', ← e, append_mem_restricted (m := 0)]
  simp only [e, Fin.snoc_castSucc, Fin.snoc_last, prefixes, mem_filter]
  have h : (∀ a, v a ≤ j + 1) → v (Fin.last n) ≤ j + 1 + 1 :=
    fun hb => (hb (Fin.last n)).trans (Nat.le_succ _)
  simpa [u, show j ≠ 0 by omega, and_assoc] using
    (show v ∈ restrictedSmoothWords (n + 1) → j ≤ v (Fin.last n) →
      (∀ a, v a ≤ j + 1) → v (Fin.last n) ≤ j + 1 + 1 from fun _ _ => h)

private theorem sum_snoc {n j : ℕ} (hj : 1 ≤ j) :
    toLaurent (restrictedSmoothMaxEndCapacityDist (n + 2) (j + 1)) =
      ∑ v ∈ prefixes n j, snocWeight (j + 1) v := by
  have last : ∀ w ∈ tops (n + 2) (j + 1), Fin.snoc (α := fun _ => ℕ) (Fin.init w) (j + 1) = w := by
    intro w hw
    rw [← (mem_tops.mp hw).2.1, Fin.snoc_init_self]
  simp only [restrictedSmoothMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow]
  symm
  refine sum_nbij' (Fin.snoc (α := fun _ => ℕ) · (j + 1)) Fin.init
    (fun w hw => (snoc_mem_tops hj w).mpr hw) ?_ (fun w _ => Fin.init_snoc ..) last (fun _ _ => rfl)
  intro w hw
  apply (snoc_mem_tops hj _).mp
  rwa [last w hw]

private noncomputable def gaps (n j m : ℕ) := by
  classical
  exact (prefixes n j).filter (IsGap (j + 1) m)

-- Partition by the rightmost previous maximum, allowing the entire range of gap lengths.
private theorem partition (n j : ℕ) :
    prefixes n j = tops (n + 1) j ∪ (range (n + 1)).biUnion (gaps n j) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hr, hl, hb⟩ := mem_filter.mp hw
    let s := univ.filter fun k => j + 1 ≤ w k
    by_cases hs : s.Nonempty
    · let k := s.max' hs
      have ht : j + 1 ≤ w k := (mem_filter.mp (max'_mem s hs)).2
      have hk := k.isLt
      refine mem_union_right _ (mem_biUnion.mpr ⟨n - k.val, mem_range.mpr (by omega),
        mem_filter.mpr ⟨hw, k, by omega, ht, fun a ha => ?_⟩⟩)
      exact lt_of_not_ge fun h => ha.not_ge (le_max' s a (mem_filter.mpr ⟨mem_univ _, h⟩))
    · have h : ∀ k, w k ≤ j := fun k => Nat.le_of_not_lt fun hk =>
        hs ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
      exact mem_union_left _ (mem_tops.mpr ⟨hr, le_antisymm (h _) hl, h⟩)
  · intro hw
    rcases mem_union.mp hw with hl | ht
    · obtain ⟨hr, he, hb⟩ := mem_tops.mp hl
      exact mem_filter.mpr ⟨hr, he.ge, fun k => (hb k).trans (Nat.le_succ _)⟩
    · obtain ⟨m, _, hm⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp hm).1

private theorem sum_tops (n j i : ℕ) :
    (∑ w ∈ tops (n + 1) j, snocWeight i w) =
      toLaurent (restrictedSmoothMaxEndCapacityDist (n + 1) j) := by
  simp only [restrictedSmoothMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow, tops]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨_, he, hb⟩ := mem_tops.mp hw
  rw [snocWeight, capacity_snoc w i (Or.inl fun a => (hb a).trans he.ge)]

private theorem gap_zero (n j : ℕ) : gaps n j 0 = tops (n + 1) (j + 1) := by
  ext w
  simp only [gaps, prefixes, mem_filter, IsGap, Nat.add_zero, mem_tops]
  constructor
  · rintro ⟨⟨hw, _, hb⟩, k, hk, hki, _⟩
    rw [show k = Fin.last n from Fin.ext hk] at hki
    exact ⟨hw, le_antisymm (hb _) hki, hb⟩
  · rintro ⟨hw, hl, hb⟩
    exact ⟨⟨hw, by omega, hb⟩, Fin.last n, rfl, hl.ge, fun a ha => ((Fin.le_last a).not_gt ha).elim⟩

private theorem append_gap {p m j : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin (m + 1) → ℕ) :
    Fin.append v u ∈ gaps (p + 1 + m) j (m + 1) ↔
      v ∈ tops (p + 1) (j + 1) ∧ u ∈ plateaus (m + 1) j := by
  let w := Fin.append (m := p + 1) (n := m + 1) v u
  have ht : w (Fin.last (p + 1 + m)) = u (Fin.last m) := by
    rw [← Fin.natAdd_last]
    exact Fin.append_right ..
  have hgap : IsGap (n := p + 1 + m) (j + 1) (m + 1) w ↔
      j + 1 ≤ v (Fin.last p) ∧ ∀ b, u b ≤ j := by
    let k := (Fin.last p).castAdd (m + 1)
    have hk : k.val + (m + 1) = p + 1 + m := by
      change p + (m + 1) = p + 1 + m
      omega
    constructor
    · rintro ⟨a, ha, hv, hu⟩
      have e : a = k := Fin.ext (by omega)
      subst a
      refine ⟨by simpa only [w, k, Fin.append_left] using hv, fun b => ?_⟩
      simpa only [w, Fin.append_right, Nat.lt_succ_iff] using
        hu (b.natAdd (p + 1)) (castAdd_lt_natAdd (Fin.last p) b)
    · rintro ⟨hv, hu⟩
      refine ⟨k, hk, by simpa only [w, k, Fin.append_left] using hv, ?_⟩
      change ∀ a : Fin (p + 1 + (m + 1)), k < a → w a < j + 1
      rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      exact ⟨fun a ha => ((Fin.le_last a).not_gt (show Fin.last p < a from ha)).elim,
        fun b _ => by simpa only [w, Fin.append_right, Nat.lt_succ_iff] using hu b⟩
  have hb : (∀ a : Fin (p + 1 + m + 1), w a ≤ j + 1) ↔
      (∀ a, v a ≤ j + 1) ∧ ∀ b, u b ≤ j + 1 := by
    change (∀ a : Fin (p + 1 + (m + 1)), w a ≤ j + 1) ↔ _
    rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
    simp only [w, Fin.append_left, Fin.append_right]
  change w ∈ gaps (p + 1 + m) j (m + 1) ↔ _
  simp only [gaps, prefixes, mem_filter, hgap, ht, hb, mem_tops, mem_plateaus]
  rw [show w ∈ restrictedSmoothWords (p + 1 + m + 1) ↔ _ from append_mem_restricted v u]
  constructor
  · rintro ⟨⟨⟨hv, hp, hs, _, hj, _⟩, hl, hvb, _⟩, hvi, hu⟩
    have he := le_antisymm (hvb _) hvi
    have h0 := hu 0
    exact ⟨⟨hv, he, hvb⟩, fun b => ⟨hp b, hu b⟩, by omega, hs, le_antisymm (hu _) hl⟩
  · rintro ⟨⟨hv, he, hvb⟩, hu, h0, hs, hl⟩
    have := (hu 0).1
    exact ⟨⟨⟨hv, fun b => (hu b).1, hs, by omega, by omega, by omega⟩, hl.ge, hvb,
      fun b => (hu b).2.trans (Nat.le_succ _)⟩, he.ge, fun b => (hu b).2⟩

private noncomputable abbrev series (i : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n => toLaurent (restrictedSmoothMaxEndCapacityDist n i)

private noncomputable abbrev blocks (j : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun m => T (((j + 1) * m : ℕ) : ℤ) *
    invert (toLaurent (restrictedSmoothPlateauAreaDist m j))

-- A positive gap gives the product of a prefix weight and a twisted area weight.
private theorem sum_positive (p m j : ℕ) :
    (∑ w ∈ gaps (p + 1 + m) j (m + 1), snocWeight (j + 1) w) =
      PowerSeries.coeff (m + 1) (blocks j) * PowerSeries.coeff (p + 1) (series (j + 1)) := by
  let L : LaurentPolynomial ℤ := T (((j + 1) * (m + 1) : ℕ) : ℤ)
  rw [blocks, series, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  change _ = L * invert (toLaurent (areaDist (plateaus (m + 1) j))) *
    toLaurent (capacityDist (tops (p + 1) (j + 1)))
  simp only [capacityDist, areaDist, map_sum, toLaurent_X_pow, invert_T, mul_sum]
  simp only [sum_mul]
  rw [← Finset.sum_product (f := fun x : (Fin (p + 1) → ℕ) × (Fin (m + 1) → ℕ) =>
    L * T (-(wordArea x.2 : ℤ)) * T (wordCapacity x.1 : ℤ))]
  symm
  refine sum_nbij' (fun x => Fin.append (m := p + 1) (n := m + 1) x.1 x.2)
    (fun w => (fun a => w (a.castAdd (m + 1)), fun b => w (b.natAdd (p + 1))))
    (fun x hx => (append_gap x.1 x.2).mpr (mem_product.mp hx)) ?_ ?_
    (fun _ _ => Fin.append_castAdd_natAdd) ?_
  · intro w hw
    apply mem_product.mpr
    apply (append_gap _ _).mp
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨v, u⟩ _
    simp only [Fin.append_left, Fin.append_right]
  · rintro ⟨v, u⟩ hx
    obtain ⟨hv, hu⟩ := mem_product.mp hx
    have he : j + 1 ≤ v (Fin.last p) := (mem_tops.mp hv).2.1.ge
    have hb : ∀ b, u b ≤ j + 1 := fun b =>
      (((mem_plateaus u).mp hu).1 b).2.trans (Nat.le_succ _)
    simp only [snocWeight, capacity_append_snoc v u he hb, Nat.cast_add,
      Nat.cast_sub (area_le_mul u hb), L, ← T_add, Nat.cast_mul]
    congr 1
    ring

private theorem series_zero (i : ℕ) : PowerSeries.coeff 0 (series i) = 0 := by
  simp [series, restrictedSmoothMaxEndCapacityDist, capacityDist, wordsBoundedBy, wordsEndingIn]

private theorem blocks_zero (j : ℕ) : PowerSeries.coeff 0 (blocks j) = 0 := by
  simp [blocks, restrictedSmoothPlateauAreaDist, areaDist, wordsEndingIn]

-- The `1` accounts for the empty gap. The final convolution term has empty prefix and vanishes.
private theorem sum_gaps (n j : ℕ) :
    (∑ m ∈ range (n + 1), ∑ w ∈ gaps n j m, snocWeight (j + 1) w) =
      PowerSeries.coeff (n + 1) ((1 + blocks j) * series (j + 1)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ _ (n + 1)]
  simp only [Nat.sub_self, series_zero, mul_zero, add_zero]
  refine sum_congr rfl fun m hm => ?_
  rw [map_add, PowerSeries.coeff_one]
  cases m with
  | zero =>
    rw [ite_eq_left rfl, blocks_zero, add_zero, one_mul, Nat.sub_zero, gap_zero, sum_tops,
      series, PowerSeries.coeff_mk]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), zero_add]
    have h := mem_range.mp hm
    have hs := sum_positive (n - (m + 1)) m j
    rwa [show n - (m + 1) + 1 + m = n by omega,
      show n - (m + 1) + 1 = n + 1 - (m + 1) by omega] at hs

private theorem series_recurrence (j : ℕ) (hj : 1 ≤ j) :
    series (j + 1) = PowerSeries.X * (series j + (1 + blocks j) * series (j + 1)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [series_zero, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, map_add]
    cases n with
    | zero =>
      have he : tops 1 (j + 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hr, hl, _⟩ := mem_tops.mp hw
        have := ((mem_restrictedSmoothWords_iff w).mp hr).2.1 (Fin.last 0) rfl
        omega
      rw [series_zero, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
        series_zero, mul_zero, add_zero, series, PowerSeries.coeff_mk]
      change toLaurent (capacityDist (tops 1 (j + 1))) = 0
      rw [he, capacityDist, sum_empty, map_zero]
    | succ n =>
      classical
      rw [← sum_gaps, series, PowerSeries.coeff_mk, sum_snoc hj, partition, sum_union,
        sum_tops, sum_biUnion]
      · rw [series, PowerSeries.coeff_mk]
      · intro m _ m' _ hne
        exact disjoint_left.mpr fun _ hm hm' =>
          hne (gap_unique (mem_filter.mp hm).2 (mem_filter.mp hm').2)
      · apply disjoint_left.mpr
        intro w hw h
        obtain ⟨m, _, hm⟩ := mem_biUnion.mp h
        obtain ⟨k, _, hk, _⟩ := (mem_filter.mp hm).2
        exact (Nat.not_succ_le_self j) (hk.trans ((mem_tops.mp hw).2.2 k))

private theorem series_one : series 1 = PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_X]
  match n with
  | 0 => rw [series_zero, ite_eq_right (by decide)]
  | 1 =>
    have he : tops 1 1 = {![1]} := by decide
    rw [series, PowerSeries.coeff_mk, ite_eq_left rfl]
    change toLaurent (capacityDist (tops 1 1)) = 1
    rw [he, capacityDist, sum_singleton, show wordCapacity ![1] = 0 by decide, pow_zero, map_one]
  | n + 2 =>
    have he : tops (n + 2) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hr, _, hb⟩ := mem_tops.mp hw
      obtain ⟨hp, _, hs⟩ := (mem_restrictedSmoothWords_iff w).mp hr
      exact (hs 0 1 rfl).2.2 ⟨le_antisymm (hb _) (hp _), le_antisymm (hb _) (hp _)⟩
    rw [series, PowerSeries.coeff_mk, ite_eq_right (by omega)]
    change toLaurent (capacityDist (tops (n + 2) 1)) = 0
    rw [he, capacityDist, sum_empty, map_zero]

private noncomputable abbrev factor (j : ℕ) :=
  PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X * blocks j) 1

private theorem step (j : ℕ) (hj : 1 ≤ j) :
    series (j + 1) = PowerSeries.X * series j * factor j := by
  let D := 1 - PowerSeries.X - PowerSeries.X * blocks j
  have hD : D * factor j = 1 := PowerSeries.mul_invOfUnit D 1 (by simp [D])
  have he : series (j + 1) * D = PowerSeries.X * series j := by
    calc
      _ = series (j + 1) - PowerSeries.X * ((1 + blocks j) * series (j + 1)) := by
        unfold D
        ring
      _ = _ := by
        rw [sub_eq_iff_eq_add, ← mul_add]
        exact series_recurrence j hj
  rw [← he, mul_assoc, hD, mul_one]

private theorem product_formula (i : ℕ) (hi : 1 ≤ i) :
    series i = PowerSeries.X ^ i * ∏ j ∈ Icc 1 (i - 1), factor j := by
  induction i, hi using Nat.le_induction with
  | base => simp [series_one]
  | succ i hi ih =>
    rw [step i hi, ih, Nat.add_sub_cancel,
      show Icc 1 i = Icc 1 (i - 1 + 1) by rw [Nat.sub_add_cancel hi],
      prod_Icc_succ_top (by omega), Nat.sub_add_cancel hi, pow_succ']
    ring

end RestrictedSmoothMaxEnd

/-- **Generating function for restricted smooth words ending in their largest letter.** For
$i \ge 1$, let $s^*(n, i; q)$ be the capacity distribution of the restricted smooth words of
length $n$ that end in $i$ and all of whose letters are at most $i$. For $j \ge 1$, let
$t^*(m, j; q) = \sum_w q^{w_1 + \cdots + w_m}$, the sum over the words $w = w_1 \cdots w_m$ over
$\{1, \dots, j\}$ with $w_1 = w_m = j$ (there are none for $m = 0$), consecutive letters
differing by at most $1$ and no two adjacent letters equal to $1$, and let
$T^*_j(q^{j+1} x; 1/q) = \sum_{m \ge 0} q^{(j+1)m}\, t^*(m, j; 1/q)\, x^m$. Then, in the ring of
formal power series in $x$ over $\mathbb{Z}[q, q^{-1}]$,
$$
\sum_{n \ge 0} s^*(n, i; q)\, x^n =
x^i \prod_{j=1}^{i-1} \frac{1}{1 - x - x\, T^*_j(q^{j+1} x; 1/q)},
$$
where each denominator has constant term $1$ and so is invertible.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 11 (`integers-2025-A5-lem-11`)
(not read; unverified). -/
public theorem restrictedSmoothMaxEndCapacityDist_genFun (i : ℕ) (hi : 1 ≤ i) :
    PowerSeries.mk (fun n => toLaurent (restrictedSmoothMaxEndCapacityDist n i)) =
      PowerSeries.X ^ i * ∏ j ∈ Finset.Icc 1 (i - 1),
        PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X * PowerSeries.mk fun m =>
          T (((j + 1) * m : ℕ) : ℤ) * invert (toLaurent (restrictedSmoothPlateauAreaDist m j))) 1 :=
  RestrictedSmoothMaxEnd.product_formula i hi

end MetaMathlibExt
