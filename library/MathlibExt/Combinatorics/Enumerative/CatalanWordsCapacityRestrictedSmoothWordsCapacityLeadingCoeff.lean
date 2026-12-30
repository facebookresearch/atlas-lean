/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.CatalanCapacityRecurrence
public import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaDist
public import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity
public import MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist
public import MathlibExt.NumberTheory.TrinomialCoefficient
public import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothWordCount
public import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothCapacityZero
public import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaGenFun
public import
  MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacityCatalanMaxEndCapacityDistGenFun
public import
  MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacityRestrictedSmoothWordsZeroCapacityCount
public import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacitySmoothWordsCapacityNatDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases

/-!
# Maximum-capacity restricted smooth words

`MetaMathlibExt.restrictedSmoothWords_capacity_leadingCoeff` counts the restricted smooth
words of maximum capacity. The proof bounds the sum of water depths and counts the words
that attain the bound.

## Reference

Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 9 (`integers-2025-A5-thm-9`).
-/

namespace MetaMathlibExt

open Finset Polynomial LaurentPolynomial
open scoped BigOperators

namespace RestrictedSmoothMaximum

private abbrev before {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :=
  (univ.filter (· < i)).sup w

private abbrev after {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :=
  (univ.filter (i < ·)).sup w

private abbrev depth {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :=
  min (before w i) (after w i) - w i

private abbrev Valid {n : ℕ} (w : Fin n → ℕ) := w ∈ restrictedSmoothWords n

private theorem le_before {n : ℕ} (w : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    w i ≤ before w j :=
  le_sup (mem_filter.mpr ⟨mem_univ _, h⟩)

private theorem le_after {n : ℕ} (w : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    w j ≤ after w i :=
  le_sup (mem_filter.mpr ⟨mem_univ _, h⟩)

private theorem depth_at_least {n : ℕ} (w : Fin n → ℕ) (i : Fin n) {k : ℕ}
    (hk : 0 < k) :
    k ≤ depth w i ↔ ∃ a b : Fin n, a < i ∧ i < b ∧ w i + k ≤ w a ∧ w i + k ≤ w b := by
  change k ≤ min (before w i) (after w i) - w i ↔ _
  constructor
  · intro h
    have hl : w i + k - 1 < before w i := by omega
    have hr : w i + k - 1 < after w i := by omega
    obtain ⟨a, ha, hva⟩ := Finset.lt_sup_iff.mp hl
    obtain ⟨b, hb, hvb⟩ := Finset.lt_sup_iff.mp hr
    exact ⟨a, b, (mem_filter.mp ha).2, (mem_filter.mp hb).2, by omega, by omega⟩
  · rintro ⟨a, b, hai, hib, ha, hb⟩
    have := ha.trans (le_before w hai)
    have := hb.trans (le_after w hib)
    omega

private theorem adjacent_depth {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {i j : Fin n} (hij : j.val = i.val + 1) :
    depth w i ≤ depth w j + 1 ∧ depth w j ≤ depth w i + 1 := by
  obtain ⟨_, _, hstep⟩ := (mem_restrictedSmoothWords_iff w).mp hw
  obtain ⟨hup, hdown, _⟩ := hstep i j hij
  have hij' : i < j := by change i.val < j.val; omega
  constructor <;> by_contra! h
  · obtain ⟨a, b, ha, hb, hva, hvb⟩ :=
      (depth_at_least w i (k := depth w j + 2) (by omega)).mp (by omega)
    have hbj : j < b := by
      have hb' : i.val < b.val := hb
      change j.val < b.val
      by_contra! h'
      have e : b = j := Fin.ext (by omega)
      rw [e] at hvb
      omega
    have := (depth_at_least w j (k := depth w j + 1) (by omega)).mpr
      ⟨a, b, ha.trans hij', hbj, by omega, by omega⟩
    omega
  · obtain ⟨a, b, ha, hb, hva, hvb⟩ :=
      (depth_at_least w j (k := depth w i + 2) (by omega)).mp (by omega)
    have hai : a < i := by
      have ha' : a.val < j.val := ha
      change a.val < i.val
      by_contra! h'
      have e : a = i := Fin.ext (by omega)
      rw [e] at hva
      omega
    have := (depth_at_least w i (k := depth w i + 1) (by omega)).mpr
      ⟨a, b, hai, hij'.trans hb, by omega, by omega⟩
    omega

/-- The greatest height reached at two different positions in the word. -/
private abbrev waterline {n : ℕ} (w : Fin n → ℕ) :=
  (univ : Finset (Fin n)).sup fun i => min (w i) (after w i)

private theorem le_waterline {n : ℕ} (w : Fin n → ℕ) {a b : Fin n} (hab : a < b) :
    min (w a) (w b) ≤ waterline w :=
  (min_le_min_left _ (le_after w hab)).trans
    (Finset.le_sup (f := fun i => min (w i) (after w i)) (mem_univ a))

private theorem waterline_witness {n : ℕ} {w : Fin n → ℕ} {k : ℕ}
    (hk : 0 < k) (h : k ≤ waterline w) :
    ∃ a b : Fin n, a < b ∧ k ≤ w a ∧ k ≤ w b := by
  obtain ⟨a, _, ha⟩ := Finset.lt_sup_iff.mp (by omega : k - 1 < waterline w)
  obtain ⟨b, hb, hvb⟩ := Finset.lt_sup_iff.mp (by omega : k - 1 < after w a)
  exact ⟨a, b, (mem_filter.mp hb).2, by omega, by omega⟩

private theorem depth_le_waterline_sub {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    depth w i ≤ waterline w - w i := by
  by_contra! h
  obtain ⟨a, b, ha, hb, hva, hvb⟩ :=
    (depth_at_least w i ((by omega))).mp (le_refl _)
  have := le_waterline w (ha.trans hb)
  omega

private theorem depth_zero_of_prefix {n : ℕ} {w : Fin n → ℕ} {i : Fin n}
    (h : before w i ≤ w i) : depth w i = 0 := by
  change min (before w i) (after w i) - w i = 0
  omega

private theorem depth_zero_first {n : ℕ} (w : Fin n → ℕ) {i : Fin n}
    (hi : i.val = 0) : depth w i = 0 := by
  apply depth_zero_of_prefix
  apply Finset.sup_le
  intro j hj
  have hji : j.val < i.val := (mem_filter.mp hj).2
  omega

private theorem depth_zero_last {n : ℕ} (w : Fin n → ℕ) {i : Fin n}
    (hi : i.val + 1 = n) : depth w i = 0 := by
  change min (before w i) (after w i) - w i = 0
  have h : after w i ≤ w i := by
    apply Finset.sup_le
    intro j hj
    have hij : i.val < j.val := (mem_filter.mp hj).2
    have := j.isLt
    omega
  omega

/-- The first visits to heights from two up to the waterline are dry. -/
private abbrev records {n : ℕ} (w : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter fun i => 2 ≤ w i ∧ w i ≤ waterline w ∧ before w i < w i

private theorem before_record {n : ℕ} {w : Fin n → ℕ} {i : Fin n}
    (hi : i ∈ records w) : before w i < w i := (mem_filter.mp hi).2.2.2

private theorem depth_zero_record {n : ℕ} {w : Fin n → ℕ} {i : Fin n}
    (hi : i ∈ records w) : depth w i = 0 :=
  depth_zero_of_prefix (before_record hi).le

private theorem predecessor_record {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {i j : Fin n} (hij : j.val = i.val + 1) (hj : j ∈ records w) :
    w i + 1 = w j ∧ depth w i = 0 := by
  have hij' : i < j := by change i.val < j.val; omega
  have h := (le_before w hij').trans_lt (before_record hj)
  have hstep := ((mem_restrictedSmoothWords_iff w).mp hw).2.2 i j hij
  have he : w i + 1 = w j := by omega
  refine ⟨he, depth_zero_of_prefix (Finset.sup_le fun k hk => ?_)⟩
  have hki := (mem_filter.mp hk).2
  have := (le_before w (hki.trans hij')).trans_lt (before_record hj)
  omega

private theorem records_image {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) :
    (records w).image w = Icc 2 (waterline w) := by
  obtain ⟨_, hfirst, hstep⟩ := (mem_restrictedSmoothWords_iff w).mp hw
  ext k
  simp only [mem_image, mem_Icc, records, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, h, rfl⟩
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hk, hH⟩
    obtain ⟨a, _, _, ha, _⟩ := waterline_witness (by omega : 0 < k) hH
    let s := univ.filter fun i : Fin n => k ≤ w i
    have hs : s.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    let i := s.min' hs
    have hi : k ≤ w i := (mem_filter.mp (s.min'_mem hs)).2
    have hmin (j : Fin n) (hj : j < i) : w j < k := by
      by_contra! h
      exact (not_le_of_gt hj) (s.min'_le j (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hip : 0 < i.val := by
      by_contra! h
      have := hfirst i (by omega)
      omega
    let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hji : j < i := by change i.val - 1 < i.val; omega
    have := hmin j hji
    have := (hstep j i (by change i.val = i.val - 1 + 1; omega)).1
    have he : w i = k := by omega
    refine ⟨i, ⟨by omega, by omega, ?_⟩, he⟩
    rw [he]
    have hb : before w i ≤ k - 1 := Finset.sup_le fun l hl =>
      Nat.le_sub_one_of_lt (hmin l (mem_filter.mp hl).2)
    omega

private theorem records_card {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) :
    (records w).card = waterline w - 1 := by
  have hinj : Set.InjOn w (records w) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h | rfl | h
    · have := (le_before w h).trans_lt (before_record hj)
      omega
    · rfl
    · have := (le_before w h).trans_lt (before_record hi)
      omega
  rw [← card_image_of_injOn hinj, records_image hw, Nat.card_Icc]
  omega

private theorem first_not_record {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {i : Fin n} (hi : i.val = 0) : i ∉ records w := by
  intro h
  have := ((mem_restrictedSmoothWords_iff w).mp hw).2.1 i hi
  have := (mem_filter.mp h).2.1
  omega

private theorem last_not_record {n : ℕ} {w : Fin n → ℕ}
    {i : Fin n} (hi : i.val + 1 = n) : i ∉ records w := by
  intro h
  have hH := (mem_filter.mp h).2.2.1
  have hw := (mem_filter.mp h).2.1
  obtain ⟨a, b, hab, ha, _⟩ := waterline_witness (by omega : 0 < w i) hH
  have hbi : b.val ≤ i.val := by have := b.isLt; omega
  have hai : a < i := by have h' : a.val < b.val := hab; change a.val < i.val; omega
  exact (not_lt_of_ge (ha.trans (le_before w hai))) (before_record h)

private abbrev height {n : ℕ} (w : Fin n → ℕ) := waterline w - 1

private noncomputable def keep {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) :
    Fin (n - height w) ↪o Fin n :=
  ((records w)ᶜ).orderEmbOfFin (by rw [card_compl, Fintype.card_fin, records_card hw])

private theorem keep_range {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) (i : Fin n) :
    (∃ j, keep hw j = i) ↔ i ∉ records w := by
  have hcard : ((records w)ᶜ).card = n - height w := by
    rw [card_compl, Fintype.card_fin, records_card hw]
  change (∃ j, ((records w)ᶜ).orderEmbOfFin hcard j = i) ↔ _
  rw [← mem_compl]
  change i ∈ Set.range (((records w)ᶜ).orderEmbOfFin hcard) ↔ _
  rw [range_orderEmbOfFin]
  rfl

private theorem keep_zero {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    (i : Fin (n - height w)) (hi : i.val = 0) : (keep hw i).val = 0 := by
  let a : Fin n := ⟨0, by have := (keep hw i).isLt; omega⟩
  obtain ⟨j, hj⟩ := (keep_range hw a).mpr (first_not_record hw rfl)
  have h : i ≤ j := by change i.val ≤ j.val; omega
  have hh := (keep hw).monotone h
  rw [hj] at hh
  change (keep hw i).val ≤ 0 at hh
  omega

private theorem keep_last {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    (i : Fin (n - height w)) (hi : i.val + 1 = n - height w) : (keep hw i).val + 1 = n := by
  have hn : 0 < n := Nat.zero_lt_of_lt (keep hw i).isLt
  let a : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨j, hj⟩ := (keep_range hw a).mpr (last_not_record (by change n - 1 + 1 = n; omega))
  have hji : j ≤ i := by
    change j.val ≤ i.val
    have := j.isLt
    omega
  have hl := (keep hw).monotone hji
  rw [hj] at hl
  change n - 1 ≤ (keep hw i).val at hl
  have := (keep hw i).isLt
  omega

private theorem keep_middle_record {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {i j : Fin (n - height w)} (hij : j.val = i.val + 1)
    {k : Fin n} (hik : keep hw i < k) (hkj : k < keep hw j) :
    k ∈ records w := by
  by_contra h
  obtain ⟨a, rfl⟩ := (keep_range hw k).mpr h
  have ha := (keep hw).lt_iff_lt.mp hik
  have hb := (keep hw).lt_iff_lt.mp hkj
  change i.val < a.val at ha
  change a.val < j.val at hb
  omega

private theorem depth_bound {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) (i : Fin n) :
    depth w i ≤ height w := by
  exact (depth_le_waterline_sub w i).trans
    (Nat.sub_le_sub_left (((mem_restrictedSmoothWords_iff w).mp hw).1 i) _)

private theorem keep_step {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {i j : Fin (n - height w)} (hij : j.val = i.val + 1) :
    depth w (keep hw i) ≤ depth w (keep hw j) + 1 ∧
    depth w (keep hw j) ≤ depth w (keep hw i) + 1 ∧
    (0 < height w → ¬ (depth w (keep hw i) = height w ∧ depth w (keep hw j) = height w)) := by
  let a := keep hw i
  let b := keep hw j
  have hab : a.val < b.val := (keep hw).strictMono (by change i.val < j.val; omega)
  have ha (hd : 0 < height w) (he : depth w a = height w) : w a = 1 := by
    have := ((mem_restrictedSmoothWords_iff w).mp hw).1 a
    have hle := depth_le_waterline_sub w a
    change 0 < waterline w - 1 at hd
    change depth w a = waterline w - 1 at he
    omega
  have hb (hd : 0 < height w) (he : depth w b = height w) : w b = 1 := by
    have := ((mem_restrictedSmoothWords_iff w).mp hw).1 b
    have hle := depth_le_waterline_sub w b
    change 0 < waterline w - 1 at hd
    change depth w b = waterline w - 1 at he
    omega
  change depth w a ≤ depth w b + 1 ∧ depth w b ≤ depth w a + 1 ∧ _
  by_cases hcon : b.val = a.val + 1
  · obtain ⟨hl, hr⟩ := adjacent_depth hw hcon
    exact ⟨hl, hr, fun hd ⟨he, hf⟩ =>
      (((mem_restrictedSmoothWords_iff w).mp hw).2.2 a b hcon).2.2 ⟨ha hd he, hb hd hf⟩⟩
  let c : Fin n := ⟨a.val + 1, by have := b.isLt; omega⟩
  let e : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
  have hc : c ∈ records w :=
    keep_middle_record hw hij (by change a.val < a.val + 1; omega)
      (by change a.val + 1 < b.val; omega)
  have he : e ∈ records w :=
    keep_middle_record hw hij (by change a.val < b.val - 1; omega)
      (by change b.val - 1 < b.val; omega)
  have hza : depth w a = 0 := (predecessor_record hw rfl hc).2
  have hzb : depth w b ≤ 1 := by
    have hs := (adjacent_depth hw (i := e) (j := b)
      (by change b.val = b.val - 1 + 1; omega)).2
    rwa [depth_zero_record he, zero_add] at hs
  rw [hza]
  omega

private theorem capacity_eq_sum_keep {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) :
    wordCapacity w = ∑ i, depth w (keep hw i) := by
  have hcard : ((records w)ᶜ).card = n - height w := by
    rw [card_compl, Fintype.card_fin, records_card hw]
  unfold wordCapacity
  change (∑ i, depth w i) = ∑ j, depth w ((((records w)ᶜ).orderEmbOfFin hcard).toEmbedding j)
  rw [← sum_map univ (((records w)ᶜ).orderEmbOfFin hcard).toEmbedding (depth w),
    map_orderEmbOfFin_univ, ← sum_compl_add_sum (records w) (depth w)]
  have hz : (∑ i ∈ records w, depth w i) = 0 :=
    sum_eq_zero fun _ hi => depth_zero_record hi
  rw [hz, add_zero]

/-- The depth sequence after removing the record positions. -/
private noncomputable def compressed {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) (i : ℕ) : ℕ :=
  if hi : i < n - height w then depth w (keep hw ⟨i, hi⟩) else 0

private theorem compressed_apply {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {i : ℕ} (hi : i < n - height w) :
    compressed hw i = depth w (keep hw ⟨i, hi⟩) := dite_eq_left hi

private theorem capacity_eq_sum_compressed {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) :
    wordCapacity w = ∑ i ∈ range (n - height w), compressed hw i := by
  rw [capacity_eq_sum_keep hw, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => (compressed_apply hw i.isLt).symm

private structure Profile (d t : ℕ) (v : ℕ → ℕ) : Prop where
  zero_first : v 0 = 0
  zero_last : v (t - 1) = 0
  bound : ∀ i < t, v i ≤ d
  step : ∀ i, i + 1 < t → v i ≤ v (i + 1) + 1 ∧ v (i + 1) ≤ v i + 1
  noAdjacent : ∀ (i : ℕ), (i + 1 < t) → (0 < d) → ¬ (v i = d ∧ v (i + 1) = d)

private theorem compressed_profile {n : ℕ} {w : Fin n → ℕ} (hw : Valid w) :
    Profile (height w) (n - height w) (compressed hw) := by
  constructor
  · unfold compressed
    split
    · exact depth_zero_first w (keep_zero hw _ rfl)
    · rfl
  · unfold compressed
    split
    · exact depth_zero_last w (keep_last hw _ (by change n - height w - 1 + 1 = _; omega))
    · rfl
  · intro i hi
    rw [compressed_apply hw hi]
    exact depth_bound hw _
  · intro i hi
    rw [compressed_apply hw (by omega : i < n - height w), compressed_apply hw hi]
    exact ⟨(keep_step hw rfl).1, (keep_step hw rfl).2.1⟩
  · intro i hi hd
    rw [compressed_apply hw (by omega : i < n - height w), compressed_apply hw hi]
    exact (keep_step hw rfl).2.2 hd

private theorem Profile.edge {d t : ℕ} {v : ℕ → ℕ} (h : Profile d t v) :
    ∀ i < t, v i ≤ i ∧ v i ≤ t - 1 - i := by
  have hl (i : ℕ) (hi : i < t) : v i ≤ i := by
    induction i with
    | zero => simp [h.zero_first]
    | succ i ih =>
      have hs := (h.step i hi).2
      have := ih (by omega)
      omega
  have hr (k : ℕ) (hk : k < t) : v (t - 1 - k) ≤ k := by
    induction k with
    | zero => simpa using h.zero_last.le
    | succ k ih =>
      have hs := (h.step (t - 1 - (k + 1)) (by omega)).1
      have he : t - 1 - (k + 1) + 1 = t - 1 - k := by omega
      rw [he] at hs
      have := ih (by omega)
      omega
  intro i hi
  exact ⟨hl i hi, by
    have := hr (t - 1 - i) (by omega)
    rwa [show t - 1 - (t - 1 - i) = i by omega] at this⟩

private theorem sum_reverse_ramp (d : ℕ) :
    (∑ i ∈ range d, (d - 1 - i)) = ∑ i ∈ range d, i := by
  exact sum_range_reflect (fun i : ℕ => i) d

private theorem sum_ramp_twice (d : ℕ) :
    (∑ i ∈ range d, i) + (∑ i ∈ range d, (d - 1 - i)) = d * (d - 1) := by
  rw [sum_reverse_ramp, ← Nat.mul_two]
  exact sum_range_id_mul_two d

private def score (d L : ℕ) : ℕ :=
  d * (d - 1) + (L / 2) * (2 * d - 1) + L % 2 * d

private theorem score_formula {d L : ℕ} (hd : 0 < d) :
    score d L = (d - 1) * (d + L) + (L + 1) / 2 := by
  have h := Nat.div_add_mod L 2
  have he : (L + 1) / 2 = L / 2 + L % 2 := by omega
  rw [score, he, show 2 * d - 1 = 2 * (d - 1) + 1 by omega]
  have hd' : d = (d - 1) + 1 := by omega
  nlinarith only [congrArg (fun k : ℕ => (d - 1) * k) h,
    congrArg (fun k : ℕ => L % 2 * k) hd']

private theorem sum_pairs (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (2 * k), f i) = ∑ j ∈ range k, (f (2 * j) + f (2 * j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    omega

private theorem pointwise_of_sum_eq {N : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i < N, f i ≤ g i) (he : ∑ i ∈ range N, f i = ∑ i ∈ range N, g i) :
    ∀ i < N, f i = g i := by
  intro i hi
  by_contra hne
  have hle : ∀ j ∈ range N, f j ≤ g j := fun j hj => h j (mem_range.mp hj)
  have := sum_lt_sum hle ⟨i, mem_range.mpr hi, lt_of_le_of_ne (h i hi) hne⟩
  omega

/-- Equality in the ramp bounds, the bound on each core pair, and the final singleton bound. -/
private def Filled (d L : ℕ) (v : ℕ → ℕ) : Prop :=
  (∀ i < d, v i = i) ∧
  (∀ i < d, v (d + L + i) = d - 1 - i) ∧
  (∀ j < L / 2, v (d + 2 * j) + v (d + 2 * j + 1) = 2 * d - 1) ∧
  (L % 2 = 1 → v (d + 2 * (L / 2)) = d)

private theorem sum_profile {d L : ℕ} {v : ℕ → ℕ} (hd : 0 < d)
    (h : Profile d (2 * d + L) v) :
    (∑ i ∈ range (2 * d + L), v i) ≤ score d L ∧
      ((∑ i ∈ range (2 * d + L), v i) = score d L ↔ Filled d L v) := by
  let left := ∑ i ∈ range d, v i
  let right := ∑ i ∈ range d, v (d + L + i)
  let pairs := ∑ j ∈ range (L / 2), (v (d + 2 * j) + v (d + 2 * j + 1))
  let extra := if L % 2 = 1 then v (d + 2 * (L / 2)) else 0
  have hsplit : (∑ i ∈ range (2 * d + L), v i) = left + (pairs + extra) + right := by
    rw [show 2 * d + L = d + L + d by omega, sum_range_add, sum_range_add]
    congr 2
    change (∑ i ∈ range L, v (d + i)) = pairs + extra
    have hpair := sum_pairs (fun i => v (d + i)) (L / 2)
    simp only [pairs, Nat.add_assoc] at hpair ⊢
    by_cases ho : L % 2 = 1
    · have hL : L = 2 * (L / 2) + 1 := by omega
      conv_lhs => rw [hL, sum_range_succ]
      rw [hpair]
      simp only [extra, ho, ite_true]
    · have hL : L = 2 * (L / 2) := by omega
      conv_lhs => rw [hL]
      rw [hpair]
      simp only [extra, ho, ite_false, add_zero]
  have hleft (i : ℕ) (hi : i < d) : v i ≤ i := (h.edge i (by omega)).1
  have hright (i : ℕ) (hi : i < d) : v (d + L + i) ≤ d - 1 - i := by
    have := (h.edge (d + L + i) (by omega)).2
    omega
  have hpair (j : ℕ) (hj : j < L / 2) :
      v (d + 2 * j) + v (d + 2 * j + 1) ≤ 2 * d - 1 := by
    have hh : d + 2 * j + 1 < 2 * d + L := by omega
    have := h.bound (d + 2 * j) (by omega)
    have := h.bound _ hh
    have := h.noAdjacent _ hh hd
    omega
  have hextra : extra ≤ L % 2 * d := by
    by_cases ho : L % 2 = 1
    · simpa only [extra, ho, ite_true, one_mul] using h.bound (d + 2 * (L / 2)) (by omega)
    · have he : L % 2 = 0 := by omega
      simp [extra, he]
  have hl : left ≤ ∑ i ∈ range d, i :=
    sum_le_sum fun i hi => hleft i (mem_range.mp hi)
  have hr : right ≤ ∑ i ∈ range d, (d - 1 - i) :=
    sum_le_sum fun i hi => hright i (mem_range.mp hi)
  have hp : pairs ≤ (L / 2) * (2 * d - 1) := by
    simpa using sum_le_sum (g := fun _ => 2 * d - 1) fun j hj => hpair j (mem_range.mp hj)
  have hs := sum_ramp_twice d
  rw [hsplit, score]
  refine ⟨by omega, ⟨fun he => ?_, fun ⟨hl', hr', hp', hx'⟩ => ?_⟩⟩
  · have el : left = ∑ i ∈ range d, i := by omega
    have er : right = ∑ i ∈ range d, (d - 1 - i) := by omega
    have ep : pairs = ∑ _ ∈ range (L / 2), (2 * d - 1) := by
      simpa using (show pairs = (L / 2) * (2 * d - 1) by omega)
    refine ⟨pointwise_of_sum_eq hleft el, pointwise_of_sum_eq hright er,
      pointwise_of_sum_eq hpair ep, fun ho => ?_⟩
    have ee : extra = L % 2 * d := by omega
    simpa only [extra, ho, ite_true, one_mul] using ee
  · have el : left = ∑ i ∈ range d, i := sum_congr rfl fun i hi => hl' i (mem_range.mp hi)
    have er : right = ∑ i ∈ range d, (d - 1 - i) :=
      sum_congr rfl fun i hi => hr' i (mem_range.mp hi)
    have ep : pairs = (L / 2) * (2 * d - 1) := by
      simpa using (sum_congr rfl fun i hi => hp' i (mem_range.mp hi))
    have ee : extra = L % 2 * d := by
      by_cases ho : L % 2 = 1
      · simp [extra, ho, hx' ho]
      · have : L % 2 = 0 := by omega
        simp [extra, this]
    omega

/-- In each pair, the larger depth comes first precisely before the cut at `b`. -/
private def core (d b i : ℕ) : ℕ :=
  if (i / 2 < b ∧ i % 2 = 0) ∨ (b ≤ i / 2 ∧ i % 2 = 1) then d else d - 1

private theorem core_even (d b j : ℕ) :
    core d b (2 * j) = if j < b then d else d - 1 := by
  unfold core
  have hd : 2 * j / 2 = j := by omega
  have hm : 2 * j % 2 = 0 := by omega
  simp [hd, hm]

private theorem core_odd (d b j : ℕ) :
    core d b (2 * j + 1) = if j < b then d - 1 else d := by
  unfold core
  have hd : (2 * j + 1) / 2 = j := by omega
  have hm : (2 * j + 1) % 2 = 1 := by omega
  by_cases h : j < b
  · simp [hd, hm, h, Nat.not_le_of_lt h]
  · simp [hd, hm, h, Nat.le_of_not_gt h]

/-- Number of pairs in the core, with an unpaired last position treated as a pair. -/
private def pairCount (L : ℕ) : ℕ := (L + 1) / 2

private def Allowed (L b : ℕ) : Prop :=
  b ≤ pairCount L ∧ (L % 2 = 1 → b = pairCount L)

private def valley (d L b i : ℕ) : ℕ :=
  if i < d then i else if i < d + L then core d b (i - d) else 2 * d + L - 1 - i

private theorem filled_core {d L : ℕ} {v : ℕ → ℕ} (hd : 0 < d)
    (h : Profile d (2 * d + L) v) (hf : Filled d L v) :
    ∃ b, Allowed L b ∧ ∀ i < 2 * d + L, v i = valley d L b i := by
  have hpair (j : ℕ) (hj : j < L / 2) :
      (v (d + 2 * j) = d ∧ v (d + 2 * j + 1) = d - 1) ∨
      (v (d + 2 * j) = d - 1 ∧ v (d + 2 * j + 1) = d) := by
    have ha := hf.2.2.1 j hj
    have hb := h.bound (d + 2 * j) (by omega)
    have hc := h.bound (d + 2 * j + 1) (by omega)
    omega
  let P (j : ℕ) := pairCount L ≤ j ∨ v (d + 2 * j) ≠ d
  have hp : ∃ j, P j := ⟨pairCount L, Or.inl le_rfl⟩
  let b := Nat.find hp
  have hbk : b ≤ pairCount L := Nat.find_min' hp (Or.inl le_rfl)
  have hbefore (j : ℕ) (hj : j < b) : v (d + 2 * j) = d := by
    by_contra he
    exact (Nat.find_min hp hj) (Or.inr he)
  have hafter (j : ℕ) (hbj : b ≤ j) (hj : j < pairCount L) : v (d + 2 * j) ≠ d := by
    induction j with
    | zero =>
      have he : b = 0 := by omega
      rcases Nat.find_spec hp with hk | hne
      · change pairCount L ≤ b at hk
        omega
      · simpa only [← he] using hne
    | succ j ih =>
      by_cases he : b = j + 1
      · rcases Nat.find_spec hp with hk | hne
        · change pairCount L ≤ b at hk
          omega
        · simpa only [← he] using hne
      · have hn := ih (by omega) (by omega)
        have hj' : j < L / 2 := by unfold pairCount at hj; omega
        have hr := ((hpair j hj').resolve_left fun hs => hn hs.1).2
        have hs := h.noAdjacent (d + 2 * j + 1) (by unfold pairCount at hj; omega) hd
        intro he'
        exact hs ⟨hr, by convert he' using 2⟩
  have hbOdd (hL : L % 2 = 1) : b = pairCount L := by
    by_contra hne
    have hk : pairCount L = L / 2 + 1 := by unfold pairCount; omega
    have := hafter (L / 2) (by omega) (by omega)
    exact this (hf.2.2.2 hL)
  refine ⟨b, ⟨hbk, hbOdd⟩, fun i hi => ?_⟩
  by_cases hl : i < d
  · simpa only [valley, hl, ite_true] using hf.1 i hl
  by_cases hr : i < d + L
  · rw [valley, ite_eq_right hl, ite_eq_left hr]
    let j := (i - d) / 2
    have hj : j < pairCount L := by unfold j pairCount; omega
    by_cases he : (i - d) % 2 = 0
    · have ei : i = d + 2 * j := by unfold j; omega
      have ec : i - d = 2 * j := by omega
      rw [ec, core_even, ei]
      by_cases hb : j < b
      · simpa [hb] using hbefore j hb
      · have hl' : j < L / 2 := by
          by_contra! hh
          have ho : L % 2 = 1 := by unfold pairCount at hj; omega
          have := hbOdd ho
          omega
        have hp' := (hpair j hl').resolve_left fun hs => hafter j (by omega) hj hs.1
        simpa [hb] using hp'.1
    · have hl' : j < L / 2 := by unfold j; omega
      have ei : i = d + 2 * j + 1 := by unfold j; omega
      have ec : i - d = 2 * j + 1 := by omega
      rw [ec, core_odd, ei]
      by_cases hb : j < b
      · have hp' := (hpair j hl').resolve_right fun hs => by
          have := hbefore j hb
          omega
        simpa [hb] using hp'.2
      · have hp' := (hpair j hl').resolve_left fun hs => hafter j (by omega) hj hs.1
        simpa [hb] using hp'.2
  · rw [valley, ite_eq_right hl, ite_eq_right hr]
    have he : d + L + (i - (d + L)) = i := by omega
    have hv := hf.2.1 (i - (d + L)) (by omega)
    rw [he] at hv
    rw [hv]
    omega

private theorem valley_bound (d L b i : ℕ) : valley d L b i ≤ d := by
  unfold valley core
  split
  · omega
  · split
    · split <;> omega
    · omega

private theorem valley_positive {d L b i : ℕ} (hd : 2 ≤ d) (hi : 0 < i)
    (ht : i + 1 < 2 * d + L) : 0 < valley d L b i := by
  unfold valley core
  split
  · omega
  · split
    · split <;> omega
    · omega

private theorem valley_profile {d L b : ℕ} (hd : 0 < d) (hL : 0 < L) :
    Profile d (2 * d + L) (valley d L b) := by
  constructor
  · simp [valley, hd]
  · have h₁ : ¬2 * d + L - 1 < d := by omega
    have h₂ : ¬2 * d + L - 1 < d + L := by omega
    simp [valley, h₁, h₂]
  · exact fun i _ => valley_bound d L b i
  · intro i hi
    unfold valley core
    split <;> split
    all_goals
      (repeat' split) <;> omega
  · intro i hi _ he
    have ha : d ≤ i ∧ i < d + L := by
      have hv := he.1
      unfold valley at hv
      split at hv
      · omega
      · split at hv <;> omega
    have hb : d ≤ i + 1 ∧ i + 1 < d + L := by
      have hv := he.2
      unfold valley at hv
      split at hv
      · omega
      · split at hv <;> omega
    have ea : valley d L b i = core d b (i - d) := by
      simp [valley, Nat.not_lt_of_ge ha.1, ha.2]
    have eb : valley d L b (i + 1) = core d b (i + 1 - d) := by
      simp [valley, Nat.not_lt_of_ge hb.1, hb.2]
    rw [ea, core] at he
    have he' := he.2
    rw [eb, core] at he'
    split at he <;> split at he' <;> omega

private theorem valley_filled {d L b : ℕ} (hd : 0 < d) (hb : Allowed L b) :
    Filled d L (valley d L b) := by
  refine ⟨fun i hi => by simp [valley, hi], fun i hi => ?_, fun j hj => ?_, fun ho => ?_⟩
  · have h₁ : ¬d + L + i < d := by omega
    have h₂ : ¬d + L + i < d + L := by omega
    simp only [valley, h₁, h₂, ite_false]
    omega
  · have h₁ : ¬d + 2 * j < d := by omega
    have h₂ : ¬d + 2 * j + 1 < d := by omega
    have h₃ : d + 2 * j < d + L := by omega
    have h₄ : d + 2 * j + 1 < d + L := by omega
    simp only [valley, h₁, h₂, h₃, h₄, ite_true, ite_false,
      show d + 2 * j - d = 2 * j by omega, show d + 2 * j + 1 - d = 2 * j + 1 by omega,
      core_even, core_odd]
    split <;> omega
  · have h₁ : ¬d + 2 * (L / 2) < d := by omega
    have h₂ : d + 2 * (L / 2) < d + L := by omega
    have h₃ : L / 2 < b := by have := hb.2 ho; unfold pairCount at this; omega
    simp [valley, h₁, h₂, core_even, h₃]

-- Each record has a dry predecessor. If all retained interior positions are wet,
-- that predecessor must be a record or the first position.
private theorem prefix_records {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {d : ℕ} (hd : 2 ≤ d) (he : height w = d)
    (hpos : ∀ i, 0 < i → i + 1 < n - height w → 0 < compressed hw i) :
    (∀ i : Fin n, i ∈ records w ↔ 0 < i.val ∧ i.val ≤ d) ∧
      ∀ i : Fin n, i.val ≤ d → w i = i.val + 1 := by
  have hH : waterline w = d + 1 := by change waterline w - 1 = d at he; omega
  obtain ⟨_, hfirst, _⟩ := (mem_restrictedSmoothWords_iff w).mp hw
  have hprev {i j : Fin n} (hij : j.val = i.val + 1) (hj : j ∈ records w)
      (hi : 0 < i.val) : i ∈ records w := by
    by_contra hn
    obtain ⟨a, ha⟩ := (keep_range hw i).mpr hn
    have hap : 0 < a.val := by
      by_contra! haz
      have := keep_zero hw a (by omega)
      omega
    have han : a.val + 1 < n - height w := by
      by_contra! haz
      have hlast := keep_last hw a (by have := a.isLt; omega)
      rw [ha] at hlast
      have := j.isLt
      omega
    have hz := (predecessor_record hw hij hj).2
    have hp := hpos a.val hap han
    rw [compressed_apply hw a.isLt, ha, hz] at hp
    omega
  have hind (k : ℕ) (hk : k < n) :
      (⟨k, hk⟩ : Fin n) ∈ records w →
      (∀ j : Fin n, 0 < j.val → j.val ≤ k → j ∈ records w) ∧ w ⟨k, hk⟩ = k + 1 := by
    induction k with
    | zero =>
      intro hr
      exact (first_not_record hw rfl hr).elim
    | succ k ih =>
      intro hr
      let j : Fin n := ⟨k, by omega⟩
      have hv := (predecessor_record hw (i := j) rfl hr).1
      change w j + 1 = w ⟨k + 1, hk⟩ at hv
      by_cases h : k = 0
      · have hv' := hfirst j h
        refine ⟨fun i hip hii => ?_, by rw [← hv, hv']; omega⟩
        have e : i = ⟨k + 1, hk⟩ := Fin.ext (by change i.val = k + 1; omega)
        rw [e]
        exact hr
      · obtain ⟨hmem, hv'⟩ := ih j.isLt (hprev (i := j) rfl hr (by change 0 < k; omega))
        refine ⟨fun i hip hii => ?_, by rw [← hv, hv']⟩
        by_cases hle : i.val ≤ k
        · exact hmem i hip hle
        · have e : i = ⟨k + 1, hk⟩ := Fin.ext (by change i.val = k + 1; omega)
          rw [e]
          exact hr
  have hmem : d + 1 ∈ (records w).image w := by
    rw [records_image hw, mem_Icc, hH]
    omega
  obtain ⟨a, ha, hva⟩ := mem_image.mp hmem
  obtain ⟨hpa, hwa⟩ := hind a.val a.isLt ha
  change w a = a.val + 1 at hwa
  have ea : a.val = d := by omega
  have hforward (i : Fin n) (hi : i ∈ records w) : i.val ≤ d := by
    have hv := (hind i.val i.isLt hi).2
    change w i = i.val + 1 at hv
    have hu := (mem_filter.mp hi).2.2.1
    omega
  refine ⟨fun i => ⟨fun hi => ⟨?_, hforward i hi⟩, fun ⟨hip, hi⟩ => hpa i hip (by omega)⟩,
    fun i hi => ?_⟩
  · by_contra! hiz
    exact first_not_record hw (by omega) hi
  · by_cases hiz : i.val = 0
    · rw [hfirst i hiz, hiz]
    · exact (hind i.val i.isLt (hpa i (by omega) (by omega))).2

private theorem keep_after_prefix {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {d : ℕ} (he : height w = d) (hn : d < n)
    (hr : ∀ i : Fin n, i ∈ records w ↔ 0 < i.val ∧ i.val ≤ d)
    (i : Fin (n - height w)) (hi : 0 < i.val) : (keep hw i).val = d + i.val := by
  let f (i : Fin (n - height w)) : Fin n :=
    ⟨if i.val = 0 then 0 else d + i.val, by split <;> have := i.isLt <;> omega⟩
  have hf (i : Fin (n - height w)) : f i ∈ (records w)ᶜ := by
    rw [mem_compl, hr]
    change ¬(0 < (if i.val = 0 then 0 else d + i.val) ∧
      (if i.val = 0 then 0 else d + i.val) ≤ d)
    split <;> omega
  have hm : StrictMono f := by
    intro a b hab
    have hlt : a.val < b.val := hab
    change (if a.val = 0 then 0 else d + a.val) < (if b.val = 0 then 0 else d + b.val)
    split <;> split <;> omega
  have heq : f = keep hw := orderEmbOfFin_unique _ hf hm
  rw [← heq]
  change (if i.val = 0 then 0 else d + i.val) = _
  simp [Nat.ne_of_gt hi]

private def bowl {n : ℕ} (d L b : ℕ) (i : Fin n) : ℕ :=
  if i.val < d then i.val + 1 else d + 1 - valley d L b (i.val - d)

private theorem bowl_height_bound {n : ℕ} (d L b : ℕ) (i : Fin n) :
    bowl d L b i ≤ d + 1 := by
  unfold bowl
  split <;> omega

private theorem bowl_peak {n d L b : ℕ} (hd : 0 < d) {i : Fin n} (hi : i.val = d) :
    bowl d L b i = d + 1 := by simp [bowl, hi, valley, hd]

private theorem bowl_last {n d L b : ℕ} (hd : 0 < d) (hn : n = 3 * d + L)
    {i : Fin n} (hi : i.val + 1 = n) : bowl d L b i = d + 1 := by
  have he : i.val - d = 2 * d + L - 1 := by omega
  have h₁ : ¬i.val < d := by omega
  have h₂ : ¬2 * d + L - 1 < d := by omega
  have h₃ : ¬2 * d + L - 1 < d + L := by omega
  simp [bowl, valley, h₁, he, h₂, h₃]

private theorem bowl_valid {n d L b : ℕ} (hd : 2 ≤ d) (hL : 0 < L)
    (hn : n = 3 * d + L) : Valid (bowl (n := n) d L b) := by
  have hv := valley_profile (b := b) (by omega : 0 < d) hL
  apply (mem_restrictedSmoothWords_iff _).mpr
  refine ⟨fun i => ?_, fun i hi => by simp [bowl, hi, show 0 < d by omega],
    fun i j hij => ?_⟩
  · have := valley_bound d L b (i.val - d)
    unfold bowl
    split <;> omega
  · by_cases hleft : j.val < d
    · have hleft' : i.val < d := by omega
      simp only [bowl, hleft, hleft', ite_true]
      omega
    by_cases hmid : i.val < d
    · have hj : j.val = d := by omega
      rw [bowl_peak (by omega) hj, bowl, ite_eq_left hmid]
      omega
    · have he : j.val - d = i.val - d + 1 := by omega
      have hs := hv.step (i.val - d) (by have := j.isLt; omega)
      have ha := hv.bound (i.val - d) (by have := i.isLt; omega)
      have hb := hv.bound (j.val - d) (by have := j.isLt; omega)
      have hc := hv.noAdjacent (i.val - d) (by have := j.isLt; omega) (by omega)
      simp only [bowl, hleft, hmid, ite_false]
      rw [← he] at hs hc
      omega

private theorem bowl_waterline {n d L b : ℕ} (hd : 0 < d) (hL : 0 < L)
    (hn : n = 3 * d + L) : waterline (bowl (n := n) d L b) = d + 1 := by
  let a : Fin n := ⟨d, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have haz : a < z := by change d < n - 1; omega
  have hl := le_waterline (bowl d L b) haz
  rw [bowl_peak hd rfl, bowl_last hd hn (i := z) (by change n - 1 + 1 = _; omega),
    min_self] at hl
  exact le_antisymm (Finset.sup_le fun i _ =>
    (min_le_left _ _).trans (bowl_height_bound d L b i)) hl

private theorem bowl_capacity {n d L b : ℕ} (hd : 2 ≤ d) (hL : 0 < L) (hb : Allowed L b)
    (hn : n = 3 * d + L) : wordCapacity (bowl (n := n) d L b) = score d L := by
  let w := bowl (n := n) d L b
  let a : Fin n := ⟨d, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have ha : w a = d + 1 := bowl_peak (by omega) rfl
  have hz : w z = d + 1 := bowl_last (by omega) hn (by change n - 1 + 1 = n; omega)
  have hwater : waterline w = d + 1 := bowl_waterline (by omega) hL hn
  have hcap (i : Fin n) : depth w i =
      if i.val < d then 0 else valley d L b (i.val - d) := by
    by_cases hi : i.val ≤ d
    · have hw (j : Fin n) (hj : j.val ≤ d) : w j = j.val + 1 := by
        by_cases hj' : j.val < d
        · exact ite_eq_left hj'
        · change bowl d L b j = j.val + 1
          rw [bowl_peak (by omega) (by omega : j.val = d), show j.val = d by omega]
      have hpre : before w i ≤ w i := Finset.sup_le fun j hj => by
        have hs : j.val < i.val := (mem_filter.mp hj).2
        rw [hw j (by omega), hw i hi]
        omega
      rw [depth_zero_of_prefix hpre]
      split
      · rfl
      · have he : i.val - d = 0 := by omega
        simp [valley, he, show 0 < d by omega]
    · have hiv : ¬i.val < d := by omega
      rw [ite_eq_right hiv]
      have hw : w i = d + 1 - valley d L b (i.val - d) := ite_eq_right hiv
      have hb := valley_bound d L b (i.val - d)
      have hu := depth_le_waterline_sub w i
      rw [hwater, hw] at hu
      have hl : valley d L b (i.val - d) ≤ depth w i := by
        by_cases hpos : 0 < valley d L b (i.val - d)
        · have hne : i.val + 1 < n := by
            by_contra! hh
            have he : i = z := Fin.ext (by have := i.isLt; change i.val = n - 1; omega)
            rw [he] at hpos
            rw [he, hz] at hw
            omega
          apply (depth_at_least w i hpos).mpr
          exact ⟨a, z, by change d < i.val; omega, by change i.val < n - 1; omega,
            by omega, by omega⟩
        · omega
      omega
  change (∑ i, depth w i) = _
  simp_rw [hcap]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < d then 0 else valley d L b (i - d)) n]
  have hsplit : n = d + (2 * d + L) := by omega
  rw [hsplit, sum_range_add]
  have h0 : (∑ i ∈ range d, if i < d then 0 else valley d L b (i - d)) = 0 :=
    sum_eq_zero fun i hi => ite_eq_left (mem_range.mp hi)
  rw [h0, zero_add]
  calc
    _ = ∑ i ∈ range (2 * d + L), valley d L b i := sum_congr rfl fun i _ => by
      simp [Nat.not_lt_of_ge (Nat.le_add_right d i)]
    _ = score d L := (sum_profile (by omega) (valley_profile (by omega) hL)).2.mpr
      (valley_filled (by omega) hb)

private theorem recover_bowl {n : ℕ} {w : Fin n → ℕ} (hw : Valid w)
    {d L b : ℕ} (hd : 2 ≤ d) (hL : 0 < L) (hn : n = 3 * d + L) (he : height w = d)
    (hf : ∀ i < 2 * d + L, compressed hw i = valley d L b i) :
    w = bowl d L b := by
  have hH : waterline w = d + 1 := by
    change waterline w - 1 = d at he
    omega
  have hp (i : ℕ) (hi : 0 < i) (hj : i + 1 < n - height w) : 0 < compressed hw i := by
    rw [hf i (by omega)]
    exact valley_positive hd hi (by omega)
  obtain ⟨hr, hpre⟩ := prefix_records hw hd he hp
  have hdepth (i : Fin n) (hi : d < i.val) :
      depth w i = valley d L b (i.val - d) := by
    let j : Fin (n - height w) := ⟨i.val - d, by have := i.isLt; omega⟩
    have hj : keep hw j = i := by
      apply Fin.ext
      rw [keep_after_prefix hw he (by omega) hr j (by change 0 < i.val - d; omega)]
      change d + (i.val - d) = i.val
      omega
    have hv := hf j.val (by have := j.isLt; omega)
    rwa [compressed_apply hw j.isLt, hj] at hv
  let a : Fin n := ⟨d, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have hsmall (i : Fin n) (hi : d < i.val) (hj : i.val + 1 < n) : w i ≤ d := by
    have hp' := valley_positive (b := b) (L := L) hd (i := i.val - d) (by omega) (by omega)
    rw [← hdepth i hi] at hp'
    have hh := depth_le_waterline_sub w i
    rw [hH] at hh
    omega
  have hza : d + 1 ≤ w z := by
    obtain ⟨i, j, hij, hi, hj⟩ :=
      waterline_witness (w := w) (k := d + 1) (by omega) hH.ge
    have hij' : i.val < j.val := hij
    have hival := i.isLt
    have hjval := j.isLt
    have hb : d < j.val := by
      by_contra! hh
      have hw' := hpre i (by omega)
      omega
    have e : j = z := Fin.ext (by
      change j.val = n - 1
      by_contra hne
      have := hsmall j hb (by omega)
      omega)
    rwa [e] at hj
  have hze : w z = d + 1 := by
    let y : Fin n := ⟨n - 2, by omega⟩
    have hs := hsmall y (by change d < n - 2; omega) (by change n - 2 + 1 < n; omega)
    have hstep := (((mem_restrictedSmoothWords_iff w).mp hw).2.2 y z
      (by change n - 1 = n - 2 + 1; omega)).1
    omega
  funext i
  by_cases hi : i.val < d
  · rw [bowl, ite_eq_left hi]
    exact hpre i (by omega)
  by_cases ha : i.val = d
  · rw [bowl_peak (by omega) ha, hpre i (by omega), ha]
  by_cases hzi : i.val + 1 = n
  · have e : i = z := Fin.ext (by change i.val = n - 1; omega)
    rw [bowl_last (by omega) hn hzi, e, hze]
  have hiz : i.val + 1 < n := by have := i.isLt; omega
  have hwi := hsmall i (by omega) hiz
  have hleft : d + 1 ≤ before w i := by
    rw [← hpre a (le_refl d)]
    exact le_before w (by change d < i.val; omega)
  have hright : d + 1 ≤ after w i := hze ▸ le_after w (by change i.val < n - 1; omega)
  have hl : d + 1 - w i ≤ depth w i := by
    change d + 1 - w i ≤ min (before w i) (after w i) - w i
    omega
  have hu := depth_le_waterline_sub w i
  rw [hH] at hu
  have hv := hdepth i (by omega)
  rw [bowl, ite_eq_right hi]
  omega

private theorem bowl_injective {n d L b b' : ℕ} (hd : 0 < d) (hn : n = 3 * d + L)
    (hb : Allowed L b) (hb' : Allowed L b')
    (he : bowl (n := n) d L b = bowl d L b') : b = b' := by
  suffices h : ∀ x y, Allowed L x → Allowed L y → x < y →
      bowl (n := n) d L x ≠ bowl d L y by
    rcases lt_trichotomy b b' with hlt | heq | hgt
    · exact (h b b' hb hb' hlt he).elim
    · exact heq
    · exact (h b' b hb' hb hgt he.symm).elim
  intro x y _ hy hxy ee
  have hx : x < pairCount L := hxy.trans_le hy.1
  have hL : 2 * x < L := by unfold pairCount at hx; omega
  let i : Fin n := ⟨2 * d + 2 * x, by omega⟩
  have h := congrFun ee i
  have e₁ : ¬i.val < d := by change ¬2 * d + 2 * x < d; omega
  have e₂ : i.val - d = d + 2 * x := by change 2 * d + 2 * x - d = _; omega
  have e₃ : ¬d + 2 * x < d := by omega
  have e₄ : d + 2 * x < d + L := by omega
  simp only [bowl, valley, e₁, e₂, e₃, e₄, ite_false, ite_true,
    Nat.add_sub_cancel_left, core_even, lt_irrefl, hxy] at h
  omega

private theorem tent_bound {d t : ℕ} {v : ℕ → ℕ} (hv : Profile d t v)
    {k r : ℕ} (hr : r ≤ 1) (ht : t ≤ 2 * k + r) :
    (∑ i ∈ range t, v i) ≤ k * (k - 1) + r * k := by
  let g (i : ℕ) := if i < k then i else if i < k + r then k else 2 * k + r - 1 - i
  have hle : (∑ i ∈ range t, v i) ≤ ∑ i ∈ range t, g i := by
    apply sum_le_sum
    intro i hi
    have h := hv.edge i (mem_range.mp hi)
    change v i ≤ if i < k then i else if i < k + r then k else 2 * k + r - 1 - i
    split
    · exact h.1
    · split <;> omega
  have hsum : (∑ i ∈ range (2 * k + r), g i) = k * (k - 1) + r * k := by
    have he : 2 * k + r = k + r + k := by omega
    conv_lhs => rw [he, sum_range_add, sum_range_add]
    have h₁ : (∑ i ∈ range k, g i) = ∑ i ∈ range k, i :=
      sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    have h₂ : (∑ i ∈ range r, g (k + i)) = r * k := by
      calc
        _ = ∑ _ ∈ range r, k := sum_congr rfl fun i hi => by
          have := mem_range.mp hi
          simp [g, show ¬k + i < k by omega, show k + i < k + r by omega]
        _ = _ := by simp
    have h₃ : (∑ i ∈ range k, g (k + r + i)) = ∑ i ∈ range k, (k - 1 - i) :=
      sum_congr rfl fun i _ => by
        simp only [g, show ¬k + r + i < k by omega, show ¬k + r + i < k + r by omega, ite_false]
        omega
    rw [h₁, h₂, h₃, add_right_comm, sum_ramp_twice]
  exact hle.trans ((sum_le_sum_of_subset (range_mono ht)).trans_eq hsum)

-- With no room for a core, the two end ramps give a strict bound compared with height
-- `(n - 1) / 3`, which still leaves one to three positions in its core.
private theorem beyond_core {n d : ℕ} {v : ℕ → ℕ} (hn : 7 ≤ n)
    (hd : n ≤ 3 * d) (hv : Profile d (n - d) v) :
    let q := (n - 1) / 3
    (∑ i ∈ range (n - d), v i) < score q (n - 3 * q) := by
  let q := (n - 1) / 3
  have hq : 2 ≤ q := by unfold q; omega
  have hdq : q < d := by unfold q; omega
  have hL : 1 ≤ n - 3 * q ∧ n - 3 * q ≤ 3 := by unfold q; omega
  have ht : n - d ≤ n - q - 1 := by omega
  change (∑ i ∈ range (n - d), v i) < score q (n - 3 * q)
  rcases (show n - 3 * q = 1 ∨ n - 3 * q = 2 ∨ n - 3 * q = 3 by omega) with h | h | h
  · have hb := tent_bound hv (k := q) (r := 0) (by decide) (by omega)
    rw [h, score]
    simp at hb ⊢
    omega
  · have hb := tent_bound hv (k := q) (r := 1) (by decide) (by omega)
    rw [h, score]
    simp at hb ⊢
    omega
  · have hb := tent_bound hv (k := q + 1) (r := 0) (by decide) (by omega)
    rw [h, score]
    simp only [Nat.reduceDiv, one_mul, Nat.reduceMod, gt_iff_lt]
    have hb' : (∑ i ∈ range (n - d), v i) ≤ (q + 1) * q := by simpa using hb
    have hx : q * (q - 1) + q = q * q := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have hy : (q + 1) * q = q * q + q := by ring
    rw [hy] at hb'
    have hz : 2 * q - 1 = q + (q - 1) := by omega
    omega

private def potential (n d : ℕ) : ℤ :=
  (d : ℤ) * ((n : ℤ) - 2 * d - 1) - ((n : ℤ) - 3 * d) / 2

private theorem score_eq_potential {n d : ℕ} (hd : 0 < d) (hn : 3 * d ≤ n) :
    (score d (n - 3 * d) : ℤ) = potential n d := by
  let L := n - 3 * d
  have hL : (L : ℤ) = (n : ℤ) - 3 * d := by unfold L; omega
  have hceil : (L + 1) / 2 = L - L / 2 := by omega
  have hb : (L / 2 : ℕ) ≤ L := by omega
  change (score d L : ℤ) = _
  rw [score_formula hd, hceil]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hb]
  rw [hL, potential]
  ring

private theorem potential_step (n d : ℕ) :
    potential n (d + 1) - potential n d =
      (n : ℤ) - 4 * d - 2 + if ((n : ℤ) - 3 * d) % 2 = 0 then 1 else 0 := by
  let x : ℤ := (n : ℤ) - 3 * d
  have hx : x / 2 - (x - 3) / 2 = 1 + if x % 2 = 0 then 1 else 0 := by
    split <;> omega
  unfold potential
  push_cast
  have he : (n : ℤ) - 3 * ((d : ℤ) + 1) = x - 3 := by dsimp [x]; ring
  rw [he]
  change _ - (x - 3) / 2 - (_ - x / 2) = _ + if x % 2 = 0 then 1 else 0
  linarith only [hx, show ((d : ℤ) + 1) * ((n : ℤ) - 2 * ((d : ℤ) + 1) - 1) -
    (d : ℤ) * ((n : ℤ) - 2 * d - 1) = (n : ℤ) - 4 * d - 3 by ring]

private def bestHeight (m p : ℕ) : ℕ :=
  if p ≤ 1 then 2 * m else if p ≤ 6 then 2 * m + 1 else 2 * m + 2

private abbrev Tied (p : ℕ) : Prop := p = 5 ∨ p = 6

private theorem bestHeight_bounds (m p : ℕ) (hp : p ≤ 7) (hn : 7 ≤ 8 * m + p) :
    2 ≤ bestHeight m p ∧ 3 * bestHeight m p < 8 * m + p ∧
      (Tied p → 3 * (bestHeight m p + 1) < 8 * m + p) := by
  interval_cases p <;> simp [bestHeight, Tied] <;> omega

private theorem compare_steps (m p : ℕ) (hp : p ≤ 7) :
    let n := 8 * m + p
    let c := bestHeight m p
    (∀ d < c, potential n d < potential n (d + 1)) ∧
    (∀ d, c < d → potential n (d + 1) < potential n d) ∧
    potential n (c + 1) ≤ potential n c ∧ (potential n (c + 1) = potential n c ↔ Tied p) := by
  dsimp only
  refine ⟨fun d hd => ?_, fun d hd => ?_, ?_⟩
  · have hs := potential_step (8 * m + p) d
    push_cast at hs
    by_cases he : p = 2 ∧ d = 2 * m
    · obtain ⟨rfl, rfl⟩ := he
      have hpar : ((8 * (m : ℤ) + 2) - 3 * (2 * (m : ℤ))) % 2 = 0 := by omega
      push_cast at hs
      rw [hpar, ite_eq_left rfl] at hs
      omega
    · interval_cases p <;> norm_num [bestHeight] at hd <;> split at hs <;> omega
  · have hs := potential_step (8 * m + p) d
    push_cast at hs
    interval_cases p <;> norm_num [bestHeight] at hd <;> split at hs <;> omega
  · have hs := potential_step (8 * m + p) (bestHeight m p)
    interval_cases p <;> norm_num [bestHeight, Tied] at hs ⊢ <;> split at hs <;> omega

private theorem strict_by_steps (f : ℕ → ℤ) {a b : ℕ} (h : a < b)
    (hs : ∀ j, a ≤ j → j < b → f j < f (j + 1)) : f a < f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : a = b
    · subst b
      exact hs a le_rfl (by omega)
    · exact (ih (by omega) (fun j hj hj' => hs j hj (by omega))).trans
        (hs b (by omega) (by omega))

private theorem potential_best (m p : ℕ) (hp : p ≤ 7) (d : ℕ) :
    let n := 8 * m + p
    let c := bestHeight m p
    potential n d ≤ potential n c ∧
    (potential n d = potential n c ↔ d = c ∨ Tied p ∧ d = c + 1) := by
  let n := 8 * m + p
  let c := bestHeight m p
  change potential n d ≤ potential n c ∧
    (potential n d = potential n c ↔ d = c ∨ Tied p ∧ d = c + 1)
  obtain ⟨hinc, hdec, hle, htie⟩ := compare_steps m p hp
  by_cases hd : d < c
  · have hlt := strict_by_steps (potential n) hd fun j _ hj => hinc j hj
    exact ⟨hlt.le, by simp [hlt.ne, show d ≠ c by omega, show d ≠ c + 1 by omega]⟩
  by_cases he : d = c
  · simp [he]
  by_cases hf : d = c + 1
  · simpa [hf] using (show potential n (c + 1) ≤ potential n c ∧
        (potential n (c + 1) = potential n c ↔ c + 1 = c ∨ Tied p ∧ c + 1 = c + 1) by
      simpa using And.intro hle htie)
  have hlt : potential n d < potential n (c + 1) := by
    have hh := strict_by_steps (fun j => -potential n j) (show c + 1 < d by omega)
      (fun j hj _ => neg_lt_neg (hdec j (by omega)))
    exact neg_lt_neg_iff.mp hh
  have hh : potential n d < potential n c := hlt.trans_le hle
  exact ⟨hh.le, by simp [hh.ne, he, hf]⟩

private theorem optimal_words {m p : ℕ} (hp : p ≤ 7) (hn : 7 ≤ 8 * m + p)
    {w : Fin (8 * m + p) → ℕ} (hw : Valid w) :
    let n := 8 * m + p
    let c := bestHeight m p
    let M := score c (n - 3 * c)
    wordCapacity w ≤ M ∧ (wordCapacity w = M →
      ∃ d b, (d = c ∨ Tied p ∧ d = c + 1) ∧ Allowed (n - 3 * d) b ∧
        w = bowl d (n - 3 * d) b) := by
  let n := 8 * m + p
  let c := bestHeight m p
  let d := height w
  let M := score c (n - 3 * c)
  change wordCapacity w ≤ M ∧ (wordCapacity w = M →
    ∃ e b, (e = c ∨ Tied p ∧ e = c + 1) ∧ Allowed (n - 3 * e) b ∧
      w = bowl e (n - 3 * e) b)
  obtain ⟨hc, hcn, _⟩ := bestHeight_bounds m p hp hn
  have hdM : (M : ℤ) = potential n c := score_eq_potential (by change 2 ≤ c at hc; omega)
    (by change 3 * c < n at hcn; omega)
  have hv : Profile d (n - d) (compressed hw) := compressed_profile hw
  have hsum : wordCapacity w = ∑ i ∈ range (n - d), compressed hw i :=
    capacity_eq_sum_compressed hw
  have hstrict (h : wordCapacity w < M) : wordCapacity w ≤ M ∧ (wordCapacity w = M →
      ∃ e b, (e = c ∨ Tied p ∧ e = c + 1) ∧ Allowed (n - 3 * e) b ∧
        w = bowl e (n - 3 * e) b) := ⟨h.le, fun e => (h.ne e).elim⟩
  by_cases hd : d = 0
  · have hz : wordCapacity w = 0 := hsum.trans (sum_eq_zero fun i hi => by
      have := hv.bound i (mem_range.mp hi)
      omega)
    apply hstrict
    rw [hz]
    change 0 < score c (n - 3 * c)
    rw [score_formula (by change 2 ≤ c at hc; omega)]
    have hmul : 0 < (c - 1) * (c + (n - 3 * c)) := Nat.mul_pos
      (by change 2 ≤ c at hc; omega) (by change 2 ≤ c at hc; omega)
    omega
  by_cases hdlarge : n ≤ 3 * d
  · let q := (n - 1) / 3
    have hlt : wordCapacity w < score q (n - 3 * q) :=
      hsum ▸ beyond_core hn hdlarge hv
    have hsc : (score q (n - 3 * q) : ℤ) ≤ (M : ℤ) := by
      rw [hdM, score_eq_potential (by unfold q; change 7 ≤ n at hn; omega)
        (by unfold q; omega)]
      exact (potential_best m p hp q).1
    exact hstrict (hlt.trans_le (by exact_mod_cast hsc))
  let L := n - 3 * d
  have hL : 0 < L := by unfold L; omega
  have htotal : n = 3 * d + L := by unfold L; omega
  have hlen : n - d = 2 * d + L := by omega
  have hv' : Profile d (2 * d + L) (compressed hw) := hlen ▸ hv
  have hsum' : wordCapacity w = ∑ i ∈ range (2 * d + L), compressed hw i := by rwa [hlen] at hsum
  have hval : (score d L : ℤ) = potential n d :=
    score_eq_potential (by omega) (by omega)
  have hs := sum_profile (by omega) hv'
  have hbest := potential_best m p hp d
  have hcompare : score d L ≤ M := by
    have hh : (score d L : ℤ) ≤ (M : ℤ) := hval ▸ hdM ▸ hbest.1
    exact_mod_cast hh
  refine ⟨(hsum'.trans_le hs.1).trans hcompare, fun he => ?_⟩
  have he' : score d L = M := by have := hsum'.trans_le hs.1; omega
  have hP : potential n d = potential n c := by rw [← hval, ← hdM, he']
  have hwin := hbest.2.mp hP
  have htwo : 2 ≤ d := by
    change 2 ≤ c at hc
    rcases hwin with hh | ⟨_, hh⟩ <;> omega
  have hfilled := hs.2.mp (by omega)
  obtain ⟨b, hb, hshape⟩ := filled_core (by omega) hv' hfilled
  exact ⟨d, b, hwin, hb, recover_bowl hw htwo hL htotal rfl hshape⟩

private def choices (L : ℕ) : Finset ℕ :=
  if L % 2 = 1 then {pairCount L} else range (pairCount L + 1)

private theorem mem_choices (L b : ℕ) : b ∈ choices L ↔ Allowed L b := by
  by_cases h : L % 2 = 1
  · simp [choices, Allowed, h, and_iff_right_of_imp (fun e : b = pairCount L => e.le)]
  · simp [choices, Allowed, h]

private theorem card_choices (L : ℕ) :
    (choices L).card = if L % 2 = 1 then 1 else (L + 1) / 2 + 1 := by
  unfold choices pairCount
  split <;> simp

private theorem choices_nonempty (L : ℕ) : (choices L).Nonempty :=
  ⟨pairCount L, (mem_choices L _).mpr ⟨le_rfl, fun _ => rfl⟩⟩

open scoped Classical in
private noncomputable def bowls (n d : ℕ) : Finset (Fin n → ℕ) :=
  (choices (n - 3 * d)).image (bowl d (n - 3 * d))

private theorem mem_bowls {n d : ℕ} {w : Fin n → ℕ} :
    w ∈ bowls n d ↔ ∃ b, Allowed (n - 3 * d) b ∧ w = bowl d (n - 3 * d) b := by
  classical
  simp only [bowls, mem_image, mem_choices, eq_comm (a := w)]

private theorem bowls_card {n d : ℕ} (hd : 0 < d) (hn : 3 * d ≤ n) :
    (bowls n d).card = (choices (n - 3 * d)).card := by
  classical
  unfold bowls
  apply card_image_of_injOn
  intro x hx y hy he
  exact bowl_injective hd (by omega) ((mem_choices _ _).mp hx) ((mem_choices _ _).mp hy) he

private theorem bowls_disjoint {n d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hnd : 3 * d < n) (hne : 3 * e < n) (hne' : d ≠ e) :
    Disjoint (bowls n d) (bowls n e) := by
  apply disjoint_left.mpr
  intro w hwd hwe
  obtain ⟨b, _, hb⟩ := mem_bowls.mp hwd
  obtain ⟨c, _, hc⟩ := mem_bowls.mp hwe
  have h₁ : waterline w = d + 1 := hb ▸ bowl_waterline hd (by omega) (by omega)
  have h₂ : waterline w = e + 1 := hc ▸ bowl_waterline he (by omega) (by omega)
  omega

private theorem leadingCoeff_of_max {n : ℕ} (S : Finset (Fin n → ℕ)) (M : ℕ)
    (h : ∀ w ∈ S, wordCapacity w ≤ M)
    (hM : (S.filter fun w => wordCapacity w = M).Nonempty) :
    (capacityDist S).leadingCoeff = ((S.filter fun w => wordCapacity w = M).card : ℤ) := by
  have hcoeff (j : ℕ) :
      (capacityDist S).coeff j = ((S.filter fun w => wordCapacity w = j).card : ℤ) := by
    rw [capacityDist_eq_sum, finsetSum_coeff, card_filter]
    push_cast
    apply sum_congr rfl
    intro w _
    simp only [coeff_X_pow, eq_comm (a := j)]
  have hdeg : (capacityDist S).natDegree = M := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [hcoeff]
      suffices e : (S.filter fun w => wordCapacity w = j) = ∅ by simp [e]
      exact eq_empty_iff_forall_notMem.mpr fun w hw => by
        obtain ⟨hw, he⟩ := mem_filter.mp hw
        exact (ne_of_lt ((h w hw).trans_lt hj)) he
    · rw [hcoeff, Nat.cast_ne_zero]
      exact card_ne_zero.mpr hM
  rw [leadingCoeff, hdeg, hcoeff]

private theorem count_large (m p : ℕ) (hp : p ≤ 7) (hn : 7 ≤ 8 * m + p) :
    let n := 8 * m + p
    let c := bestHeight m p
    (capacityDist (restrictedSmoothWords n)).leadingCoeff =
      ((choices (n - 3 * c)).card +
        (if Tied p then (choices (n - 3 * (c + 1))).card else 0 : ℕ) : ℤ) := by
  classical
  let n := 8 * m + p
  let c := bestHeight m p
  let M := score c (n - 3 * c)
  let S := restrictedSmoothWords n
  let A := bowls n c
  let B := if Tied p then bowls n (c + 1) else ∅
  change (capacityDist S).leadingCoeff =
    ((choices (n - 3 * c)).card +
      (if Tied p then (choices (n - 3 * (c + 1))).card else 0 : ℕ) : ℤ)
  obtain ⟨hc, hcn, ht⟩ : 2 ≤ c ∧ 3 * c < n ∧ (Tied p → 3 * (c + 1) < n) :=
    bestHeight_bounds m p hp hn
  have hvalid (d : ℕ) (hd : 2 ≤ d) (hnd : 3 * d < n)
      (hpot : potential n d = potential n c) : ∀ w ∈ bowls n d, w ∈ S ∧ wordCapacity w = M := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := mem_bowls.mp hw
    have hL : 0 < n - 3 * d := by omega
    have hlen : n = 3 * d + (n - 3 * d) := by omega
    refine ⟨bowl_valid hd hL hlen, (bowl_capacity hd hL hb hlen).trans ?_⟩
    have he : (score d (n - 3 * d) : ℤ) = (M : ℤ) := by
      change _ = (score c (n - 3 * c) : ℤ)
      rw [score_eq_potential (by omega) (by omega), score_eq_potential (by omega) (by omega), hpot]
    exact_mod_cast he
  have hfilter : S.filter (fun w => wordCapacity w = M) = A ∪ B := by
    ext w
    rw [mem_filter, mem_union]
    constructor
    · rintro ⟨hw, hcap⟩
      obtain ⟨d, b, he, hb, hword⟩ := (optimal_words hp hn hw).2 hcap
      rcases he with rfl | ⟨he, rfl⟩
      · exact Or.inl (mem_bowls.mpr ⟨b, hb, hword⟩)
      · exact Or.inr (by simpa only [B, he, ite_true] using mem_bowls.mpr ⟨b, hb, hword⟩)
    · rintro (ha | hb)
      · exact hvalid c hc hcn rfl w ha
      · by_cases he : Tied p
        · have hb' : w ∈ bowls n (c + 1) := by simpa only [B, he, ite_true] using hb
          exact hvalid (c + 1) (by omega) (ht he) ((compare_steps m p hp).2.2.2.mpr he) w hb'
        · simp [B, he] at hb
  have hne : (S.filter fun w => wordCapacity w = M).Nonempty := by
    rw [hfilter]
    obtain ⟨b, hb⟩ := choices_nonempty (n - 3 * c)
    exact ⟨_, mem_union_left _ (mem_bowls.mpr ⟨b, (mem_choices _ _).mp hb, rfl⟩)⟩
  rw [leadingCoeff_of_max S M (fun _ hw => (optimal_words hp hn hw).1) hne, hfilter]
  have he : Disjoint A B := by
    by_cases hp' : Tied p
    · simpa only [A, B, hp', ite_true] using
        bowls_disjoint (by omega : 0 < c) (by omega : 0 < c + 1) hcn (ht hp') (by omega)
    · simp [B, hp']
  rw [card_union_of_disjoint he, bowls_card (by omega : 0 < c) hcn.le]
  congr 2
  by_cases hp' : Tied p
  · simpa only [B, hp', ite_true] using bowls_card (by omega : 0 < c + 1) (ht hp').le
  · simp [B, hp']

private def shortWords (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => Icc 1 (i.val + 1)).filter fun w =>
    ∀ i j : Fin n, j.val = i.val + 1 →
      w j ≤ w i + 1 ∧ w i ≤ w j + 1 ∧ ¬ (w i = 1 ∧ w j = 1)

private theorem shortWords_eq (n : ℕ) : shortWords n = restrictedSmoothWords n := by
  ext w
  rw [mem_restrictedSmoothWords_iff]
  simp only [shortWords, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨hb, hs⟩
    refine ⟨fun i => (hb i).1, fun i hi => ?_, hs⟩
    obtain ⟨hl, hu⟩ := hb i
    omega
  · rintro ⟨hp, hf, hs⟩
    have hbound (k : ℕ) (hk : k < n) : w ⟨k, hk⟩ ≤ k + 1 := by
      induction k with
      | zero => exact (hf ⟨0, hk⟩ rfl).le
      | succ k ih =>
        let i : Fin n := ⟨k, by omega⟩
        have hi : w i ≤ k + 1 := ih i.isLt
        have hj := (hs i ⟨k + 1, hk⟩ rfl).1
        omega
    exact ⟨fun i => ⟨hp i, hbound i.val i.isLt⟩, hs⟩

private def smallDegree (n : ℕ) : ℕ := [0, 0, 0, 0, 1, 1, 2].getD n 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
-- The largest case checks all words in a product of six finite intervals.
private theorem small_enumeration (n : ℕ) (hn : 1 ≤ n) (h : n ≤ 6) :
    (shortWords n).sup wordCapacity = smallDegree n ∧
      ((shortWords n).filter fun w => wordCapacity w = smallDegree n).card =
        ([0, 1, 1, 3, 1, 5, 2, 1].getD n 0 : ℕ) := by
  interval_cases n <;> decide

private theorem count_small (n : ℕ) (hn : 1 ≤ n) (h : n ≤ 6) :
    (capacityDist (restrictedSmoothWords n)).leadingCoeff =
      ([0, 1, 1, 3, 1, 5, 2, 1].getD n 0 : ℤ) := by
  rw [← shortWords_eq]
  obtain ⟨hs, hc⟩ := small_enumeration n hn h
  have hb (w : Fin n → ℕ) (hw : w ∈ shortWords n) : wordCapacity w ≤ smallDegree n :=
    hs ▸ Finset.le_sup hw
  have hpos : 0 < ([0, 1, 1, 3, 1, 5, 2, 1].getD n 0 : ℕ) := by
    interval_cases n <;> decide
  have he : ((shortWords n).filter fun w => wordCapacity w = smallDegree n).Nonempty :=
    card_pos.mp (hc ▸ hpos)
  rw [leadingCoeff_of_max _ _ hb he, hc]
  interval_cases n <;> rfl

end RestrictedSmoothMaximum

open RestrictedSmoothMaximum in
/-- **Number of restricted smooth words of maximum capacity.** Let $n = 8m + p \ge 1$ with
natural numbers $m$ and $p \le 7$, and let $c_n$ be the leading coefficient of the capacity
distribution $\sum_{w} q^{\mathrm{cap}(w)}$ over the restricted smooth words $w$ of length $n$
(smooth words with no two adjacent letters equal to $1$), that is, the number of restricted
smooth words of length $n$ with maximum capacity. If $m = 0$, then $c_1, \dots, c_7$ are
$1, 1, 3, 1, 5, 2, 1$. If $m \ge 1$, then $c_n = m + 1$ for $p \in \{0, 3\}$, $c_n = m + 3$ for
$p = 5$, $c_n = m + 2$ for $p = 6$ and $c_n = 1$ for $p \in \{1, 2, 4, 7\}$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 9 (`integers-2025-A5-thm-9`). -/
public theorem restrictedSmoothWords_capacity_leadingCoeff (m p : ℕ) (hp : p ≤ 7)
    (hn : 1 ≤ 8 * m + p) :
    (capacityDist (restrictedSmoothWords (8 * m + p))).leadingCoeff =
      if m = 0 then ([0, 1, 1, 3, 1, 5, 2, 1].getD p 0 : ℤ)
      else if p = 0 ∨ p = 3 then (m : ℤ) + 1 else if p = 5 then (m : ℤ) + 3
      else if p = 6 then (m : ℤ) + 2 else 1
    := by
  by_cases h : 8 * m + p < 7
  · have hm : m = 0 := by omega
    subst m
    rw [Nat.mul_zero, Nat.zero_add, ite_eq_left rfl]
    exact count_small p (by omega) (by omega)
  rw [count_large m p hp (by omega)]
  by_cases hm : m = 0
  · have h7 : p = 7 := by omega
    subst m
    subst p
    simp [bestHeight, Tied, card_choices]
  · interval_cases p <;> norm_num [bestHeight, Tied, card_choices, hm] <;>
      (repeat' split) <;> omega

end MetaMathlibExt
