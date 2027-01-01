/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FareyDenominatorPairs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Area weights of Farey denominator pairs

For Farey order `0 < Q`, the half-open gaps partition `[0, 1)`. A gap with consecutive
denominators `q` and `d` has length `1 / (q * d)`, and these lengths sum to one.
-/

open Finset MeasureTheory

namespace Farey

/-- Ordered pairs of consecutive Farey fractions of order `Q`. -/
@[expose] public noncomputable def edges (Q : ℕ) : Finset (ℚ × ℚ) := by
  classical exact ((fareyFinset Q) ×ˢ (fareyFinset Q)).filter (fun e => IsFareyNeighbor Q e.1 e.2)

private lemma mem_edges {Q : ℕ} {e : ℚ × ℚ} : e ∈ edges Q ↔ IsFareyNeighbor Q e.1 e.2 := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h⟩⟩

private lemma edge_cover {Q : ℕ} (hQ : 0 < Q) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ∃ e ∈ edges Q, x ∈ Set.Ico (e.1 : ℝ) (e.2 : ℝ) := by
  classical
  let S := (fareyFinset Q).filter (fun u : ℚ => (u : ℝ) ≤ x)
  let T := (fareyFinset Q).filter (fun u : ℚ => x < (u : ℝ))
  have h₁ : 1 ≤ Q := hQ
  have hS : S.Nonempty := ⟨0, by simpa [S, hx.1] using h₁⟩
  have hT : T.Nonempty := ⟨1, by simpa [T, hx.2] using h₁⟩
  let r := S.max' hS
  let t := T.min' hT
  obtain ⟨hr, hrx⟩ := mem_filter.mp (S.max'_mem hS)
  obtain ⟨ht, hxt⟩ := mem_filter.mp (T.min'_mem hT)
  refine ⟨(r, t), mem_edges.mpr ⟨hr, ht, by exact_mod_cast hrx.trans_lt hxt, ?_⟩, hrx, hxt⟩
  rintro v hv ⟨hrv, hvt⟩
  rcases le_or_gt (v : ℝ) x with h | h
  · exact hrv.not_ge (S.le_max' v (mem_filter.mpr ⟨hv, h⟩))
  · exact hvt.not_ge (T.min'_le v (mem_filter.mpr ⟨hv, h⟩))

/-- The determinant identity gives the exact width of an ordered Farey gap. -/
public theorem IsFareyNeighbor.real_width {Q : ℕ} {r t : ℚ} (h : IsFareyNeighbor Q r t) :
    (t : ℝ) - r = 1 / ((r.den : ℝ) * t.den) := by
  have hdet : (t.num : ℝ) * r.den = r.num * t.den + 1 := by exact_mod_cast h.det_eq_one
  have hr : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have ht : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  rw [Rat.cast_def, Rat.cast_def]
  field_simp
  linarith

private abbrev gapI (e : ℚ × ℚ) := Set.Ico (e.1 : ℝ) (e.2 : ℝ)

private lemma gaps_cover {Q : ℕ} (hQ : 0 < Q) : (⋃ e ∈ edges Q, gapI e) = Set.Ico 0 1 := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, edge_cover hQ⟩
  rintro ⟨e, he, hx⟩
  have H := mem_edges.mp he
  have hr := ((mem_fareyFinset_iff Q e.1).mp H.1).1
  have ht := ((mem_fareyFinset_iff Q e.2).mp H.2.1).2.1
  exact ⟨(by exact_mod_cast hr : (0 : ℝ) ≤ e.1).trans hx.1,
    hx.2.trans_le (by exact_mod_cast ht)⟩

private lemma gaps_disjoint (Q : ℕ) : (↑(edges Q) : Set (ℚ × ℚ)).PairwiseDisjoint gapI := by
  intro u hu v hv hne
  apply Set.disjoint_left.mpr
  intro x hxu hxv
  have h₁ : u.1 < v.2 := by exact_mod_cast hxu.1.trans_lt hxv.2
  have h₂ : v.1 < u.2 := by exact_mod_cast hxv.1.trans_lt hxu.2
  obtain U := mem_edges.mp hu
  obtain V := mem_edges.mp hv
  apply hne
  exact Prod.ext (le_antisymm (le_of_not_gt fun H => V.2.2.2 _ U.1 ⟨H, h₁⟩)
    (le_of_not_gt fun H => U.2.2.2 _ V.1 ⟨H, h₂⟩))
    (le_antisymm (le_of_not_gt fun H => U.2.2.2 _ V.2.1 ⟨h₁, H⟩)
    (le_of_not_gt fun H => V.2.2.2 _ U.2.1 ⟨h₂, H⟩))

/-- The widths of all ordered Farey gaps of positive order sum to one. -/
public theorem sum_edge_width {Q : ℕ} (hQ : 0 < Q) :
    ∑ e ∈ edges Q, (1 : ℝ) / (e.1.den * e.2.den) = 1 := by
  have hu := gaps_cover hQ
  have hd := gaps_disjoint Q
  have H := measureReal_biUnion_finset (μ := volume) hd (fun _ _ => measurableSet_Ico)
    (fun _ _ => by simp [gapI, Real.volume_Ico])
  rw [hu, Real.volume_real_Ico_of_le zero_le_one, sub_zero] at H
  refine (sum_congr rfl fun e he => ?_).trans H.symm
  have h := mem_edges.mp he
  change _ = volume.real (Set.Ico (e.1 : ℝ) (e.2 : ℝ))
  rw [Real.volume_real_Ico_of_le (by exact_mod_cast h.2.2.1.le), h.real_width]

/-- Projecting ordered Farey edges to their two denominators reindexes sums over the
coprime lattice points above the diagonal of the square. -/
public theorem sum_edges_den (Q : ℕ) (w : ℕ → ℕ → ℝ) :
    ∑ e ∈ edges Q, w e.1.den e.2.den = ∑ i ∈ Finset.Ioc 0 Q, ∑ j ∈ Finset.Ioc 0 Q,
      if i.Coprime j ∧ Q < i + j then w i j else 0 := by
  classical
  let B := ((Finset.Ioc 0 Q) ×ˢ (Finset.Ioc 0 Q)).filter (fun z => z.1.Coprime z.2 ∧ Q < z.1 + z.2)
  have memB {z : ℕ × ℕ} : z ∈ B ↔
      (0 < z.1 ∧ z.1 ≤ Q) ∧ (0 < z.2 ∧ z.2 ≤ Q) ∧ z.1.Coprime z.2 ∧ Q < z.1 + z.2 := by
    simp only [B, mem_filter, mem_product, mem_Ioc, and_assoc]
  have toB {e : ℚ × ℚ} (he : e ∈ edges Q) : (e.1.den, e.2.den) ∈ B := by
    have h := mem_edges.mp he
    obtain ⟨hr, ht⟩ := neighbor_den_le Q _ _ h
    have hc : IsCoprime (e.1.den : ℤ) (e.2.den : ℤ) :=
      ⟨e.2.num, -e.1.num, by linear_combination h.det_eq_one⟩
    exact memB.mpr ⟨⟨e.1.pos, hr⟩, ⟨e.2.pos, ht⟩, by
      simpa [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Nat.Coprime] using hc,
      neighbor_den_sum_gt Q _ _ h⟩
  have uniq {z : ℕ × ℕ} (hz : z ∈ B) :=
    (unique_neighbor_den_pair (memB.mp hz).1.1 (memB.mp hz).2.1.1
      (memB.mp hz).1.2 (memB.mp hz).2.1.2).mpr (memB.mp hz).2.2
  calc
    _ = ∑ z ∈ B, w z.1 z.2 := by
      apply sum_bij (fun e _ => (e.1.den, e.2.den)) (fun _ he => toB he)
      · intro e he e' he' H
        exact (uniq (toB he)).unique ⟨mem_edges.mp he, rfl, rfl⟩
          ⟨mem_edges.mp he', (congrArg Prod.fst H).symm, (congrArg Prod.snd H).symm⟩
      · intro z hz
        obtain ⟨e, he, h₁, h₂⟩ := (uniq hz).exists
        exact ⟨e, mem_edges.mpr he, Prod.ext h₁ h₂⟩
      · intros; rfl
    _ = _ := by simp only [B, sum_filter, sum_product]

private lemma sum_clipped_width {Q : ℕ} (hQ : 0 < Q) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    ∑ e ∈ edges Q, max (min b (e.2 : ℝ) - max a (e.1 : ℝ)) 0 = b - a := by
  let J (e : ℚ × ℚ) := Set.Ico a b ∩ gapI e
  have hd : (↑(edges Q) : Set (ℚ × ℚ)).PairwiseDisjoint J :=
    fun u hu v hv huv => (gaps_disjoint Q hu hv huv).mono
      Set.inter_subset_right Set.inter_subset_right
  have hc : (⋃ e ∈ edges Q, J e) = Set.Ico a b := by
    rw [show (⋃ e ∈ edges Q, J e) = Set.Ico a b ∩ ⋃ e ∈ edges Q, gapI e by
      simp only [J, Set.inter_iUnion], gaps_cover hQ, Set.inter_eq_left]
    exact Set.Ico_subset_Ico ha hb
  have H := measureReal_biUnion_finset (μ := volume) hd (fun _ _ => measurableSet_Ico.inter
    measurableSet_Ico) (fun _ _ => measure_ne_top_of_subset Set.inter_subset_left (by
      simp [Real.volume_Ico]))
  rw [hc, Real.volume_real_Ico_of_le hab] at H
  exact (by simpa only [J, gapI, Set.Ico_inter_Ico, Real.volume_real_Ico] using H.symm)

private lemma sum_boundary_width {Q : ℕ} (hQ : 0 < Q) (c : ℝ) :
    ∑ e ∈ edges Q, (if c ∈ Set.Ioo (e.1 : ℝ) (e.2 : ℝ) then (e.2 : ℝ) - e.1 else 0) ≤ 1 / Q := by
  classical
  let S := (edges Q).filter (fun e => c ∈ Set.Ioo (e.1 : ℝ) (e.2 : ℝ))
  have hcard : S.card ≤ 1 := card_le_one.mpr (by
    intro u hu v hv
    obtain ⟨hu, hxu⟩ := mem_filter.mp hu
    obtain ⟨hv, hxv⟩ := mem_filter.mp hv
    by_contra hne
    exact Set.disjoint_left.mp (gaps_disjoint Q hu hv hne)
      (Set.Ioo_subset_Ico_self hxu) (Set.Ioo_subset_Ico_self hxv))
  rw [← sum_filter]
  calc
    _ ≤ ∑ _e ∈ S, (1 : ℝ) / Q := by
      apply sum_le_sum
      intro e he
      have h := mem_edges.mp (mem_filter.mp he).1
      rw [h.real_width]
      apply one_div_le_one_div_of_le (by exact_mod_cast hQ)
      have hs := neighbor_den_sum_gt Q e.1 e.2 h
      have hr := e.1.pos
      have ht := e.2.pos
      have H : Q ≤ e.1.den * e.2.den := by
        have hi : e.1.den - 1 + 1 = e.1.den := by omega
        have hj : e.2.den - 1 + 1 = e.2.den := by omega
        nlinarith only [hs, Nat.zero_le ((e.1.den - 1) * (e.2.den - 1)), hi, hj,
          congrArg₂ Nat.mul hi hj]
      exact_mod_cast H
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)

private lemma segment_error {a b r t δ : ℝ} (hrt : r ≤ t) (hδ : 0 ≤ δ) :
    let C (u v : ℝ) := max (min b v - max a u) 0
    |C (r + δ / 2) (t - δ / 2) - C r t + (if r ∈ Set.Ico a b then min δ (t - r) else 0)| ≤
      (if a ∈ Set.Ioo r t then t - r else 0) + (if b ∈ Set.Ioo r t then t - r else 0) := by
  intro C
  have hw := sub_nonneg.mpr hrt
  have hmin : 0 ≤ min δ (t - r) := le_min hδ hw
  have hmax : C r t ≤ t - r := max_le (by linarith [min_le_right b t, le_max_right a r]) hw
  have hmon : C (r + δ / 2) (t - δ / 2) ≤ C r t := by dsimp only [C]; gcongr <;> linarith
  have hpos : 0 ≤ C (r + δ / 2) (t - δ / 2) := le_max_right _ _
  by_cases h : a ∈ Set.Ioo r t ∨ b ∈ Set.Ioo r t
  · have hbnd : |C (r + δ / 2) (t - δ / 2) - C r t +
        (if r ∈ Set.Ico a b then min δ (t - r) else 0)| ≤ t - r := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [min_le_right δ (t - r)]
    apply hbnd.trans
    split_ifs <;> grind
  · dsimp only [C]
    simp only [Set.mem_Ico, Set.mem_Ioo] at *
    split_ifs <;> grind

/-- Replacing clipped trimmed lengths by the interval length minus the covered lengths
attached to left endpoints costs at most two mesh widths. -/
public theorem clipped_gap_error {Q : ℕ} (hQ : 0 < Q) {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hδ : 0 ≤ δ) :
    |(∑ e ∈ edges Q, max (min b ((e.2 : ℝ) - δ / 2) - max a ((e.1 : ℝ) + δ / 2)) 0) -
      ((b - a) - ∑ e ∈ edges Q, if (e.1 : ℝ) ∈ Set.Ico a b then
        min δ (1 / ((e.1.den : ℝ) * e.2.den)) else 0)| ≤ 2 / Q := by
  classical
  rw [← sum_clipped_width hQ ha hab hb, sub_sub_eq_add_sub, add_sub_right_comm,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ e ∈ edges Q, ((if a ∈ Set.Ioo (e.1 : ℝ) (e.2 : ℝ) then (e.2 : ℝ) - e.1 else 0) +
        (if b ∈ Set.Ioo (e.1 : ℝ) (e.2 : ℝ) then (e.2 : ℝ) - e.1 else 0)) := by
      apply sum_le_sum
      intro e he
      have h := mem_edges.mp he
      rw [← h.real_width]
      exact segment_error (by exact_mod_cast h.2.2.1.le) hδ
    _ ≤ _ := by
      rw [sum_add_distrib, show 2 / (Q : ℝ) = 1 / Q + 1 / Q by ring]
      exact add_le_add (sum_boundary_width hQ a) (sum_boundary_width hQ b)

end Farey
