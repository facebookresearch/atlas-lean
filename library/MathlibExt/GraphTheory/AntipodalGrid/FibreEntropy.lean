/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Matching two fibre distributions

Give the histograms the same total mass and sort both lists of slots. A slot whose
combined log density is at least the average belongs to two occupied cells. Pinsker's
inequality controls the displacement of the endpoints of both cells from uniform.
-/

open Finset Real

namespace MathlibExt.GraphTheory.AntipodalGrid

@[expose] public noncomputable section

variable {m n : ℕ}

private def cell (w : Fin m → ℕ) (i : Fin m) := Ico (∑ j ∈ Iio i, w j) (∑ j ∈ Iic i, w j)

private theorem cell_card (w : Fin m → ℕ) (i : Fin m) : (cell w i).card = w i := by
  have he : Iic i = insert i (Iio i) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [cell, Nat.card_Ico, he, sum_insert (by simp), Nat.add_sub_cancel]

private theorem cell_disjoint (w : Fin m → ℕ) :
    (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (cell w) := by
  have h (i j : Fin m) (hij : i < j) : Disjoint (cell w i) (cell w j) := by
    have hs : Iic i ⊆ Iio j := fun k hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt hij)
    have hl : (∑ k ∈ Iic i, w k) ≤ ∑ k ∈ Iio j, w k :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    exact disjoint_left.mpr fun t hi hj =>
      ((mem_Ico.mp hi).2.trans_le (hl.trans (mem_Ico.mp hj).1)).false
  intro i _ j _ hij
  exact (lt_or_gt_of_ne hij).elim (h i j) (fun hji => (h j i hji).symm)

private theorem slots (hm : 0 < m) (w : Fin m → ℕ) (hw : ∑ i, w i = n) :
    ∃ q : ℕ → Fin m, (∀ t ∈ range n, t ∈ cell w (q t)) ∧
      ∀ u : Fin m → ℝ, ∑ t ∈ range n, u (q t) = ∑ i, (w i : ℝ) * u i := by
  have hd := cell_disjoint w
  have hsub (i : Fin m) : cell w i ⊆ range n := by
    have hle : (∑ j ∈ Iic i, w j) ≤ n := hw ▸
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    exact fun _ ht => mem_range.mpr ((mem_Ico.mp ht).2.trans_le hle)
  have he : univ.biUnion (cell w) = range n := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
      exact hsub i hi
    · rw [card_range, card_biUnion hd]
      simp [cell_card, hw]
  have hq (t : ℕ) (ht : t ∈ range n) : ∃ i, t ∈ cell w i := by
    rw [← he] at ht
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    exact ⟨i, hi⟩
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose! q h using hq
  refine ⟨q, h, fun u => ?_⟩
  rw [← he, sum_biUnion hd]
  refine sum_congr rfl fun i _ => ?_
  have hi (t) (ht : t ∈ cell w i) : q t = i := by
    by_contra hne
    exact disjoint_left.mp (hd (mem_univ _) (mem_univ _) hne) (h t (hsub i ht)) ht
  rw [sum_congr rfl (fun t ht => congrArg u (hi t ht)), sum_const, nsmul_eq_mul, cell_card]

private def ratio (w : Fin m → ℕ) (n : ℕ) (i : Fin m) : ℝ := m * (w i : ℝ) / n

private def deviation (w : Fin m → ℕ) (n : ℕ) := ∑ i, |ratio w n i - 1|

private def entropy (w : Fin m → ℕ) (n : ℕ) :=
  ∑ i, ((w i : ℝ) / n) * log (ratio w n i)

/-- `MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg` against the
uniform distribution, with the deviation scaled by the alphabet size. -/
private theorem entropy_bound (hm : 0 < m) (hn : 0 < n) (w : Fin m → ℕ) (hw : ∑ i, w i = n) :
    deviation w n ^ 2 ≤ 4 * ((m : ℝ) ^ 2 * entropy w n) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : (0 : ℝ) < n := by exact_mod_cast hn
  have h := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg
    (fun i => (w i : ℝ) / n) (fun _ => 1 / (m : ℝ)) (fun _ => by positivity)
    (fun _ => by positivity) (by rw [← Finset.sum_div, ← Nat.cast_sum, hw, div_self hq.ne'])
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
  have he (i : Fin m) : (w i : ℝ) / n / (1 / (m : ℝ)) = ratio w n i := by
    unfold ratio; field_simp
  have hd : deviation w n = m * ∑ i, |(w i : ℝ) / n - 1 / (m : ℝ)| := by
    rw [deviation, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    congr 1
    unfold ratio
    field_simp
  simp_rw [he] at h
  rw [hd, mul_pow]
  unfold entropy
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (m : ℝ))
  linarith only [hh, mul_nonneg (sq_nonneg (m : ℝ))
    (sq_nonneg (∑ i, |(w i : ℝ) / n - 1 / (m : ℝ)|))]

private theorem endpoint (w : Fin m → ℕ) (n : ℕ) (s : Finset (Fin m)) :
    |(s.card : ℝ) - m * (∑ i ∈ s, w i : ℕ) / n| ≤ deviation w n := by
  rw [abs_sub_comm, Nat.cast_sum, mul_sum, Finset.sum_div]
  have ht : (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
  rw [ht, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => abs_nonneg _)

private theorem log_sum (hn : 0 < n) (w : Fin m → ℕ) :
    (∑ i, (w i : ℝ) * log (ratio w n i)) = n * entropy w n := by
  rw [entropy, mul_sum]
  exact sum_congr rfl fun i _ => by field_simp

private theorem common_slots (hm : 0 < m) (hn : 0 < n) (w v : Fin m → ℕ)
    (hw : ∑ i, w i = n) (hv : ∑ i, v i = n) :
    ∃ i j : Fin m, 0 < w i ∧ 0 < v j ∧ ((i.val : ℝ) - j.val) ^ 2 ≤
      3 + 12 * (m : ℝ) ^ 2 * (log (ratio w n i) + log (ratio v n j)) := by
  obtain ⟨q, hq, sq⟩ := slots hm w hw
  obtain ⟨p, hp, sp⟩ := slots hm v hv
  have h : (∑ _t ∈ range n, (entropy w n + entropy v n)) ≤
      ∑ t ∈ range n, (log (ratio w n (q t)) + log (ratio v n (p t))) := by
    rw [sum_const, nsmul_eq_mul, card_range, sum_add_distrib,
      sq (fun i => log (ratio w n i)), sp (fun i => log (ratio v n i)),
      log_sum hn, log_sum hn, mul_add]
  obtain ⟨t, ht, ht'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') h
  let i := q t
  let j := p t
  have hi : t ∈ cell w i := hq t ht
  have hj : t ∈ cell v j := hp t ht
  have wi : 0 < w i := by rw [← cell_card w i]; exact card_pos.mpr ⟨t, hi⟩
  have vj : 0 < v j := by rw [← cell_card v j]; exact card_pos.mpr ⟨t, hj⟩
  refine ⟨i, j, wi, vj, ?_⟩
  -- The common slot lies between the two endpoints of each normalized cell.
  have h₁ := endpoint w n (Iio i)
  have h₂ := endpoint w n (Iic i)
  have h₃ := endpoint v n (Iio j)
  have h₄ := endpoint v n (Iic j)
  rw [Fin.card_Iio] at h₁ h₃
  rw [Fin.card_Iic, Nat.cast_add, Nat.cast_one] at h₂ h₄
  have hs {u z : ℕ} (h : u < z) : (m : ℝ) * u / n < m * z / (n : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast h) (by positivity))
      (by positivity)
  have hl := hs ((mem_Ico.mp hi).1.trans_lt (mem_Ico.mp hj).2)
  have hr := hs ((mem_Ico.mp hj).1.trans_lt (mem_Ico.mp hi).2)
  have hd := entropy_bound hm hn w hw
  have he := entropy_bound hm hn v hv
  have hcost : ((i.val : ℝ) - j.val) ^ 2 ≤
      3 + 12 * ((m : ℝ) ^ 2 * entropy w n + (m : ℝ) ^ 2 * entropy v n) := by
    let a := deviation w n
    let b := deviation v n
    have hlo : (i.val : ℝ) - j.val ≤ 1 + a + b := by
      linarith only [(abs_le.mp h₁).2, (abs_le.mp h₄).1, hl]
    have hhi : -(1 + a + b) ≤ (i.val : ℝ) - j.val := by
      linarith only [(abs_le.mp h₂).1, (abs_le.mp h₃).2, hr]
    have hx := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    nlinarith only [hx, hd, he, sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]
  rw [← mul_add, ← mul_assoc] at hcost
  exact hcost.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht' (by positivity)) _)

/-- For two nonnegative integer histograms on `Fin m` of positive totals `A` and `B`,
there are occupied indices whose squared distance is at most three plus `12 m²` times
the sum of the logs of their masses relative to uniform, `m aᵢ / A` and `m bⱼ / B`. -/
theorem quantile_pair {A B : ℕ} (hm : 0 < m) (a b : Fin m → ℕ) (ha : ∑ i, a i = A)
    (hb : ∑ i, b i = B) (hA : 0 < A) (hB : 0 < B) :
    ∃ i j : Fin m, 0 < a i ∧ 0 < b j ∧ ((i.val : ℝ) - j.val) ^ 2 ≤
      3 + 12 * (m : ℝ) ^ 2 * (log (m * (a i : ℝ) / A) + log (m * (b j : ℝ) / B)) := by
  obtain ⟨i, j, hi, hj, h⟩ := common_slots hm (Nat.mul_pos hA hB)
    (fun i => a i * B) (fun j => b j * A) (by rw [← sum_mul, ha]) (by rw [← sum_mul, hb, mul_comm])
  refine ⟨i, j, Nat.pos_of_mul_pos_right hi, Nat.pos_of_mul_pos_right hj, ?_⟩
  unfold ratio at h
  push_cast at h
  rwa [show (m : ℝ) * (a i * (B : ℝ)) / (A * (B : ℝ)) = m * (a i : ℝ) / A by field_simp,
    show (m : ℝ) * (b j * (A : ℝ)) / (A * (B : ℝ)) = m * (b j : ℝ) / B by field_simp] at h

end

end MathlibExt.GraphTheory.AntipodalGrid
