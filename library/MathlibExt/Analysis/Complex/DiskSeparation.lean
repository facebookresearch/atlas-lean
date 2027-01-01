/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DiskKernelEstimate
import MathlibExt.Analysis.Complex.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise charges for the disk evaluation kernel

For a nonempty finite family of anchors in the open unit disk and an auxiliary point
in that disk, choose an anchor minimizing the modulus of the kernel denominator.
Bound the other logarithmic terms by pair interactions with the chosen anchor.
The symmetric sum counts each unordered pair of distinct indices twice.
-/

public section

open Finset
open scoped ComplexConjugate
open MathlibExt.Analysis.Complex.SchwarzPick

namespace Complex

variable {k : ℕ} {u v w : ℂ}

/-- If `‖u‖ < 1` and `‖v‖ < 1`, then `‖u - v‖ ≤ ‖1 - conj v * u‖`. -/
theorem norm_sub_le_diskDenom (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖u - v‖ ≤ ‖1 - conj v * u‖ := by
  have h := schwarzPick_mobius_lt_one hu hv
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (schwarzPick_denom_ne_zero hu hv))] at h
  exact h.le

/-- For `‖u‖ < 1` and any complex `v`, one has `1 - ‖v‖ ≤ ‖1 - conj v * u‖`. -/
theorem depth_le_diskDenom (hu : ‖u‖ < 1) (v : ℂ) :
    1 - ‖v‖ ≤ ‖1 - conj v * u‖ := by
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_one, norm_mul, norm_conj]
  exact sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) hu.le) _

/-- Symmetry of the denominator in modulus. -/
theorem diskDenom_symm (u v : ℂ) : ‖1 - conj v * u‖ = ‖1 - conj u * v‖ := by
  rw [← norm_conj (1 - conj v * u), map_sub, map_one, map_mul, conj_conj, mul_comm v]

private lemma pair_charge_le (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (h : ‖1 - conj w * v‖ ≤ ‖1 - conj w * u‖) :
    -Real.log ‖1 - conj w * u‖ ≤ Real.log 2 - Real.log ‖1 - conj v * u‖ := by
  have hs : ‖1 - conj v * u‖ ≤ 2 * ‖1 - conj w * u‖ := by
    calc
      _ = ‖(1 - conj w * u) + conj (w - v) * u‖ := by rw [map_sub]; congr 1; ring
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_conj, norm_sub_rev w, two_mul]
        exact add_le_add_right ((mul_le_of_le_one_right (norm_nonneg _) hu.le).trans
          ((norm_sub_le_diskDenom hv hw).trans h)) _
  have he := Real.log_le_log ((sub_pos.mpr hv).trans_le (depth_le_diskDenom hu v)) hs
  rw [Real.log_mul (by norm_num) ((sub_pos.mpr hw).trans_le (depth_le_diskDenom hu w)).ne'] at he
  linarith

private lemma sum_pairs (c : Fin k → Fin k → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i, ∑ j, c i j = ∑ i, c i i + 2 * ∑ i, ∑ j ∈ Ioi i, c i j := by
  let d (i j : Fin k) := if i < j then c i j else 0
  have e (i j : Fin k) : c i j = (if i = j then c i i else 0) + (d i j + d j i) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [d, h, h.ne, h.not_gt]
    · simp [d, h]
    · simp [d, h, h.ne', h.not_gt, hc i j]
  have he := Finset.sum_congr (s₁ := univ) rfl (fun i _ =>
    Finset.sum_congr (s₁ := univ) rfl (fun j _ => e i j))
  rw [he]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [sum_comm (f := fun i j => d j i), ← two_mul]
  simp only [← filter_lt_eq_Ioi, sum_filter, d]

private lemma charge_row_le (c : Fin k → Fin k → ℝ) (hc : ∀ i j, c i j = c j i)
    (hn : ∀ i j, 0 ≤ c i j) (j : Fin k) :
    ∑ i ∈ univ.erase j, c i j ≤ ∑ i, ∑ l ∈ Ioi i, c i l := by
  let d (i l : Fin k) := if i < l then c i l else 0
  have hd (i l : Fin k) : 0 ≤ d i l := by unfold d; split <;> simp [hn]
  have he (i : Fin k) (h : i ∈ univ.erase j) : c i j = d i j + d j i := by
    rcases lt_or_gt_of_ne (mem_erase.mp h).1 with h|h
    · simp [d, h, h.not_gt]
    · simp [d, h, h.not_gt, hc i j]
  rw [sum_congr rfl he, sum_add_distrib]
  simp only [← filter_lt_eq_Ioi, sum_filter]
  change _ ≤ ∑ i, ∑ l, d i l
  rw [← sum_erase_add _ (fun i => ∑ l, d i l) (mem_univ j)]
  exact add_le_add (sum_le_sum (fun i _ => single_le_sum (fun l _ => hd i l) (mem_univ j)))
    (sum_le_univ_sum_of_nonneg (hd j))

open Metric MeasureTheory
open scoped Real

/-- Let `G` be analytic on a neighborhood of the closed unit disk with `G(0) = 0`.
Suppose `k > 0`, each of the `k` anchors satisfies `‖uᵢ‖ < 1`, `0 < p ≤ 1/2`, and
`‖w‖ ≤ R < 1`. Assume the integral of `‖G'‖²` on the closed unit disk divided by `π`
is at most `2 Re G(w) + C`. The sum of `Re G(uᵢ) + p log(1 - ‖uᵢ‖)`, less twice
the sum of `log 2 - log ‖1 - conj uⱼ * uᵢ‖` over `i < j`, is at most
`−log(1 - R) + (C - log(1 - R)) / (4p)`. The anchors may repeat. -/
theorem sum_re_sub_pair_charge_le {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (h0 : G 0 = 0) (hk : 0 < k) (u : Fin k → ℂ) (hu : ∀ i, ‖u i‖ < 1)
    {p R C : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : ‖w‖ ≤ R) (hR : R < 1)
    (hE : (∫ z in closedBall (0 : ℂ) 1, ‖deriv G z‖ ^ 2) / π ≤ 2 * (G w).re + C) :
    (∑ i, ((G (u i)).re + p * Real.log (1 - ‖u i‖))) -
        2 * (∑ i, ∑ j ∈ Ioi i, (Real.log 2 - Real.log ‖1 - conj (u j) * u i‖)) ≤
      -Real.log (1 - R) + (C - Real.log (1 - R)) / (4 * p) := by
  let d (i j : Fin k) := -Real.log ‖1 - conj (u j) * u i‖
  let c (i j : Fin k) := Real.log 2 - Real.log ‖1 - conj (u j) * u i‖
  let T := ∑ i, ∑ j ∈ Ioi i, c i j
  have hc (i j : Fin k) : c i j = c j i := by unfold c; rw [diskDenom_symm]
  have hn (i j : Fin k) : 0 ≤ c i j := by
    refine sub_nonneg.mpr (Real.log_le_log
      ((sub_pos.mpr (hu j)).trans_le (depth_le_diskDenom (hu i) _)) ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_conj, norm_one]
    linarith [(mul_le_of_le_one_right (norm_nonneg _) (hu i).le).trans (hu j).le]
  have hT : 0 ≤ T := sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j
  have hw' := hw.trans_lt hR
  have hrow : ∑ i, -Real.log ‖1 - conj w * u i‖ ≤ T + -Real.log (1 - R) := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨j, hj, hmin⟩ := univ.exists_min_image (fun i => ‖1 - conj w * u i‖) univ_nonempty
    rw [← sum_erase_add _ _ hj]
    refine add_le_add ((sum_le_sum (fun i _ => pair_charge_le (hu i) (hu j) hw'
      (hmin i (mem_univ i)))).trans (charge_row_le c hc hn j)) ?_
    exact neg_le_neg (Real.log_le_log (sub_pos.mpr hR)
      ((sub_le_sub_left hw _).trans (depth_le_diskDenom (hu j) _)))
  have hgram : ∑ i, ∑ j, d i j ≤ -(∑ i, Real.log (1 - ‖u i‖)) + 2 * T := by
    rw [sum_pairs d (fun i j => by unfold d; rw [diskDenom_symm]), ← sum_neg_distrib]
    refine add_le_add (sum_le_sum fun i _ => ?_) (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (by norm_num))
    · exact neg_le_neg (Real.log_le_log (sub_pos.mpr (hu i)) (depth_le_diskDenom (hu i) _))
    · unfold d c
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hdiag := Real.log_le_log (sub_pos.mpr hR)
    ((sub_le_sub_left hw _).trans (depth_le_diskDenom hw' _))
  have hres : ((∫ z in closedBall (0 : ℂ) 1, ‖deriv G z‖ ^ 2) / π - 2 * (G w).re -
        Real.log ‖1 - conj w * w‖) / (4 * p) ≤ (C - Real.log (1 - R)) / (4 * p) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have H := (sum_re_le_dirichlet_energy hG h0 u hu hw' hp).trans
    (add_le_add (add_le_add hrow (mul_le_mul_of_nonneg_left hgram hp.le)) hres)
  change (∑ i, ((G (u i)).re + p * Real.log (1 - ‖u i‖))) - 2 * T ≤ _
  rw [sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_right hp' hT]

end Complex
