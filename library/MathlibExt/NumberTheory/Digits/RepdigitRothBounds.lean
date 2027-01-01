/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.RepdigitHasseShift

import Mathlib.Tactic

/-!
# The strict size comparison for the reciprocal shift

Choose the first power of ten exceeding the absolute value of the scaled
integer. Balanced degrees and the weight cut ensure that every high term
contributes at least this much divisibility. This gives a contradiction
as soon as the roots admit simultaneous approximations of arbitrary precision.
-/

noncomputable section

open Finset Real MathlibExt.NumberTheory.RothAuxiliary

namespace MathlibExt.NumberTheory.NearRepdigit

variable {m l : ℕ} {r z u e : Fin m → ℕ} {C : ℤ}

private lemma size_le (a : Coefficients r l C) (z e : Fin m → ℕ) :
    ∃ j : Box r, threshold m ≤ weight r (coords j) ∧
      (C ^ (∑ i, r i) * cleared a z e).natAbs ≤
        (2 * C.natAbs * (8 * C.natAbs)) ^ (∑ i, r i) * ∏ i, z i ^ (r i - (j i : ℕ)) := by
  let V (j : Box r) := ∏ i, z i ^ (r i - (j i : ℕ))
  let S := univ.filter fun j ↦ a.coeff j ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp a.ne_zero
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image S V hs
  refine ⟨j, a.support j (mem_filter.mp hj).2, ?_⟩
  let D := ∑ i, r i
  have hb : (cleared a z e).natAbs ≤ (8 * C.natAbs) ^ D * (2 ^ D * V j) := by
    apply le_trans _ (Nat.mul_le_mul_right _ a.bound)
    rw [sum_mul, cleared]
    apply (Int.natAbs_sum_le _ _).trans
    refine sum_le_sum fun k _ ↦ ?_
    by_cases h : a.coeff k = 0
    · simp [h]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_prod]
    simp only [Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (chooseProd_bound k e)
      (hmax k (mem_filter.mpr ⟨mem_univ _, h⟩)))
  rw [Int.natAbs_mul, Int.natAbs_pow, mul_pow, mul_pow]
  apply (Nat.mul_le_mul_left _ hb).trans
  unfold V D
  exact le_of_eq (by ring)

private lemma complementary_bound {X : ℝ} (hX : 1 < X) (hr : ∀ i, 0 < r i)
    (hz : ∀ i, 0 < z i) (hup : ∀ i, (z i : ℝ) ^ r i ≤ X ^ (1 + 1 / 100 : ℝ))
    (j : Box r) :
    log (∏ i, (z i : ℝ) ^ (r i - (j i : ℕ))) ≤
      101 / 100 * log X * (m - weight r (coords j)) := by
  have hp (i) : (0 : ℝ) < z i := by exact_mod_cast hz i
  have hm : (m : ℝ) = ∑ _ : Fin m, (1 : ℝ) := by simp
  rw [log_prod (fun i _ ↦ pow_ne_zero _ (hp i).ne'), weight, hm, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hu := log_le_log (pow_pos (hp i) _) (hup i)
  rw [log_pow, log_rpow (zero_lt_one.trans hX)] at hu
  have hj : (j i : ℕ) ≤ r i := Nat.le_of_lt_succ (j i).isLt
  have hri : (0 : ℝ) < r i := by exact_mod_cast hr i
  have hc : (0 : ℝ) ≤ (r i : ℝ) - (j i : ℕ) := sub_nonneg.mpr (by exact_mod_cast hj)
  rw [log_pow, Nat.cast_sub hj, coords]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu hc]

private lemma precision_bound {X : ℝ} (hX : 1 < X) (hr : ∀ i, 0 < r i)
    (hlo : ∀ i, X ≤ (z i : ℝ) ^ r i)
    (hu : ∀ i, 7 / 5 * log (z i) ≤ (u i : ℝ) * log 10)
    (h : Box r) (he : e ≤ coords h) :
    7 / 5 * log X * (weight r (coords h) - weight r e) ≤
      log ((10 : ℝ) ^ (∑ i, u i * ((h i : ℕ) - e i))) := by
  rw [log_pow, Nat.cast_sum, sum_mul, weight, weight, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hi : e i ≤ (h i : ℕ) := he i
  have hri : (0 : ℝ) < r i := by exact_mod_cast hr i
  have hc : (0 : ℝ) ≤ ((h i : ℕ) : ℝ) - e i := sub_nonneg.mpr (by exact_mod_cast hi)
  have hv := log_le_log (zero_lt_one.trans hX) (hlo i)
  rw [log_pow] at hv
  have hp : 7 / 5 * log X ≤ (u i : ℝ) * log 10 * r i := by
    nlinarith [mul_le_mul_of_nonneg_right (hu i) hri.le]
  rw [coords, ← sub_div, Nat.cast_mul, Nat.cast_sub hi, ← mul_div_assoc]
  apply (div_le_iff₀ hri).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp hc]

private lemma strict_gap {X d : ℝ} (hm : 0 < m) (hX : 1 < X) (hd : d ≤ 1 / 100 * log X)
    (he : weight r e < 1 / 100) {h j : Box r}
    (hh : threshold m ≤ weight r (coords h)) (hj : threshold m ≤ weight r (coords j)) :
    d + 101 / 100 * log X * (m - weight r (coords j)) <
      7 / 5 * log X * (weight r (coords h) - weight r e) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold threshold at hh hj
  have ht : 1 / 100 + 101 / 100 * (m - weight r (coords j)) <
      7 / 5 * (weight r (coords h) - weight r e) := by linarith
  linarith [mul_lt_mul_of_pos_left ht (log_pos hX)]

private lemma cutoff (a : Coefficients r l C) (hC : C ≠ 0) (hm : 0 < m)
    {X : ℝ} (hX : 1 < X) (hr : ∀ i, 0 < r i) (hz : ∀ i, 0 < z i)
    (hlo : ∀ i, X ≤ (z i : ℝ) ^ r i) (hup : ∀ i, (z i : ℝ) ^ r i ≤ X ^ (1 + 1 / 100 : ℝ))
    (hu : ∀ i, 7 / 5 * log (z i) ≤ (u i : ℝ) * log 10)
    (hd : ((2 * C.natAbs * (8 * C.natAbs) : ℕ) : ℝ) ^ (∑ i, r i) ≤ X ^ (1 / 100 : ℝ))
    (he : weight r e < 1 / 100) :
    ∃ B : ℕ, (C ^ (∑ i, r i) * cleared a z e).natAbs < 10 ^ B ∧
      ∀ h : Box r, threshold m ≤ weight r (coords h) →
        e ≤ coords h → B ≤ ∑ i, u i * ((h i : ℕ) - e i) := by
  obtain ⟨j, hj, hb⟩ := size_le a z e
  obtain ht := pow_unbounded_of_one_lt (C ^ (∑ i, r i) * cleared a z e).natAbs
    (by decide : 1 < 10)
  refine ⟨Nat.find ht, Nat.find_spec ht, ?_⟩
  intro h hh heh
  apply Nat.find_min' ht
  apply hb.trans_lt
  have hc : 0 < C.natAbs := Int.natAbs_pos.mpr hC
  have hp : (0 : ℝ) < ((2 * C.natAbs * (8 * C.natAbs) : ℕ) : ℝ) ^ (∑ i, r i) := by
    positivity
  have hv : (0 : ℝ) < ∏ i, (z i : ℝ) ^ (r i - (j i : ℕ)) :=
    prod_pos fun i _ ↦ pow_pos (by exact_mod_cast hz i) _
  have hd' := log_le_log hp hd
  rw [log_rpow (zero_lt_one.trans hX)] at hd'
  have hw := (add_le_add le_rfl (complementary_bound hX hr hz hup j)).trans_lt
    (strict_gap hm hX hd' he hh hj)
  rw [← log_mul hp.ne' hv.ne'] at hw
  have hs := hw.trans_le (precision_bound hX hr hlo hu h heh)
  exact_mod_cast (log_lt_log_iff (mul_pos hp hv) (by positivity)).mp hs

private lemma sparse_chain {P : ℕ → ℕ → Prop} (hP : ∀ N, ∃ z ≥ N, ∃ u, P z u)
    (m K N : ℕ) :
    ∃ z u : Fin (m + 1) → ℕ, N ≤ z 0 ∧ Monotone z ∧ (∀ i, P (z i) (u i)) ∧
      ∀ i : Fin m, z i.castSucc ^ K < z i.succ := by
  choose f hf u hu using hP
  let g : ℕ → ℕ := Nat.rec N fun _ b ↦ f b + f b ^ K + 1
  let z (i : Fin (m + 1)) := f (g i)
  have hs (i : Fin m) : z i.castSucc + z i.castSucc ^ K + 1 ≤ z i.succ := hf (g i.succ)
  exact ⟨z, fun i ↦ u (g i), hf N, Fin.monotone_iff_le_succ.mpr (fun i ↦ by
    have := hs i
    omega), fun _ ↦ hu _, fun i ↦ by have := hs i; omega⟩

/-- Let l be positive and C nonzero. Suppose each pair (z,u) in P satisfies
7/5 log z ≤ u log 10. Assume that for every t and B there is an l-th root
of C modulo 10^B agreeing with every such z modulo 10^u when u ≤ t.
Then the first coordinates in P are bounded. -/
public theorem bounded_reciprocal_approximations (hl : 0 < l) (hC : C ≠ 0)
    (P : ℕ → ℕ → Prop)
    (hsize : ∀ z u, P z u → 7 / 5 * log z ≤ (u : ℝ) * log 10)
    (hroot : ∀ t B : ℕ, ∃ Y : ℤ, Y ^ l ≡ C [ZMOD (10 : ℤ) ^ B] ∧
      ∀ z u : ℕ, P z u → u ≤ t → (10 : ℤ) ^ u ∣ Y - z) :
    ∃ N : ℕ, ∀ z u, P z u → z < N := by
  by_contra! hinf
  let n := 5000 * (l + 1)
  have hm : 0 < n + 1 := Nat.zero_lt_succ _
  have hp : ((l + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) * (1 / 100 : ℝ) ^ 2 := by
    unfold n
    push_cast
    linarith
  obtain ⟨δ, Q, R, hδ, _, hQ, hR, hav⟩ :=
    coefficient_avoidance n (1 / 100) (by norm_num) (by norm_num)
  let β := min δ ((n : ℝ) + 1)⁻¹
  have hβ : 0 < β := by unfold β; positivity
  have hnβ : (n : ℝ) * β ≤ 1 := by
    have h : (n : ℝ) * β ≤ (n + 1 : ℝ) * ((n : ℝ) + 1)⁻¹ :=
      mul_le_mul (by linarith) (min_le_right _ _) hβ.le (by positivity)
    rwa [mul_inv_cancel₀ (by positivity)] at h
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / β)
  have hk : 2 ≤ β * K := by rw [mul_comm]; exact ((div_lt_iff₀ hβ).mp hK).le
  let H := 2 * C.natAbs * (8 * C.natAbs)
  have hc : 0 < C.natAbs := Int.natAbs_pos.mpr hC
  have hH : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by unfold H; positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (((H : ℝ) ^ 2) ^ (min δ (1 / 100 : ℝ))⁻¹)
  have hall : ∀ N, ∃ z ≥ N, ∃ u, P z u := by
    intro b
    obtain ⟨z, u, hzu, hzb⟩ := hinf b
    exact ⟨z, hzb, u, hzu⟩
  obtain ⟨z, u, h0, hmono, hP, hchain⟩ := sparse_chain hall n K (max Q N)
  have h2 (i) : 2 ≤ z i :=
    hQ.trans ((le_max_left _ _).trans (h0.trans (hmono (Fin.zero_le i))))
  have hz (i) : 0 < z i := lt_of_lt_of_le (by decide) (h2 i)
  obtain ⟨r, hR', ha, hsep, hmin, hsum, hup⟩ :=
    exists_balanced_degrees z K R δ β (1 / 100) h2 hmono hchain hβ (min_le_left _ _)
      (by norm_num) hnβ hk
  have hr (i) : 0 < r i := hR.trans (hR' i)
  obtain ⟨a⟩ := exists_coefficients hC hm hr hp
  have hz0 : (1 : ℝ) < z 0 := by exact_mod_cast h2 0
  have hh : (H : ℝ) ^ 2 ≤ (z 0 : ℝ) ^ min δ (1 / 100 : ℝ) :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)).mp
      (hN.le.trans (by exact_mod_cast (le_max_right Q N).trans h0))
  -- One bound absorbs both the coefficient height and the extra factors in the shift.
  have habs : ((H ^ (∑ i, r i) : ℕ) : ℝ) ≤
      (z 0 : ℝ) ^ (min δ (1 / 100 : ℝ) * r 0) := by
    rw [Real.rpow_mul_natCast (by positivity)]
    have hn := Nat.pow_le_pow_right hH hsum
    rw [pow_mul] at hn
    exact (show ((H ^ (∑ i, r i) : ℕ) : ℝ) ≤ ((H : ℝ) ^ 2) ^ r 0 by
      exact_mod_cast hn).trans (pow_le_pow_left₀ (by positivity) hh _)
  have hb : (((∑ j, (a.coeff j).natAbs : ℕ) : ℝ)) ≤ (z 0 : ℝ) ^ (δ * r 0) := by
    have hle : 8 * C.natAbs ≤ H := Nat.le_mul_of_pos_left _ (by omega)
    have ht := a.bound.trans (Nat.pow_le_pow_left hle (∑ i, r i))
    exact (Nat.cast_le.mpr ht).trans (habs.trans (Real.rpow_le_rpow_of_exponent_le hz0.le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))))
  let q (i) := (z i : ℚ)⁻¹
  have hden (i) : (q i).den = z i := by simp [q, (hz i).ne']
  obtain ⟨e, he, hne⟩ := hav r q a.coeff a.ne_zero hR'
    (by rw [hden]; exact (le_max_left _ _).trans h0)
    (by simpa only [hden] using hmono) ha hsep
    (by simpa only [hden] using hmin) (by rwa [hden])
  let X := (z 0 : ℝ) ^ r 0
  have hX : 1 < X := one_lt_pow₀ hz0 (hr 0).ne'
  have hlo (i) : X ≤ (z i : ℝ) ^ r i := by unfold X; exact_mod_cast hmin i
  have hd : (H : ℝ) ^ (∑ i, r i) ≤ X ^ (1 / 100 : ℝ) := by
    unfold X
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm ((r 0 : ℕ) : ℝ)]
    push_cast at habs
    exact habs.trans (Real.rpow_le_rpow_of_exponent_le hz0.le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
  obtain ⟨B, hlt, hprec⟩ := cutoff a hC hm hX hr hz hlo hup
    (fun i ↦ hsize _ _ (hP i)) hd (e := e) he
  obtain ⟨Y, hY, hy⟩ := hroot (∑ i, u i) B
  obtain ⟨hnz, hdvd⟩ := shift_divisibility a hl hC hz hne hY
    (fun i ↦ hy _ _ (hP i) (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))) hprec
  have hdvd' := Int.natAbs_dvd_natAbs.mpr hdvd
  rw [Int.natAbs_pow] at hdvd'
  exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hdvd')

end MathlibExt.NumberTheory.NearRepdigit
