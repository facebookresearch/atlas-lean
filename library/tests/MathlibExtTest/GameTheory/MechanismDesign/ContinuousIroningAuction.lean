/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ContinuousIroningAuction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Clients of the optimal ironed auction for densities: two bidders with uniform values on
`[0, 1]`, whose virtual value `2t - 1` is its own ironing, and a continuous irregular density
for which the regular virtual-score rule fails and the ironed auction is optimal. -/

namespace MathlibExtTest.GameTheory.MechanismDesign.ContinuousIroningAuction

open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MeasureTheory Set

private theorem uniformTotal (i : Fin 2) :
    ∫ t in (0 : ℝ)..(fun _ : Fin 2 ↦ (1 : ℝ)) i, (fun _ : Fin 2 ↦ fun _ : ℝ ↦ (1 : ℝ)) i t = 1 := by
  norm_num [intervalIntegral.integral_const]

private theorem uniformVirtual (i : Fin 2) (t : ℝ) :
    virtualValue (fun _ ↦ 1) 0 1 (uniformTotal i) t = 2 * t - 1 := by
  simp [virtualValue, intervalIntegral.integral_const]
  ring

/-- The uniform virtual value is its own ironing. -/
theorem uniform_isIronedVirtualValue (i : Fin 2) :
    IsIronedVirtualValue (fun _ ↦ 1) 1 (uniformTotal i) (fun t ↦ 2 * t - 1) := by
  have he : virtualValue (fun _ ↦ 1) 0 1 (uniformTotal i) = fun t ↦ 2 * t - 1 :=
    funext (uniformVirtual i)
  refine ⟨by norm_num, fun _ _ ↦ one_pos, fun _ _ _ _ hab ↦ by linarith, ?_, ?_, ?_⟩
  · intro v _
    rw [he]
  · rw [he]
  · intro v _ hg
    rw [he] at hg
    exact (lt_irrefl _ hg).elim

/-- At the profile `(4/5, 3/10)` the first bidder wins: its ironed value `3/5` is positive and
exceeds `-2/5`. -/
example :
    scoreAlloc (ironedScore (n := 2) (fun _ ↦ 1) fun _ t ↦ 2 * t - 1) ![4 / 5, 3 / 10] =
      ![1, 0] := by
  funext i
  fin_cases i <;>
    norm_num [scoreAlloc, scoreWinAlloc, IsScoreWinner, ironedScore, clampValue,
      Fin.forall_fin_two]

/-- **Optimality on the example.** For two independent uniform bidders, every feasible Bayesian
incentive-compatible, interim individually rational mechanism with integrable payments earns at
most the ironed auction. -/
example {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hadm : IsFeasibleBICIR (fun _ _ ↦ 1) (fun _ ↦ 1) p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fun (_ : Fin 2) _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1))) ≤
      ∫ t, ∑ i, scorePay (ironedScore (n := 2) (fun _ ↦ 1) fun _ t ↦ 2 * t - 1) t i
        ∂(Measure.pi (valueLaw (fun (_ : Fin 2) _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1))) :=
  integral_sum_pay_le_ironedPay (hf1 := uniformTotal) (fun _ ↦ one_pos)
    (fun _ ↦ continuousOn_const) (fun _ _ _ ↦ one_pos) uniform_isIronedVirtualValue hadm

/-! ### A continuous irregular density

The density is `2` on `[0, 7/24]`, falls linearly to `1/2` on `[7/24, 3/8]`, and is `1/2` on
`[3/8, 1]`. It is continuous and positive, but its virtual value falls from `1/12` to `-1/4`
across the kink, so the regular virtual-score rule is not monotone and no payment makes it
incentive compatible. The ironed value `min (2t - 1/2) 0 + max (2t - 1) 0` pools `[1/4, 1/2]`;
the tail inequality is strict exactly on `(1/4, 1/2)`, and the ironed auction is optimal. -/

-- Affine integrands on open intervals suffice: changing an endpoint does not affect the integral.
private theorem affineIntegral {g : ℝ → ℝ} {a b m c : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Ioo a b, g t = m * t + c) :
    IntervalIntegrable g volume a b ∧ ∫ t in a..b, g t =
      m * ((b ^ 2 - a ^ 2) / 2) + c * (b - a) := by
  have hm : Continuous (fun t : ℝ ↦ m * t) := by fun_prop
  have hc : Continuous (fun _ : ℝ ↦ c) := continuous_const
  refine ⟨((hm.add hc).intervalIntegrable a b).congr_uIoo ?_, ?_⟩
  · rw [uIoo_of_le hab]
    intro t ht
    exact (hg t ht).symm
  · rw [intervalIntegral.integral_congr_Ioo_of_le hab hg,
      intervalIntegral.integral_add (hm.intervalIntegrable a b) (hc.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    rw [smul_eq_mul, mul_comm (b - a)]

/-- The kinked density. -/
noncomputable def kinkDensity (t : ℝ) : ℝ := max (1 / 2) (min 2 (2 - 18 * (t - 7 / 24)))

theorem continuous_kinkDensity : Continuous kinkDensity := by
  unfold kinkDensity
  fun_prop

theorem kinkDensity_pos (t : ℝ) : 0 < kinkDensity t :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem kinkDensity_of_le {t : ℝ} (ht : t ≤ 7 / 24) : kinkDensity t = 2 := by
  unfold kinkDensity
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem kinkDensity_of_mem {t : ℝ} (h1 : 7 / 24 ≤ t) (h2 : t ≤ 3 / 8) :
    kinkDensity t = 2 - 18 * (t - 7 / 24) := by
  unfold kinkDensity
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem kinkDensity_of_ge {t : ℝ} (ht : 3 / 8 ≤ t) : kinkDensity t = 1 / 2 := by
  unfold kinkDensity
  rw [max_eq_left (by rw [min_le_iff]; right; linarith)]

/-- The distribution function on `[0, 1]`. -/
theorem kinkCDF {v : ℝ} (hv : 0 ≤ v) :
    (∫ s in (0 : ℝ)..v, kinkDensity s) =
      if v ≤ 7 / 24 then 2 * v else if v ≤ 3 / 8 then 2 * v - 9 * (v - 7 / 24) ^ 2
        else (1 + v) / 2 := by
  have low {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 7 / 24) :=
    affineIntegral (g := kinkDensity) (m := 0) (c := 2) hb (fun s hs ↦ by
      rw [kinkDensity_of_le (hs.2.le.trans hb'), zero_mul, zero_add])
  have mid {b : ℝ} (hb : 7 / 24 ≤ b) (hb' : b ≤ 3 / 8) :=
    affineIntegral (g := kinkDensity) (m := -18) (c := 29 / 4) hb (fun s hs ↦ by
      rw [kinkDensity_of_mem hs.1.le (hs.2.le.trans hb')]; ring)
  have high {a b : ℝ} (ha : 3 / 8 ≤ a) (hab : a ≤ b) :=
    affineIntegral (g := kinkDensity) (m := 0) (c := 1 / 2) hab (fun s hs ↦ by
      rw [kinkDensity_of_ge (ha.trans hs.1.le), zero_mul, zero_add])
  have l₀ := low (b := 7 / 24) (by norm_num) le_rfl
  have m₀ := mid (b := 3 / 8) (by norm_num) le_rfl
  by_cases h1 : v ≤ 7 / 24
  · rw [ite_eq_left h1, (low hv h1).2]
    ring
  rw [ite_eq_right h1]
  by_cases h2 : v ≤ 3 / 8
  · have mv := mid (b := v) (by linarith) h2
    rw [ite_eq_left h2, ← intervalIntegral.integral_add_adjacent_intervals l₀.1 mv.1, l₀.2, mv.2]
    ring
  rw [ite_eq_right h2]
  have hv' := high (a := 3 / 8) (b := v) le_rfl (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals l₀.1 (m₀.1.trans hv'.1),
    ← intervalIntegral.integral_add_adjacent_intervals m₀.1 hv'.1, l₀.2, m₀.2, hv'.2]
  ring

theorem kinkTotal : ∫ t in (0 : ℝ)..1, kinkDensity t = 1 := by
  rw [kinkCDF zero_le_one]
  norm_num

/-- The tail integral of the virtual value, as an identity for every real `v`. For `v ∈ [0, 1]`
its right-hand side is the revenue of posting the price `v`
(`integral_postedPricePayment_mul_density`); outside the support it is not
(`virtualTail_kink_two`). -/
theorem virtualTail_kink (v : ℝ) :
    virtualTail kinkDensity (virtualValue kinkDensity 0 1 kinkTotal) v 1 =
      v * (1 - ∫ s in (0 : ℝ)..v, kinkDensity s) := by
  set F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, kinkDensity s with hFdef
  have hF : ∀ x, HasDerivAt F (kinkDensity x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (continuous_kinkDensity.intervalIntegrable _ _)
      (continuous_kinkDensity.stronglyMeasurableAtFilter _ _) continuous_kinkDensity.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have e : ∀ t, virtualValue kinkDensity 0 1 kinkTotal t * kinkDensity t =
      t * kinkDensity t - (1 - F t) := fun t ↦
    virtualValue_mul_density kinkTotal (kinkDensity_pos t).ne'
  unfold virtualTail
  simp_rw [e]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ x * (F x - 1))
    (fun x _ ↦ by
      have := (hasDerivAt_id' x).mul ((hF x).sub_const 1)
      convert this using 1
      ring)
    (Continuous.intervalIntegrable (by
      exact (continuous_id.mul continuous_kinkDensity).sub (continuous_const.sub hFc)) _ _)]
  have h1 : F 1 = 1 := kinkTotal
  simp only [h1]
  ring

/-- **Control: outside the support.** At `v = 2` the right-hand side of `virtualTail_kink` is
`-1`, while posting the price `2` sells nothing and earns `0`. -/
theorem virtualTail_kink_two :
    virtualTail kinkDensity (virtualValue kinkDensity 0 1 kinkTotal) 2 1 = -1 := by
  rw [virtualTail_kink, kinkCDF (by norm_num)]
  norm_num

/-- The pooled value, as in the step example. -/
noncomputable def kinkIroned (t : ℝ) : ℝ := min (2 * t - 1 / 2) 0 + max (2 * t - 1) 0

theorem kinkIroned_zero {t : ℝ} (hl : 1 / 4 ≤ t) (hr : t ≤ 1 / 2) : kinkIroned t = 0 := by
  unfold kinkIroned
  rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero]

/-- The tail integral of the ironed value, piece by piece. -/
theorem virtualTail_kinkIroned {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    virtualTail kinkDensity kinkIroned v 1 =
      if v ≤ 1 / 4 then v - 2 * v ^ 2 else if v ≤ 1 / 2 then 1 / 8 else (v - v ^ 2) / 2 := by
  unfold virtualTail
  have lo {a : ℝ} (h₁ : a ≤ 1 / 4) :=
    affineIntegral (g := fun t ↦ kinkIroned t * kinkDensity t) (m := 4) (c := -1) h₁ (fun t ht ↦ by
      rw [kinkDensity_of_le (by linarith [ht.2]), kinkIroned, min_eq_left (by linarith [ht.2]),
        max_eq_right (by linarith [ht.2])]
      ring)
  have mid {a b : ℝ} (h₀ : 1 / 4 ≤ a) (hab : a ≤ b) (h₁ : b ≤ 1 / 2) :=
    affineIntegral (g := fun t ↦ kinkIroned t * kinkDensity t) (m := 0) (c := 0) hab
      (fun t ht ↦ by
        rw [kinkIroned_zero (by linarith [ht.1]) (by linarith [ht.2])]
        ring)
  have hi {a : ℝ} (h₀ : 1 / 2 ≤ a) (h₁ : a ≤ 1) :=
    affineIntegral (g := fun t ↦ kinkIroned t * kinkDensity t) (m := 1) (c := -1 / 2) h₁
      (fun t ht ↦ by
        rw [kinkDensity_of_ge (by linarith [ht.1]), kinkIroned, min_eq_right (by linarith [ht.1]),
          max_eq_left (by linarith [ht.1])]
        ring)
  have m₀ := mid (a := 1 / 4) (b := 1 / 2) le_rfl (by norm_num) le_rfl
  have h₀ := hi (a := 1 / 2) le_rfl (by norm_num)
  by_cases h1 : v ≤ 1 / 4
  · have lv := lo (a := v) h1
    rw [ite_eq_left h1, ← intervalIntegral.integral_add_adjacent_intervals lv.1 (m₀.1.trans h₀.1),
      ← intervalIntegral.integral_add_adjacent_intervals m₀.1 h₀.1, lv.2, m₀.2, h₀.2]
    ring
  rw [ite_eq_right h1]
  by_cases h2 : v ≤ 1 / 2
  · have mv := mid (a := v) (b := 1 / 2) (by linarith) h2 le_rfl
    rw [ite_eq_left h2, ← intervalIntegral.integral_add_adjacent_intervals mv.1 h₀.1, mv.2, h₀.2]
    ring
  rw [ite_eq_right h2, (hi (a := v) (by linarith) hv.2).2]
  ring

/-- The tail gap of the ironed value. -/
theorem kink_gap {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    virtualTail kinkDensity kinkIroned v 1 -
        virtualTail kinkDensity (virtualValue kinkDensity 0 1 kinkTotal) v 1 =
      if v ≤ 1 / 4 then 0 else if v ≤ 7 / 24 then 2 * (v - 1 / 4) ^ 2
        else if v ≤ 3 / 8 then 1 / 8 - v * (1 - 2 * v + 9 * (v - 7 / 24) ^ 2)
          else if v ≤ 1 / 2 then (v - 1 / 2) ^ 2 / 2 else 0 := by
  rw [virtualTail_kinkIroned hv, virtualTail_kink, kinkCDF hv.1]
  by_cases h1 : v ≤ 1 / 4
  · rw [ite_eq_left h1, ite_eq_left (by linarith : v ≤ 7 / 24), ite_eq_left h1]
    ring
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : v ≤ 7 / 24
  · rw [ite_eq_left (by linarith : v ≤ 1 / 2), ite_eq_left h2, ite_eq_left h2]
    ring
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : v ≤ 3 / 8
  · rw [ite_eq_left (by linarith : v ≤ 1 / 2), ite_eq_left h3, ite_eq_left h3]
    ring
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : v ≤ 1 / 2
  · rw [ite_eq_left h4, ite_eq_left h4]
    ring
  rw [ite_eq_right h4, ite_eq_right h4]
  ring

/-- On the kink, the tail gap is positive. -/
private theorem kink_gap_mid {v : ℝ} (h1 : 7 / 24 ≤ v) (h2 : v ≤ 3 / 8) :
    0 < 1 / 8 - v * (1 - 2 * v + 9 * (v - 7 / 24) ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)]

/-- The pooled value is an ironed virtual value of the kinked density. -/
theorem kink_isIronedVirtualValue : IsIronedVirtualValue kinkDensity 1 kinkTotal kinkIroned := by
  refine ⟨by norm_num, fun t _ ↦ kinkDensity_pos t, ?_, ?_, ?_, ?_⟩
  · intro x _ y _ hxy
    unfold kinkIroned
    exact add_le_add (min_le_min (by linarith) le_rfl) (max_le_max (by linarith) le_rfl)
  · intro v hv
    apply sub_nonneg.mp
    rw [kink_gap hv]
    split_ifs with h1 h2 h3 h4
    · exact le_rfl
    · positivity
    · exact (kink_gap_mid (by linarith) h3).le
    · positivity
    · exact le_rfl
  · apply sub_eq_zero.mp
    rw [kink_gap ⟨le_rfl, zero_le_one⟩]
    norm_num
  · intro v hv hg
    have hp := sub_pos.mpr hg
    rw [kink_gap hv] at hp
    have hl : 1 / 4 < v := by
      by_contra! hn
      rw [ite_eq_left hn] at hp
      exact lt_irrefl 0 hp
    have hr : v < 1 / 2 := by
      by_contra! hn
      rw [ite_eq_right (by linarith : ¬ v ≤ 1 / 4), ite_eq_right (by linarith : ¬ v ≤ 7 / 24),
        ite_eq_right (by linarith : ¬ v ≤ 3 / 8)] at hp
      rcases eq_or_lt_of_le hn with he | he
      · subst he
        norm_num at hp
      · rw [ite_eq_right (not_le.mpr he)] at hp
        exact lt_irrefl 0 hp
    refine ⟨min (v - 1 / 4) (1 / 2 - v), lt_min (sub_pos.mpr hl) (sub_pos.mpr hr), ?_⟩
    intro t _ ht
    have h₁ : min (v - 1 / 4) (1 / 2 - v) ≤ v - 1 / 4 := min_le_left _ _
    have h₂ : min (v - 1 / 4) (1 / 2 - v) ≤ 1 / 2 - v := min_le_right _ _
    rw [kinkIroned_zero (by linarith only [(abs_lt.mp ht).1, h₁])
      (by linarith only [(abs_lt.mp ht).2, h₂]), kinkIroned_zero hl.le hr.le]

/-- The virtual value is `1/12` just before the kink and `-1/4` just after it. -/
theorem virtualValue_kink :
    virtualValue kinkDensity 0 1 kinkTotal (7 / 24) = 1 / 12 ∧
      virtualValue kinkDensity 0 1 kinkTotal (3 / 8) = -1 / 4 := by
  constructor
  · rw [virtualValue, kinkCDF (by norm_num), ite_eq_left (by norm_num), kinkDensity_of_le le_rfl]
    norm_num
  · rw [virtualValue, kinkCDF (by norm_num), ite_eq_right (by norm_num), ite_eq_left le_rfl,
      kinkDensity_of_ge le_rfl]
    norm_num

/-- **The density is not regular.** Its virtual value is not nondecreasing on `[0, 1]`. -/
theorem not_monotoneOn_virtualValue_kink :
    ¬ MonotoneOn (virtualValue kinkDensity 0 1 kinkTotal) (Icc 0 1) := by
  intro h
  have := h (by norm_num [mem_Icc] : (7 / 24 : ℝ) ∈ Icc 0 1)
    (by norm_num [mem_Icc] : (3 / 8 : ℝ) ∈ Icc 0 1) (by norm_num)
  rw [virtualValue_kink.1, virtualValue_kink.2] at this
  norm_num at this

/-- **Regular scoring fails.** Selling exactly to the values with positive virtual value, as the
regular optimal rule does, sells at `7/24` but not at `3/8`, so no payment rule makes it
incentive compatible. -/
theorem not_isIncentiveCompatibleOn_regularScore (P : ℝ → ℝ) :
    ¬ IsIncentiveCompatibleOn
      (fun t ↦ if 0 < virtualValue kinkDensity 0 1 kinkTotal t then (1 : ℝ) else 0) P 0 1 := by
  intro h
  have := h.allocation_monotoneOn (by norm_num [mem_Icc] : (7 / 24 : ℝ) ∈ Icc 0 1)
    (by norm_num [mem_Icc] : (3 / 8 : ℝ) ∈ Icc 0 1) (by norm_num)
  simp only [virtualValue_kink.1, virtualValue_kink.2] at this
  norm_num at this

/-- **One bidder.** Every incentive-compatible, individually rational mechanism with allocation
probabilities in `[0, 1]` earns at most `1/8`. The bound is the expected revenue `r (1 - F r)` of
the posted price `r = 1/2` (`integral_postedPricePayment_mul_density`), the right end of the pooled
interval, where the ironed value turns positive and the tail gap vanishes. -/
theorem kink_revenue_le_postedPrice_half {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 1)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P 0) :
    ∫ t in (0 : ℝ)..1, P t * kinkDensity t ≤ 1 / 8 := by
  refine (kink_isIronedVirtualValue.integral_payment_mul_density_le_postedPrice
    continuous_kinkDensity.continuousOn (r := 1 / 2) (by norm_num [mem_Icc])
    (fun t _ ht ↦ by unfold kinkIroned; rw [max_eq_right (by linarith)]; simp)
    (fun t _ ht ↦ by
      unfold kinkIroned
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      linarith)
    (by
      have := kink_gap (v := 1 / 2) (by norm_num [mem_Icc])
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
        ite_eq_left le_rfl] at this
      norm_num at this
      linarith) hIC hQ hU).trans_eq ?_
  rw [integral_postedPricePayment_mul_density (by norm_num [mem_Icc])
    continuous_kinkDensity.continuousOn kinkTotal, kinkCDF (by norm_num),
    ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]
  norm_num

/-- **Two bidders.** With independent kinked values, the ironed auction earns at least as much
as every feasible Bayesian incentive-compatible, interim individually rational mechanism with
integrable payments. -/
example {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hadm : IsFeasibleBICIR (fun _ ↦ kinkDensity) (fun _ ↦ 1) p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fun (_ : Fin 2) ↦ kinkDensity) (fun _ ↦ 0)
      (fun _ ↦ 1))) ≤
      ∫ t, ∑ i, scorePay (ironedScore (n := 2) (fun _ ↦ 1) fun _ ↦ kinkIroned) t i
        ∂(Measure.pi (valueLaw (fun (_ : Fin 2) ↦ kinkDensity) (fun _ ↦ 0) (fun _ ↦ 1))) :=
  integral_sum_pay_le_ironedPay (hf1 := fun _ ↦ kinkTotal) (fun _ ↦ one_pos)
    (fun _ ↦ continuous_kinkDensity.continuousOn) (fun _ t _ ↦ kinkDensity_pos t)
    (fun _ ↦ kink_isIronedVirtualValue) hadm

/-- The ironed auction for two kinked bidders belongs to the benchmark class. -/
example : IsFeasibleBICIR (fun (_ : Fin 2) ↦ kinkDensity) (fun _ ↦ 1)
    (scoreAlloc (ironedScore (n := 2) (fun _ ↦ 1) fun _ ↦ kinkIroned))
    (scorePay (ironedScore (n := 2) (fun _ ↦ 1) fun _ ↦ kinkIroned)) :=
  isFeasibleBICIR_ironedAuction (hf1 := fun _ ↦ kinkTotal) (fun _ ↦ one_pos)
    (fun _ ↦ continuous_kinkDensity.continuousOn) (fun _ t _ ↦ kinkDensity_pos t)
    (fun _ ↦ kink_isIronedVirtualValue)

end MathlibExtTest.GameTheory.MechanismDesign.ContinuousIroningAuction
