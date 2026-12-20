/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.QuantileRankPrice
public import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueBayes

import Mathlib.Tactic.Linarith

/-! # Bulow–Klemperer for nonnegative raw-regular laws

For independent bidders with a common nonnegative law and a concave raw revenue curve,
no-reserve Vickrey with one extra bidder earns at least the revenue of every feasible Bayesian
incentive-compatible, interim individually rational mechanism in the stated class. Neither
absolute continuity nor a finite first moment is required. The revenue comparison is in
expectation and need not be strict. This version of the independent-private-value
Bulow–Klemperer theorem (Bulow and Klemperer 1996; Roughgarden, CS364A Lecture 6,
Theorem 4.1) uses raw regularity and allows atoms, laws without a density, and infinite
means. It does not automatically extend the compact-report mechanism class: it requires
integrable payment slices at every nonnegative report and incentive compatibility for
almost every true type against every such report.

## References

* J. Bulow and P. Klemperer, "Auctions versus negotiations", *American Economic Review* 86(1)
  (1996), 180–194, Section II.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
  Lecture 6, Theorem 4.1 (the independent-private-value, single-item comparison).
-/

@[expose] public section

open MeasureTheory Set Filter Finset
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (quantileLaw rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

section GeneralRevenue

open MathlibExt.GameTheory.MechanismDesign.SingleParameter
  (interimAlloc interimPayment truthfulUtility)
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

local notation "law" m => Measure.pi (fun _ : Fin m => ν)
local notation "quantiles" m => Measure.pi (fun _ : Fin m => quantileLaw)

/-- **Admissible mechanisms with nonnegative reports.** For `m` bidders, write `P` for the
product of `m` copies of `ν`. An allocation `p` and payment rule `x` satisfy these conditions:

* Each `t ↦ p t i` is measurable. At every profile, `0 ≤ p t i ≤ 1` and `∑ i, p t i ≤ 1`.
* Each `t ↦ x t i` is integrable under `P`, as is `t ↦ x (Function.update t i s) i` for every
  nonnegative report `s`.
* For each bidder and `ν`-almost every true type, truthful reporting gives at least the interim
  utility of **every** nonnegative report against truthful others (Bayesian incentive
  compatibility). A condition holding only almost everywhere in type–report pairs is weaker.
* For each bidder and `ν`-almost every true type, truthful interim utility is nonnegative
  (interim individual rationality).

The incentive and participation conditions use the interim allocations and payments under `P`.
The law and regularity hypotheses of the revenue comparison are separate from this structure. -/
structure IsRawAdmissible (ν : Measure ℝ) (m : ℕ) (p x : (Fin m → ℝ) → Fin m → ℝ) : Prop where
  measurable_alloc : ∀ i, Measurable fun t => p t i
  alloc_mem : ∀ t i, p t i ∈ Set.Icc (0 : ℝ) 1
  sum_alloc_le : ∀ t, ∑ i, p t i ≤ 1
  integrable_pay : ∀ i, Integrable (fun t => x t i) (Measure.pi fun _ : Fin m => ν)
  integrable_pay_update : ∀ i s, 0 ≤ s → Integrable (fun t => x (Function.update t i s) i)
    (Measure.pi fun _ : Fin m => ν)
  bic : ∀ i, ∀ᵐ t ∂ν, ∀ s, 0 ≤ s →
    t * interimAlloc (Measure.pi fun _ : Fin m => ν) p i s -
      interimPayment (Measure.pi fun _ : Fin m => ν) x i s ≤
    truthfulUtility (interimAlloc (Measure.pi fun _ : Fin m => ν) p i)
      (interimPayment (Measure.pi fun _ : Fin m => ν) x i) t
  ir : ∀ i, ∀ᵐ t ∂ν, 0 ≤ truthfulUtility (interimAlloc (Measure.pi fun _ : Fin m => ν) p i)
    (interimPayment (Measure.pi fun _ : Fin m => ν) x i) t

private theorem IsRawAdmissible.fallback {m : ℕ} {p x : (Fin m → ℝ) → Fin m → ℝ}
    (h : IsRawAdmissible ν m p x) (h0 : ν (Set.Iio 0) = 0) :
    IsRawAdmissible ν (m+1) (fallbackAlloc p) (fallbackPay x) := by
  have hn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]
    have he : {t : ℝ | ¬ 0 ≤ t} = Set.Iio 0 := by ext t; exact not_le
    rw [he]
    exact h0
  have hf (t : Fin (m+1) → ℝ) : 0 ≤ 1 - ∑ i, p (Fin.init t) i :=
    sub_nonneg.mpr (h.sum_alloc_le (Fin.init t))
  refine ⟨?_, ?_, fun t => (sum_fallbackAlloc p t).le, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [fallbackAlloc_last]
      exact measurable_const.sub
        (Finset.measurable_sum _ fun i _ => (h.measurable_alloc i).comp measurable_init)
    · simp only [fallbackAlloc_castSucc]
      exact (h.measurable_alloc i).comp measurable_init
  · intro t j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [fallbackAlloc_last]
      exact ⟨hf t, sub_le_self _ (Finset.sum_nonneg fun i _ => (h.alloc_mem (Fin.init t) i).1)⟩
    · simpa only [fallbackAlloc_castSucc] using h.alloc_mem (Fin.init t) i
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [fallbackPay_last]; exact integrable_zero _ _ _
    · simpa only [fallbackPay_castSucc] using integrable_comp_init ν (h.integrable_pay i)
  · intro j s hs
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [fallbackPay_last]; exact integrable_zero _ _ _
    · simp only [fallbackPay_castSucc, Fin.init_update_castSucc]
      exact integrable_comp_init ν (h.integrable_pay_update i s hs)
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact ae_of_all _ fun t s _ => by
        simp only [truthfulUtility, interimAlloc_fallbackAlloc_last,
          interimPayment_fallbackPay_last, le_rfl]
    · filter_upwards [hn, h.bic i] with t ht0 ht
      intro s hs
      simp only [truthfulUtility, interimAlloc_fallbackAlloc_castSucc ν h.measurable_alloc,
        interimPayment_fallbackPay_castSucc ν i s
          (h.integrable_pay_update i s hs).aestronglyMeasurable,
        interimPayment_fallbackPay_castSucc ν i t
          (h.integrable_pay_update i t ht0).aestronglyMeasurable]
      exact ht s hs
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · filter_upwards [hn] with t ht
      simp only [truthfulUtility, interimAlloc_fallbackAlloc_last,
        interimPayment_fallbackPay_last, sub_zero]
      exact mul_nonneg ht (integral_nonneg hf)
    · filter_upwards [hn, h.ir i] with t ht0 ht
      simpa only [truthfulUtility, interimAlloc_fallbackAlloc_castSucc ν h.measurable_alloc,
        interimPayment_fallbackPay_castSucc ν i t
          (h.integrable_pay_update i t ht0).aestronglyMeasurable] using ht

private theorem reflectedSlope_coord {m : ℕ} (h0 : ν (Set.Iio 0) = 0) (hr : IsRegular ν)
    {p : (Fin m → ℝ) → Fin m → ℝ} (hm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) :
    let s := rightSlope (revenueCurve ν)
    let f (q : ℝ) := quantilePrice ν (1-q)
    let b (t : Fin m → ℝ) (j : Fin m) := f (t j)
    Integrable (fun t => s (1-t i) * p (b t) i) (quantiles m) ∧
    (∫ t, s (1-t i) * p (b t) i ∂(quantiles m)) =
       ∫ q, s q * interimAlloc (law m) p i (quantilePrice ν q) ∂quantileLaw := by
  dsimp only
  let s := rightSlope (revenueCurve ν)
  let f (q : ℝ) := quantilePrice ν (1-q)
  let b (t : Fin m → ℝ) (j : Fin m) := f (t j)
  have hmap := map_reflected_profile ν h0 m
  have hi := (measurePreserving_eval (fun _ : Fin m => quantileLaw) i).integrable_comp_of_integrable
    (reflectedSlope_integrable ν h0 hr)
  have ha : AEStronglyMeasurable (fun t => p (b t) i) (quantiles m) :=
    ((hm i).comp_aemeasurable hmap.2).aestronglyMeasurable
  have hf : Integrable (fun t => s (1-t i) * p (b t) i) (quantiles m) := by
    have hi' : Integrable (fun t : Fin m → ℝ => s (1-t i)) (quantiles m) := hi
    have H := hi'.bdd_mul ha (c := 1) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp (b t) i).1]
      exact (hp (b t) i).2)
    simpa only [mul_comm] using H
  refine ⟨hf, ?_⟩
  change (∫ t, s (1-t i) * p (b t) i ∂(quantiles m)) = _
  rw [SingleParameter.integral_eq_integral_integral_update _ i hf]
  have he (q : ℝ) : (fun t => s (1 - Function.update t i q i) * p (b (Function.update t i q)) i) =
      fun t => s (1-q) * p (Function.update (b t) i (f q)) i := by
    funext t
    rw [Function.update_self]
    congr 2
    funext j
    by_cases hj : j = i
    · subst j; simp [b]
    · simp [b, Function.update_of_ne hj]
  simp_rw [he, integral_const_mul]
  have hslice (q : ℝ) : (∫ t, p (Function.update (b t) i (f q)) i ∂(quantiles m)) =
      interimAlloc (law m) p i (f q) := by
    unfold interimAlloc
    have hm' : Measurable (fun t : Fin m → ℝ => p (Function.update t i (f q)) i) :=
      (hm i).comp measurable_update_left
    conv_rhs => rw [← hmap.1, integral_map hmap.2 hm'.aestronglyMeasurable]
  simp_rw [hslice]
  exact reflect_integral (fun q => s q * interimAlloc (law m) p i (quantilePrice ν q))

private theorem rawRevenue_le_of_alwaysSell (h0 : ν (Set.Iio 0) = 0) (hr : IsRegular ν)
    (n : ℕ) {p x : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    (hM : IsRawAdmissible ν (n + 2) p x) (hsell : ∀ t, ∑ i, p t i = 1) :
    (∫ t, ∑ i, x t i ∂(law (n + 2))) ≤ ∫ t, vickreyPrice t ∂(law (n + 2)) := by
  let r := revenueCurve ν
  let s := rightSlope r
  let b (t : Fin (n + 2) → ℝ) (j : Fin (n + 2)) := quantilePrice ν (1-t j)
  let g (t : Fin (n + 2) → ℝ) := s (1 - t (vickreyWinner t))
  have hcoord := reflectedSlope_coord h0 hr hM.measurable_alloc hM.alloc_mem
  have hinteg : Integrable g (quantiles (n + 2)) := by
    have H : Integrable (fun t : Fin (n + 2) → ℝ => ∑ j,
        s (1-t j) * (QuasilinearMechanism.vickrey (n + 2)).alloc t j) (quantiles (n + 2)) := by
      apply integrable_finsetSum
      intro j _
      have hm := measurePreserving_eval (fun _ : Fin (n + 2) => quantileLaw) j
      have hi := hm.integrable_comp_of_integrable (reflectedSlope_integrable ν h0 hr)
      have hb := hi.bdd_mul (measurable_vickrey_alloc j).aestronglyMeasurable (c := 1)
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (vickrey_alloc_mem t j).1]
          exact (vickrey_alloc_mem t j).2)
      simpa only [mul_comm, Function.comp_apply] using hb
    exact H.congr (ae_of_all _ (sum_mul_vickrey_alloc (fun q => s (1-q))))
  have hpt : (∫ t, ∑ i, s (1-t i) * p (b t) i ∂(quantiles (n + 2))) ≤
      ∫ t, g t ∂(quantiles (n + 2)) := by
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => (hcoord j).1) hinteg ?_
    filter_upwards [unitRank_ae_Ioo n] with t ht
    have H (j) : s (1-t j) ≤ g t := by
      change _ ≤ s (1-t (vickreyWinner t))
      apply antitoneOn_rightSlope_Ioo hr
      · exact ⟨sub_pos.mpr (ht (vickreyWinner t)).2, sub_lt_self _ (ht (vickreyWinner t)).1⟩
      · exact ⟨sub_pos.mpr (ht j).2, sub_lt_self _ (ht j).1⟩
      · linarith [vickreyWinner_max t j]
    calc
      _ ≤ ∑ j, g t * p (b t) j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (H j) (hM.alloc_mem _ j).1
      _ = g t := by rw [← mul_sum, hsell, mul_one]
  have hsingle (i : Fin (n + 2)) : (∫ t, x t i ∂(law (n + 2))) ≤
      limitAtZero r + ∫ t, s (1-t i) * p (b t) i ∂(quantiles (n + 2)) := by
    rw [(hcoord i).2,
      SingleParameter.integral_eq_integral_integral_update _ i (hM.integrable_pay i)]
    simpa only [quantileLaw, mul_one, r, interimPayment] using
      integral_payment_le_virtualRevenue_ae h0 hr (hM.bic i)
      (ae_of_all _ (interimAlloc_mem_Icc _ hM.measurable_alloc hM.alloc_mem i))
      (hM.ir i) (integrable_integral_update _ i (hM.integrable_pay i)) zero_le_one
      (ae_of_all _ fun t => (interimAlloc_mem_Icc _ hM.measurable_alloc hM.alloc_mem i t).2)
  rw [integral_finsetSum _ fun i _ => hM.integrable_pay i]
  calc
    _ ≤ ∑ i, (limitAtZero r + ∫ t, s (1-t i) * p (b t) i ∂(quantiles (n + 2))) :=
      sum_le_sum fun i _ => hsingle i
    _ = ((n : ℝ)+2) * limitAtZero r +
        ∫ t, ∑ i, s (1-t i) * p (b t) i ∂(quantiles (n + 2)) := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_ofNat, integral_finsetSum _ fun i _ => (hcoord i).1]
    _ ≤ ((n : ℝ)+2) * limitAtZero r + ∫ t, g t ∂(quantiles (n + 2)) := by linarith
    _ = _ := by
      rw [integral_vickreyPrice_eq_rawSlope ν h0 hr n]
      exact congrArg _ (integral_highest_rawSlope ν h0 hr n)

/-- **One extra bidder bounds the mechanism's expected revenue.** Let `ν` be a probability law
on `ℝ` with `ν (Iio 0) = 0`, whose raw revenue curve `q ↦ q * quantilePrice ν q` is concave on
`(0, 1]`. For any number `n` of bidders and any allocation and payment rules `(p, x)` satisfying
`IsRawAdmissible ν n`, the expected total payment under `n` independent draws from `ν` is at most
the expected `vickreyPrice` in the no-reserve second-price auction with `n + 1` independent draws
from the same law. This is an inequality of expectations, not of payments at every profile.
It permits equality and does not assume a density or a finite marginal mean.

Source: J. Bulow and P. Klemperer, "Auctions versus negotiations", *American Economic Review*
86(1) (1996), 180–194, Section II; T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford
University, Fall 2013, Lecture 6, Theorem 4.1. These are sources for the competition comparison;
here the law assumption is raw quantile-curve concavity and the mechanism class has the
nonnegative report and integrability conditions in `IsRawAdmissible`. -/
theorem raw_bulowKlemperer {n : ℕ} (h0 : ν (Set.Iio 0) = 0) (hr : IsRegular ν)
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hM : IsRawAdmissible ν n p x) :
    (∫ t, ∑ i, x t i ∂(law n)) ≤ ∫ t, vickreyPrice t ∂(law (n+1)) := by
  cases n with
  | zero => simp [vickreyPrice_fin_one]
  | succ n =>
    rw [← integral_sum_fallbackPay ν hM.integrable_pay]
    exact rawRevenue_le_of_alwaysSell h0 hr n (hM.fallback h0) (sum_fallbackAlloc p)

end GeneralRevenue

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
