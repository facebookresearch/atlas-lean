/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Auction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.NormNum

/-! # Independent uniform values and the ex ante relaxation

* Two independent uniform bidders: every Bayesian incentive-compatible, interim individually
  rational, ex post feasible mechanism earns at most `1/2`.
* The ex ante point `(1/2, 1/2)` is realized by two separate price-`1/2` offers, which are both
  accepted with probability `1/4`.
* Ex post feasibility bounds ex ante, not interim, sale probabilities: for the highest-value
  allocation, the interim sale probabilities at own reports `3/4` sum to `3/2`.
* Negative controls: giving every bidder the item for free is incentive compatible and
  individually rational with ex ante probabilities `(1, 1)`, which are not ex ante feasible;
  for correlated values `U` and `1 - U` with uniform marginals, a mechanism that is ex post
  individually rational and ex post incentive compatible on the support earns `3/4 > 1/2`;
  `valueLaw` clips negative weights, so `integral_valueLaw_eq_intervalIntegral` needs a
  positive weight.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-- Two bidders, uniform on `[0, 1]`. -/
private def unif : Fin 2 → ℝ → ℝ := fun _ _ => 1
private def lo : Fin 2 → ℝ := fun _ => 0
private def hi : Fin 2 → ℝ := fun _ => 1


/-- **Client: every BIC, interim IR, ex post feasible mechanism for two uniform bidders earns
at most `1/2`.** The actual optimum is `5/12` (second price with reserve `1/2`); that value is
not derived here, so this is the relaxation bound only. -/
theorem uniformTwo_revenue_le_half {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw unif lo hi)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw unif lo hi)) p i)
      (interimPayment (Measure.pi (valueLaw unif lo hi)) x i) 0 1)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw unif lo hi)) p i)
      (interimPayment (Measure.pi (valueLaw unif lo hi)) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw unif lo hi)) ≤ 1 / 2 := by
  have hbdd : BddAbove (exAnteValues fun _ : Fin 2 => uniformRevenueCurve) :=
    bddAbove_exAnteValues fun _ => ⟨1 / 4, by
      rintro _ ⟨q, _, rfl⟩; exact uniformRevenueCurve_le q⟩
  have := integral_sum_payment_le_exAnteRevenue_of_regular unif lo hi
    (fun _ => zero_lt_one) (fun _ => continuousOn_const) (fun _ _ _ => zero_lt_one)
    (fun _ => by simp [unif, lo, hi]) hpm hp hfeas hx hIC hIR
    (R := fun _ => uniformRevenueCurve) (fun _ => uniform_isDensityRevenueCurve)
    (fun _ => concaveOn_uniformRevenueCurve) hbdd
  rwa [exAnteRevenue_uniformTwo] at this

-- The relaxation bound `1/2` exceeds the optimal revenue `5/12` quoted above.
example : (5 : ℝ) / 12 < 1 / 2 := by norm_num

/-- **A relaxation is not a mechanism.** Posting price `1/2` to each uniform bidder separately
realizes the ex ante point `(1/2, 1/2)`, but both bidders accept with probability `1/4`, when
two items would be sold. -/
theorem uniformTwo_both_accept :
    (Measure.pi (valueLaw unif lo hi)) (univ.pi fun _ => Ioi (1 / 2)) = 1 / 4 := by
  have : ∀ i, IsProbabilityMeasure (valueLaw unif lo hi i) := fun i =>
    isProbabilityMeasure_valueLaw zero_lt_one continuousOn_const (fun _ _ => zero_lt_one)
      (by simp [unif, lo, hi])
  rw [Measure.pi_pi]
  have h : ∀ i, valueLaw unif lo hi i (Ioi (1 / 2)) = 1 / 2 := by
    intro i
    simp only [valueLaw, unif, lo, hi, ENNReal.ofReal_one]
    rw [withDensity_apply _ measurableSet_Ioi, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_Ioi]
    have : Ioi (1 / 2 : ℝ) ∩ Icc 0 1 = Ioc (1 / 2) 1 := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [this, Real.volume_Ioc]
    norm_num
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [one_div]
  rw [pow_two, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-! ### Ex post feasibility bounds ex ante probabilities, not interim ones -/

private lemma valueLaw_unif (i : Fin 2) :
    valueLaw unif lo hi i = volume.restrict (Icc (0 : ℝ) 1) := by
  simp only [valueLaw, unif, lo, hi, ENNReal.ofReal_one]
  exact withDensity_one

private instance (i : Fin 2) : IsProbabilityMeasure (valueLaw unif lo hi i) :=
  isProbabilityMeasure_valueLaw zero_lt_one continuousOn_const (fun _ _ => zero_lt_one)
    (by simp [unif, lo, hi])

/-- The highest-value allocation (ties unsold). -/
private noncomputable def highest (t : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if t (1 - i) < t i then 1 else 0

private lemma highest_feasible (t : Fin 2 → ℝ) : ∑ i, highest t i ≤ 1 := by
  simp only [Fin.sum_univ_two, highest, sub_zero, sub_self]
  split_ifs with h0 h1 h1
  · exact absurd (h0.trans h1) (lt_irrefl _)
  all_goals norm_num

private lemma interimAlloc_highest (i : Fin 2) :
    interimAlloc (Measure.pi (valueLaw unif lo hi)) highest i (3 / 4) = 3 / 4 := by
  have hj : 1 - i ≠ i := by fin_cases i <;> decide
  have hfun : (fun t : Fin 2 → ℝ => highest (Function.update t i (3 / 4)) i) =
      Set.indicator ((fun t : Fin 2 → ℝ => t (1 - i)) ⁻¹' Iio (3 / 4)) 1 := by
    funext t
    simp only [highest, Function.update_self, Function.update_of_ne hj, Set.indicator,
      mem_preimage, mem_Iio, Pi.one_apply]
  unfold interimAlloc
  rw [hfun, integral_indicator_one ((measurable_pi_apply _) measurableSet_Iio),
    measureReal_def, (measurePreserving_eval (valueLaw unif lo hi) (1 - i)).measure_preimage
      measurableSet_Iio.nullMeasurableSet, valueLaw_unif,
    Measure.restrict_apply measurableSet_Iio]
  have : Iio (3 / 4 : ℝ) ∩ Icc 0 1 = Ico 0 (3 / 4) := by
    ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

-- The highest-value allocation is ex post feasible, yet its interim sale probabilities at the
-- own reports `3/4` sum to `3/2 > 1`.
example : (∀ t, ∑ i, highest t i ≤ 1) ∧
    ∑ i, interimAlloc (Measure.pi (valueLaw unif lo hi)) highest i (3 / 4) = 3 / 2 := by
  refine ⟨highest_feasible, ?_⟩
  simp only [Fin.sum_univ_two, interimAlloc_highest]
  norm_num

/-! ### Negative control: the capacity claim needs ex post feasibility -/

-- Giving each bidder the item for free is incentive compatible and individually rational, but
-- its ex ante sale probabilities `(1, 1)` are not ex ante feasible.
example :
    (∀ i, IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi (valueLaw unif lo hi)) (fun _ _ => (1 : ℝ)) i)
      (interimPayment (Measure.pi (valueLaw unif lo hi)) (fun _ _ => (0 : ℝ)) i) 0 1) ∧
    (∀ i, 0 ≤ truthfulUtility
      (interimAlloc (Measure.pi (valueLaw unif lo hi)) (fun _ _ => (1 : ℝ)) i)
      (interimPayment (Measure.pi (valueLaw unif lo hi)) (fun _ _ => (0 : ℝ)) i) 0) ∧
    ¬ IsExAnteFeasible fun i : Fin 2 =>
      ∫ _t, (fun (_ : Fin 2 → ℝ) (_ : Fin 2) => (1 : ℝ)) _t i
        ∂(Measure.pi (valueLaw unif lo hi)) := by
  refine ⟨fun i s _ t _ => ?_, fun i => ?_, fun h => ?_⟩
  · simp [interimAlloc, interimPayment, truthfulUtility]
  · simp [interimAlloc, interimPayment, truthfulUtility]
  · have := h.2
    norm_num [integral_const, Fin.sum_univ_two] at this

/-! ### Negative control: the bound needs independent values -/

/-- Values `U` and `1 - U` with `U` uniform on `[0, 1]`. -/
private noncomputable def corr : Measure (Fin 2 → ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).map fun u => ![u, 1 - u]

private lemma measurable_pair : Measurable fun u : ℝ => ![u, 1 - u] := by
  refine measurable_pi_iff.2 fun j => ?_
  fin_cases j
  · exact measurable_id
  · exact measurable_const.sub measurable_id

/-- When the two reports sum to one, sell to the higher reporter (bidder `0` at a tie). -/
private noncomputable def corrAlloc (t : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if t 0 + t 1 = 1 ∧ (if i = 0 then t 1 ≤ t 0 else t 0 < t 1) then 1 else 0

/-- The winner pays its own report. -/
private noncomputable def corrPay (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := t i * corrAlloc t i

-- The marginals of the correlated law are the uniform value laws.
example (i : Fin 2) : corr.map (fun t => t i) = valueLaw unif lo hi i := by
  rw [valueLaw_unif, corr, Measure.map_map (measurable_pi_apply i) measurable_pair]
  fin_cases i
  · exact Measure.map_id
  · change (volume.restrict (Icc (0 : ℝ) 1)).map (fun u => 1 - u) = _
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
      (s := Icc (0 : ℝ) 1) measurableSet_Icc
    have hpre : (fun u : ℝ => 1 - u) ⁻¹' Icc 0 1 = Icc 0 1 := by
      ext u; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;>
        linarith [h.1, h.2]
    rw [hpre] at hmp
    exact hmp.map_eq

-- Ex post individual rationality at every profile.
example (t : Fin 2 → ℝ) (i : Fin 2) : 0 ≤ t i * corrAlloc t i - corrPay t i := by
  simp [corrPay]

-- Ex post incentive compatibility on the support: against the other bidder's true value, no
-- report earns more than the truthful utility `0`.
example {t : Fin 2 → ℝ} (ht : t 0 + t 1 = 1) (i : Fin 2) (s : ℝ) :
    t i * corrAlloc (Function.update t i s) i - corrPay (Function.update t i s) i ≤ 0 := by
  fin_cases i <;>
    simp only [corrPay, corrAlloc, Function.update_self, Fin.zero_eta, Fin.mk_one,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), ite_true, ite_false,
      show ¬ ((1 : Fin 2) = 0) by decide] <;>
    split_ifs with h <;> first | (obtain ⟨h1, -⟩ := h; linarith) | simp

-- Its expected revenue under the correlated law is `E[max(U, 1 - U)] = 3/4`, above the ex ante
-- bound `1/2` that the two uniform marginal curves give.
example : ∫ t, ∑ i, corrPay t i ∂corr = 3 / 4 ∧
    exAnteRevenue (fun _ : Fin 2 => uniformRevenueCurve) < 3 / 4 := by
  refine ⟨?_, by rw [exAnteRevenue_uniformTwo]; norm_num⟩
  have hm : Measurable fun t : Fin 2 → ℝ => ∑ i, corrPay t i := by
    refine Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul ?_
    have h01 : Measurable fun t : Fin 2 → ℝ => t 0 + t 1 :=
      (measurable_pi_apply 0).add (measurable_pi_apply 1)
    fin_cases i
    · exact Measurable.ite ((measurableSet_eq_fun h01 measurable_const).inter
        (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)))
        measurable_const measurable_const
    · exact Measurable.ite ((measurableSet_eq_fun h01 measurable_const).inter
        (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)))
        measurable_const measurable_const
  rw [corr, integral_map measurable_pair.aemeasurable hm.aestronglyMeasurable]
  have hpt : ∀ u : ℝ, ∑ i, corrPay ![u, 1 - u] i = max (1 - u) u := by
    intro u
    simp only [Fin.sum_univ_two, corrPay, corrAlloc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_sub_cancel, true_and, ite_true,
      show ¬ ((1 : Fin 2) = 0) by decide, ite_false, max_def]
    split_ifs <;> linarith
  simp only [hpt]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hc : Continuous fun u : ℝ => max (1 - u) u := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ u in (0 : ℝ)..1 / 2, max (1 - u) u = ∫ u in (0 : ℝ)..1 / 2, (1 - u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num)] at hu
    exact max_eq_left (by linarith [hu.2])
  have h2 : ∫ u in (1 / 2 : ℝ)..1, max (1 - u) u = ∫ u in (1 / 2 : ℝ)..1, u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num)] at hu
    exact max_eq_right (by linarith [hu.1])
  rw [h1, h2, intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun u => u)
    (continuous_const.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _), integral_id, integral_id,
    intervalIntegral.integral_const]
  norm_num

/-! ### Negative control: `valueLaw` clips negative weights -/

private def negOne : Fin 2 → ℝ → ℝ := fun _ _ => -1

-- Without positivity the two sides of `integral_valueLaw_eq_intervalIntegral` differ.
example : ∫ _s, (1 : ℝ) ∂(valueLaw negOne lo hi 0) = 0 ∧
    ∫ s in lo 0..hi 0, (1 : ℝ) * negOne 0 s = -1 := by
  have h0 : valueLaw negOne lo hi 0 = 0 := by
    simp only [valueLaw, negOne]
    rw [show (fun _ : ℝ => ENNReal.ofReal (-1)) = 0 from
      funext fun _ => ENNReal.ofReal_of_nonpos (by norm_num), withDensity_zero]
  constructor
  · rw [h0, integral_zero_measure]
  · simp [negOne, lo, hi]
