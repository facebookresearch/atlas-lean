/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceProphet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.SequentialPostedPriceProphet

/-! ## Two heterogeneous bidders: uniform on `[0, 1]` and uniform on `[0, 2]` -/

/-- Upper ends of the supports. -/
private def hH : Fin 2 → ℝ := ![1, 2]

/-- Uniform densities `1 / h i` on `[0, h i]`. -/
private noncomputable def fH : Fin 2 → ℝ → ℝ := fun i _ => 1 / hH i

private theorem hH_pos : ∀ i, 0 < hH i := by
  intro i
  fin_cases i <;> norm_num [hH]

private theorem fH_cont : ∀ i, ContinuousOn (fH i) (Icc 0 (hH i)) :=
  fun _ => continuousOn_const

private theorem fH_pos : ∀ i, ∀ t ∈ Icc 0 (hH i), 0 < fH i t :=
  fun i _ _ => one_div_pos.2 (hH_pos i)

private theorem fH_one : ∀ i, ∫ t in (0 : ℝ)..hH i, fH i t = 1 := by
  intro i
  simp only [fH, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [(hH_pos i).ne']

/-- The virtual value of the uniform law on `[0, h i]` is `2 t - h i`. -/
private theorem virtualValue_fH (i : Fin 2) (t : ℝ) :
    virtualValue (fH i) 0 (hH i) (fH_one i) t = 2 * t - hH i := by
  unfold virtualValue
  simp only [fH, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [(hH_pos i).ne']
  ring

private theorem fH_reg :
    ∀ i, MonotoneOn (virtualValue (fH i) 0 (hH i) (fH_one i)) (Icc 0 (hH i)) := by
  intro i a _ b _ hab
  rw [virtualValue_fH, virtualValue_fH]
  linarith

private theorem score_fH (i : Fin 2) {z : ℝ} (hz : z ∈ Icc 0 (hH i)) :
    score fH hH fH_one i z = 2 * z - hH i := by
  rw [score_of_mem i hz, virtualValue_fH]

/-! ### The theorem at this law, in both orders -/

-- **Half of every admissible mechanism's revenue**, at the heterogeneous law, in every order.
example (σ : Equiv.Perm (Fin 2)) {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hadm : IsFeasibleBICIR fH hH p x) :
    (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw fH (fun _ => 0) hH))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw fH (fun _ => 0) hH) σ (prophetPrice fH hH fH_one) :=
  half_integral_sum_pay_le_sequentialPostedPriceRevenue hH_pos fH_cont fH_pos fH_reg σ hadm

-- Half of the optimal revenue in both orders: through the admissibility of Myerson's optimal
-- auction in the identity order, and through the optimal-revenue form in the reversed order.
example :
    (∫ t, ∑ i, optimalPay fH hH fH_one t i ∂(Measure.pi (valueLaw fH (fun _ => 0) hH))) / 2 ≤
        sequentialPostedPriceRevenue (valueLaw fH (fun _ => 0) hH) 1 (prophetPrice fH hH fH_one) ∧
      (∫ t, ∑ i, optimalPay fH hH fH_one t i ∂(Measure.pi (valueLaw fH (fun _ => 0) hH))) / 2 ≤
        sequentialPostedPriceRevenue (valueLaw fH (fun _ => 0) hH) (Equiv.swap 0 1)
          (prophetPrice fH hH fH_one) :=
  ⟨half_integral_sum_pay_le_sequentialPostedPriceRevenue hH_pos fH_cont fH_pos fH_reg 1
      (isFeasibleBICIR_optimal hH_pos fH_cont fH_pos fH_reg),
    half_integral_sum_optimalPay_le_sequentialPostedPriceRevenue hH_pos fH_cont fH_pos fH_reg
      (Equiv.swap 0 1)⟩

-- The prophet prices do not depend on the order: the same prices earn half of every admissible
-- mechanism's revenue in every order at once.
example {p x : (Fin 2 → ℝ) → Fin 2 → ℝ} (hadm : IsFeasibleBICIR fH hH p x) :
    ∀ σ : Equiv.Perm (Fin 2),
      (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw fH (fun _ => 0) hH))) / 2 ≤
        sequentialPostedPriceRevenue (valueLaw fH (fun _ => 0) hH) σ (prophetPrice fH hH fH_one) :=
  fun σ => half_integral_sum_pay_le_sequentialPostedPriceRevenue hH_pos fH_cont fH_pos fH_reg σ hadm

-- The existence form: nonnegative prices whose mechanism is admissible, DSIC, individually
-- rational and normalized, with half of every admissible mechanism's revenue.
example (σ : Equiv.Perm (Fin 2)) :
    ∃ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) ∧
      IsFeasibleBICIR fH hH (sequentialPostedPrice σ q).alloc (sequentialPostedPrice σ q).pay ∧
      (sequentialPostedPrice σ q).IsDSIC ∧ (sequentialPostedPrice σ q).IsIndividuallyRational ∧
      (sequentialPostedPrice σ q).IsNormalized ∧
      ∀ p x : (Fin 2 → ℝ) → Fin 2 → ℝ, IsFeasibleBICIR fH hH p x →
        (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw fH (fun _ => 0) hH))) / 2 ≤
          sequentialPostedPriceRevenue (valueLaw fH (fun _ => 0) hH) σ q :=
  exists_sequentialPostedPrice_half_optimalRevenue hH_pos fH_cont fH_pos fH_reg σ

-- The threshold is half the expected maximal virtual prize `E[maxᵢ φᵢ(vᵢ)⁺] / 2`.
example : prophetPrice fH hH fH_one = thresholdPrice fH hH fH_one
    ((∫ t, Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize fH hH fH_one i t)
      ∂(Measure.pi (valueLaw fH (fun _ => 0) hH))) / 2) :=
  prophetPrice_eq_thresholdPrice hH_pos fH_cont fH_pos fH_reg

/-! ### Threshold prices: realized cutoffs and skipped bidders

The cutoffs `1/2` and `3/2` below are illustrative; the prophet cutoff of this law is computed
from the expected maximal prize in the next section. Uniform laws have strictly increasing
virtual values, so flat parts of `φᵢ` are covered by the general cutoff bridge only. -/

/-- For a cutoff `τ` in the range `[-h i, h i]` of the virtual value `2 t - h i`, the threshold
price is its inverse `(τ + h i) / 2`. -/
private theorem thresholdPrice_fH {τ : ℝ} (i : Fin 2) (hlo : -hH i ≤ τ) (hhi : τ ≤ hH i) :
    thresholdPrice fH hH fH_one τ i = (τ + hH i) / 2 := by
  have hz : (τ + hH i) / 2 ∈ Icc 0 (hH i) := ⟨by linarith, by linarith⟩
  apply le_antisymm
  · refine (thresholdPrice_le_iff hH_pos fH_cont fH_pos fH_reg τ i hz).2 ?_
    rw [score_fH i hz]
    linarith
  · by_contra hlt
    push Not at hlt
    have hp0 := thresholdPrice_nonneg (hf1 := fH_one) hH_pos τ i
    have hpz : thresholdPrice fH hH fH_one τ i ∈ Icc 0 (hH i) := ⟨hp0, by linarith [hz.2]⟩
    have hτ := (thresholdPrice_le_iff hH_pos fH_cont fH_pos fH_reg τ i hpz).1 le_rfl
    rw [score_fH i hpz] at hτ
    linarith

/-- A cutoff above `h i` is never reached on `[0, h i]`: bidder `i` is skipped at the
unattainable price `h i + 1`. -/
private theorem thresholdPrice_fH_skip {τ : ℝ} (i : Fin 2) (hτ : hH i < τ) :
    thresholdPrice fH hH fH_one τ i = hH i + 1 :=
  thresholdPrice_of_forall_lt fun v hv => by
    rw [score_fH i hv]
    linarith [hv.2]

-- At the cutoff `1/2` both bidders get a price: `3/4` on `[0, 1]` and `5/4` on `[0, 2]`.
example : thresholdPrice fH hH fH_one (1 / 2) 0 = 3 / 4 ∧
    thresholdPrice fH hH fH_one (1 / 2) 1 = 5 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [thresholdPrice_fH 0 (by norm_num [hH]) (by norm_num [hH])]
    norm_num [hH]
  · rw [thresholdPrice_fH 1 (by norm_num [hH]) (by norm_num [hH])]
    norm_num [hH]

-- At the cutoff `3/2` the bidder on `[0, 1]`, whose virtual value never exceeds `1`, is skipped
-- at the unattainable price `2`, and the bidder on `[0, 2]` gets the price `7/4`.
example : thresholdPrice fH hH fH_one (3 / 2) 0 = 2 ∧
    thresholdPrice fH hH fH_one (3 / 2) 1 = 7 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [thresholdPrice_fH_skip 0 (by norm_num [hH])]
    norm_num [hH]
  · rw [thresholdPrice_fH 1 (by norm_num [hH]) (by norm_num [hH])]
    norm_num [hH]

-- A skipped bidder never buys on the support: its unattainable price exceeds every value.
example (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ℝ) (ht : t 0 ∈ Icc 0 (hH 0)) :
    (sequentialPostedPrice σ fun i => thresholdPrice fH hH fH_one (3 / 2) i).alloc t 0 = 0 := by
  refine sequentialPostedPrice_alloc_of_not_isFirstAcceptor (b := t) (i := 0) fun hacc => ?_
  have h1 := hacc.1
  dsimp only at h1
  rw [thresholdPrice_fH_skip 0 (by norm_num [hH])] at h1
  linarith [ht.2]

/-! ### The prophet prices of this law

The prophet cutoff is `τ = E[maxᵢ φᵢ(vᵢ)⁺] / 2`. Each prize is at most `h i ≤ 2`, so `τ ∈ [0, 1]`
lies in the range of both virtual values: both bidders get a realized price, none is skipped. -/

/-- Every virtual prize at this law is at most `2`. -/
private theorem virtualPrize_fH_le (i : Fin 2) (t : Fin 2 → ℝ) :
    virtualPrize fH hH fH_one i t ≤ 2 := by
  have hc := clampValue_mem (hH_pos i).le (t i)
  have h2 : hH i ≤ 2 := by fin_cases i <;> norm_num [hH]
  have hs : score fH hH fH_one i (t i) = 2 * clampValue (hH i) (t i) - hH i := by
    unfold score
    rw [virtualValue_fH]
  rw [virtualPrize, hs]
  exact max_le (by linarith [hc.2]) (by norm_num)

/-- The prophet cutoff of this law lies in `[0, 1]`. -/
private theorem prophetCutoff_fH_mem :
    (∫ t, Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize fH hH fH_one i t)
      ∂(Measure.pi (valueLaw fH (fun _ => 0) hH))) / 2 ∈ Icc (0 : ℝ) 1 := by
  have : ∀ j, IsProbabilityMeasure (valueLaw fH (fun _ => 0) hH j) := fun j =>
    isProbabilityMeasure_valueLaw (hH_pos j) (fH_cont j) (fH_pos j) (fH_one j)
  have h0 : 0 ≤ ∫ t, Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize fH hH fH_one i t)
      ∂(Measure.pi (valueLaw fH (fun _ => 0) hH)) :=
    integral_nonneg fun t => (le_max_right _ _).trans
      (Finset.le_sup' (fun i => virtualPrize fH hH fH_one i t) (Finset.mem_univ 0))
  have h2 := norm_integral_le_of_norm_le_const (μ := Measure.pi (valueLaw fH (fun _ => 0) hH))
    (f := fun t => Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize fH hH fH_one i t))
    (C := 2) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((le_max_right _ _).trans
        (Finset.le_sup' (fun i => virtualPrize fH hH fH_one i t) (Finset.mem_univ 0)))]
      exact Finset.sup'_le _ _ fun i _ => virtualPrize_fH_le i t)
  rw [Real.norm_eq_abs, abs_of_nonneg h0, probReal_univ, mul_one] at h2
  exact ⟨by linarith, by linarith⟩

-- **The prophet prices are realized cutoffs**: bidder `i` gets the price `(τ + h i) / 2` at the
-- prophet cutoff `τ`, which lies in `[0, 1]` by `prophetCutoff_fH_mem`.
example (i : Fin 2) : prophetPrice fH hH fH_one i =
    ((∫ t, Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize fH hH fH_one i t)
      ∂(Measure.pi (valueLaw fH (fun _ => 0) hH))) / 2 + hH i) / 2 := by
  have hτ := prophetCutoff_fH_mem
  have h1 : 1 ≤ hH i := by fin_cases i <;> norm_num [hH]
  rw [prophetPrice_eq_thresholdPrice hH_pos fH_cont fH_pos fH_reg]
  exact thresholdPrice_fH i (by linarith [hτ.1]) (by linarith [hτ.2])

-- **Why the cutoff must be positive.** At the cutoff `0` the threshold price on `[0, 1]` is the
-- monopoly price `1/2`, so the value `1/4` does not buy; its virtual prize is `0`, which lies in
-- the accept set `[0, ∞)` of the single-threshold rule at cutoff `0`.
example : thresholdPrice fH hH fH_one 0 0 = 1 / 2 ∧ ¬ thresholdPrice fH hH fH_one 0 0 ≤ 1 / 4 ∧
    virtualPrize fH hH fH_one 0 ![1 / 4, 0] = 0 ∧
    virtualPrize fH hH fH_one 0 ![1 / 4, 0] ∈ Ici (0 : ℝ) := by
  have hp : thresholdPrice fH hH fH_one 0 0 = 1 / 2 := by
    rw [thresholdPrice_fH 0 (by norm_num [hH]) (by norm_num [hH])]
    norm_num [hH]
  have hz : (1 / 4 : ℝ) ∈ Icc 0 (hH 0) := by norm_num [hH]
  have h0 : virtualPrize fH hH fH_one 0 ![1 / 4, 0] = 0 := by
    simp only [virtualPrize, Matrix.cons_val_zero]
    rw [score_fH 0 hz]
    norm_num [hH]
  exact ⟨hp, by rw [hp]; norm_num, h0, by rw [h0]; exact mem_Ici.2 le_rfl⟩

/-! ### Ties: a value equal to the price buys, and its prize equals the cutoff -/

-- At the cutoff `1/2`, a first bidder whose value is exactly its price `3/4` buys, in the
-- identity order, and its virtual prize is exactly the cutoff: both rules accept ties.
example :
    IsFirstAcceptor 1 (fun i => thresholdPrice fH hH fH_one (1 / 2) i) ![3 / 4, 2] 0 ∧
      virtualPrize fH hH fH_one 0 ![3 / 4, 2] = 1 / 2 := by
  have hz : (3 / 4 : ℝ) ∈ Icc 0 (hH 0) := by norm_num [hH]
  refine ⟨⟨?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩, ?_⟩
  · dsimp only
    rw [thresholdPrice_fH 0 (by norm_num [hH]) (by norm_num [hH])]
    norm_num [hH]
  · simp only [virtualPrize, Matrix.cons_val_zero]
    rw [score_fH 0 hz]
    norm_num [hH]

-- Both bidders accept, so the order decides who buys: in the reversed order the second bidder
-- (value `2 ≥ 5/4`) is offered first and buys.
example :
    IsFirstAcceptor (Equiv.swap 0 1) (fun i => thresholdPrice fH hH fH_one (1 / 2) i)
      ![3 / 4, 2] 1 := by
  refine ⟨?_, fun j hj => ?_⟩
  · dsimp only
    rw [thresholdPrice_fH 1 (by norm_num [hH]) (by norm_num [hH])]
    norm_num [hH]
  · fin_cases j <;> simp at hj

/-! ## Boundary: no bidders -/

-- With no bidders the optimal revenue is `0`, and the theorem holds with all hypotheses vacuous.
example (f : Fin 0 → ℝ → ℝ) (h : Fin 0 → ℝ) (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1)
    (σ : Equiv.Perm (Fin 0)) :
    ∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) = 0 ∧
    (∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw f (fun _ => 0) h) σ (prophetPrice f h hf1) :=
  ⟨by simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero],
    half_integral_sum_optimalPay_le_sequentialPostedPriceRevenue (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) σ⟩

/-! ## Boundary: the virtual prize ignores negative virtual values -/

-- A value below the monopoly price `1/2` on `[0, 1]` has a negative virtual value and prize `0`.
example : score fH hH fH_one 0 (1 / 4) = -1 / 2 ∧ virtualPrize fH hH fH_one 0 ![1 / 4, 0] = 0 := by
  have hz : (1 / 4 : ℝ) ∈ Icc 0 (hH 0) := by norm_num [hH]
  refine ⟨?_, ?_⟩
  · rw [score_fH 0 hz]
    norm_num [hH]
  · simp only [virtualPrize, Matrix.cons_val_zero]
    rw [score_fH 0 hz]
    norm_num [hH]

end MathlibExtTest.GameTheory.MechanismDesign.SequentialPostedPriceProphet
