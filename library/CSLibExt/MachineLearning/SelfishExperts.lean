/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PolynomialWeights
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Experts who choose what they report

A forecaster predicts outcomes $0$ or $1$ from the reports of $K \ge 1$ experts, each a probability
$p \in [0, 1]$ of the outcome $1$. Every weight starts at $1$ and is multiplied after each round by
$1 - \eta (p - y)^2$, where $y$ is the outcome and $0 < \eta < 1$. The forecaster predicts $1$ when
half the total weight is at most the weighted sum of the reports, and $0$ otherwise. An expert that
wants a large weight may report something other than its belief. For this update the honest report
has the largest expected factor, because the Brier score is strictly proper, while for the update
by the absolute error $|p - y|$ it need not (tests); in substance, this incentive question is that
of Roughgarden and Schrijvers. What does the forecaster lose?

* `card_mistakes_mul_log_le`: in $T$ rounds the forecaster makes $M$ mistakes with
  $M \log \frac{1}{1 - \eta/4} \le L \log \frac{1}{1 - \eta} + \log K$ for every expert, $L$
  being the expert's total squared error.
* `card_mistakes_sharp`: one expert reporting $1/2$ against the outcomes $0$ makes the forecaster
  err in every round while its squared error is $1/4$ per round, so no bound $M \le cL + C$ with
  $c < 4$ holds for every horizon.
* `log_ratio_bounds`: the factor $\log \frac{1}{1 - \eta} / \log \frac{1}{1 - \eta/4}$ of the
  bound lies between $4$ and $4/(1 - \eta)$, and tends to $4$ as $\eta$ decreases to $0$.

**Reading.** For a small $\eta$ the forecaster makes at most about $4$ times as many mistakes as the
squared error of any expert, plus $\log K / \log \frac{1}{1 - \eta/4}$; the factor $4$ cannot be
lowered.

## References

* T. Roughgarden and O. Schrijvers, *Online prediction with selfish experts*, Advances in Neural
  Information Processing Systems 30 (2017).
-/

@[expose] public section

open Finset Filter Topology
open Cslib.MachineLearning.PolynomialWeights

namespace Cslib.MachineLearning.SelfishExperts

/-! ### The mistake bound -/

-- The squared error of a report in `[0, 1]` for an outcome `0` or `1` lies in `[0, 1]`.
private theorem sq_error_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (y : Fin 2) :
    0 ≤ (p - ((y : ℕ) : ℝ)) ^ 2 ∧ (p - ((y : ℕ) : ℝ)) ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := hp
  refine ⟨sq_nonneg _, ?_⟩
  have hy : ((y : ℕ) : ℝ) = 0 ∨ ((y : ℕ) : ℝ) = 1 := by fin_cases y <;> simp
  rcases hy with h | h <;> rw [h] <;> nlinarith

-- One factor of a weight: `ℓ log (1 - η) ≤ log (1 - η ℓ)` for `ℓ ∈ [0, 1]`, by concavity.
private theorem mul_log_le_log {η ℓ : ℝ} (hη1 : η < 1) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ℓ * Real.log (1 - η) ≤ Real.log (1 - η * ℓ) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos)
    (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < 1 - η)) (by linarith : 0 ≤ 1 - ℓ) hℓ0
    (by ring : 1 - ℓ + ℓ = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  calc ℓ * Real.log (1 - η) ≤ Real.log ((1 - ℓ) * 1 + ℓ * (1 - η)) := h
    _ = Real.log (1 - η * ℓ) := by ring_nf

/-- **For a finite set of $K \ge 1$ experts with reports in $[0, 1]$ and $0 < \eta < 1$, the
forecaster that updates by the squared error makes at most
$(L \log \frac{1}{1 - \eta} + \log K) / \log \frac{1}{1 - \eta/4}$ mistakes.** Let $K \ge 1$
experts, finitely many, report in rounds $t = 0, 1, \dots$ probabilities $p_t(j) \in [0, 1]$ of the
outcome $1$, the outcomes $y_t$ being $0$ or $1$. Every weight starts at $1$ and is multiplied after
round $t$ by $1 - \eta (p_t(j) - y_t)^2$, with $0 < \eta < 1$. In round $t$ the forecaster predicts
$1$ when half the total weight is at most the weighted sum of the reports, and $0$ otherwise. Then
for every horizon $T$ and every expert $e$, the number $M$ of rounds $t < T$ with a wrong prediction
satisfies
$$M \log \frac{1}{1 - \eta/4} \le L_e \log \frac{1}{1 - \eta} + \log K,$$
where $L_e = \sum_{t < T} (p_t(e) - y_t)^2$ is the total squared error of $e$.

Source: in substance T. Roughgarden and O. Schrijvers, *Online prediction with selfish experts*,
Advances in Neural Information Processing Systems 30 (2017), for mistake bounds of this kind with a
constant factor. Derived here: this bound against the squared error, with its constants. -/
theorem card_mistakes_mul_log_le {K : Type*} [Fintype K] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {p : ℕ → K → ℝ} (hp : ∀ t e, p t e ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Fin 2) (T : ℕ) (e : K) :
    let w := weight η (fun t j => (p t j - ((y t : ℕ) : ℝ)) ^ 2)
    (#{t ∈ range T | (if 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j then 1 else 0) ≠ y t} : ℝ) *
        Real.log (1 / (1 - η / 4)) ≤
      (∑ t ∈ range T, (p t e - ((y t : ℕ) : ℝ)) ^ 2) * Real.log (1 / (1 - η)) +
        Real.log (Fintype.card K) := by
  intro w
  set ℓ : ℕ → K → ℝ := fun t j => (p t j - ((y t : ℕ) : ℝ)) ^ 2 with hℓdef
  have hℓ : ∀ t j, 0 ≤ ℓ t j ∧ ℓ t j ≤ 1 := fun t j => sq_error_mem (hp t j) (y t)
  have hηℓ : ∀ t j, η * ℓ t j < 1 := fun t j => by nlinarith [hℓ t j]
  have hwpos : ∀ t j, 0 < w t j := fun t j => weight_pos (fun s _ k => hηℓ s k) j
  set W : ℕ → ℝ := fun t => ∑ j, w t j
  have hWpos : ∀ t, 0 < W t := fun t => sum_pos (fun j _ => hwpos t j) ⟨e, mem_univ e⟩
  set mis : ℕ → Prop := fun t =>
    (if 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j then (1 : Fin 2) else 0) ≠ y t
  -- one round
  have hstep : ∀ t, W (t + 1) = W t - η * ∑ j, w t j * ℓ t j := by
    intro t
    have hW0 : (∑ j, weight η ℓ t j) ≠ 0 := (hWpos t).ne'
    have h := sum_weight_succ η ℓ t hW0
    simp only [polynomialWeights, div_mul_eq_mul_div, ← sum_div] at h
    change ∑ j, weight η ℓ (t + 1) j = (∑ j, weight η ℓ t j) - η * ∑ j, weight η ℓ t j * ℓ t j
    rw [h]
    field_simp
  have hy01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hmis : ∀ t, mis t → W t / 4 ≤ ∑ j, w t j * ℓ t j := by
    intro t ht
    simp only [mis] at ht
    rcases hy01 (y t) with h | h
    · -- outcome `0`: the forecaster predicted `1`
      have hc : 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j := by
        by_contra hc
        simp only [hc, ↓reduceIte] at ht
        exact ht h.symm
      have hj : ∀ j, w t j * (p t j - 1 / 4) ≤ w t j * ℓ t j := fun j => by
        refine mul_le_mul_of_nonneg_left ?_ (hwpos t j).le
        simp only [ℓ, h, Fin.val_zero, Nat.cast_zero, sub_zero]
        nlinarith [sq_nonneg (p t j - 1 / 2)]
      have hs := sum_le_sum fun j (_ : j ∈ univ) => hj j
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hs
      simp only [W]
      linarith
    · -- outcome `1`: the forecaster predicted `0`
      have hc : ¬ 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j := by
        intro hc
        simp only [hc, ↓reduceIte] at ht
        exact ht h.symm
      have hj : ∀ j, w t j * (1 - p t j - 1 / 4) ≤ w t j * ℓ t j := fun j => by
        refine mul_le_mul_of_nonneg_left ?_ (hwpos t j).le
        simp only [ℓ, h, Fin.val_one, Nat.cast_one]
        nlinarith [sq_nonneg (p t j - 1 / 2)]
      have hs := sum_le_sum fun j (_ : j ∈ univ) => hj j
      simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul] at hs
      simp only [W]
      push Not at hc
      linarith
  have hnn : ∀ t, 0 ≤ ∑ j, w t j * ℓ t j := fun t =>
    sum_nonneg fun j _ => mul_nonneg (hwpos t j).le (hℓ t j).1
  -- the total weight after `T` rounds
  have hW : ∀ n, W n ≤ Fintype.card K * (1 - η / 4) ^ #{t ∈ range n | mis t} := by
    intro n
    induction n with
    | zero => simp [W, w, weight]
    | succ n ih =>
      rw [hstep, range_add_one, filter_insert]
      by_cases hn : mis n
      · simp only [hn, ↓reduceIte]
        rw [card_insert_of_notMem (by simp), pow_succ]
        have := hmis n hn
        have h4 : (0 : ℝ) ≤ 1 - η / 4 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right ih h4]
      · simp only [hn, ↓reduceIte]
        nlinarith [hnn n]
  -- the weight of expert `e`
  have hlog_e : (∑ t ∈ range T, ℓ t e) * Real.log (1 - η) ≤ Real.log (w T e) := by
    rw [show w T e = ∏ t ∈ range T, (1 - η * ℓ t e) from weight_eq_prod _ _ _ _,
      Real.log_prod (fun t _ => (sub_pos.2 (hηℓ t e)).ne'), sum_mul]
    exact sum_le_sum fun t _ => mul_log_le_log hη1 (hℓ t e).1 (hℓ t e).2
  have hle : w T e ≤ W T := single_le_sum (fun j _ => (hwpos T j).le) (mem_univ e)
  have hK : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨e⟩
  have h4 : (0 : ℝ) < 1 - η / 4 := by linarith
  have hlogW : Real.log (W T) ≤ Real.log (Fintype.card K) +
      #{t ∈ range T | mis t} * Real.log (1 - η / 4) := by
    calc Real.log (W T) ≤ Real.log (Fintype.card K * (1 - η / 4) ^ #{t ∈ range T | mis t}) :=
          Real.log_le_log (hWpos T) (hW T)
      _ = _ := by rw [Real.log_mul hK.ne' (pow_pos h4 _).ne', Real.log_pow]
  have hlw := Real.log_le_log (hwpos T e) hle
  have h1 : Real.log (1 / (1 - η / 4)) = -Real.log (1 - η / 4) := by rw [one_div, Real.log_inv]
  have h2 : Real.log (1 / (1 - η)) = -Real.log (1 - η) := by rw [one_div, Real.log_inv]
  rw [h1, h2]
  change (#{t ∈ range T | mis t} : ℝ) * -Real.log (1 - η / 4) ≤
    (∑ t ∈ range T, ℓ t e) * -Real.log (1 - η) + Real.log (Fintype.card K)
  linarith

/-! ### The factor 4 is sharp -/

/-- **For every real $\eta$, one expert reporting $1/2$ against the outcomes $0$ makes the
forecaster err in every round, so the factor $4$ cannot be lowered.** For every real $\eta$, let one
expert report $1/2$ in every round, let every outcome be $0$, and run the forecaster that multiplies
the weight by $1 - \eta (p - y)^2$ and predicts $1$ when half the total weight is at most the
weighted sum of the reports. In the first $T$ rounds it makes $M_T = T$ mistakes, and the expert's
squared error is $L_T = T/4$. Hence if $M_T \le c L_T + C$ for every horizon $T$, then $c \ge 4$.

Source: derived here. -/
theorem card_mistakes_sharp (η : ℝ) :
    let p : ℕ → Fin 1 → ℝ := fun _ _ => 1 / 2
    let y : ℕ → Fin 2 := fun _ => 0
    let w := weight η (fun t j => (p t j - ((y t : ℕ) : ℝ)) ^ 2)
    let M : ℕ → ℕ := fun T =>
      #{t ∈ range T | (if 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j then 1 else 0) ≠ y t}
    let L : ℕ → ℝ := fun T => ∑ t ∈ range T, (p t 0 - ((y t : ℕ) : ℝ)) ^ 2
    (∀ T, M T = T ∧ L T = T / 4) ∧ ∀ c C : ℝ, (∀ T, (M T : ℝ) ≤ c * L T + C) → 4 ≤ c := by
  intro p y w M L
  have hML : ∀ T, M T = T ∧ L T = T / 4 := by
    intro T
    refine ⟨?_, ?_⟩
    · have : ∀ t ∈ range T,
          (if 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j then (1 : Fin 2) else 0) ≠ y t := by
        intro t _
        have hc : 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j := by
          simp only [p, ← sum_mul]
          linarith
        simp only [hc, ↓reduceIte, y]
        decide
      simp only [M, filter_true_of_mem this, card_range]
    · simp only [L, p, y, Fin.val_zero, Nat.cast_zero, sub_zero, sum_const, card_range,
        nsmul_eq_mul]
      ring
  refine ⟨hML, fun c C h => ?_⟩
  by_contra hc
  push Not at hc
  -- for a long enough horizon the mistakes exceed `c` times the loss plus `C`
  obtain ⟨T, hT⟩ := exists_nat_gt (C / (1 - c / 4))
  have hpos : 0 < 1 - c / 4 := by linarith
  have h1 := h T
  rw [(hML T).1, (hML T).2] at h1
  rw [div_lt_iff₀ hpos] at hT
  nlinarith

/-- **For $0 < \eta < 1$, the factor of the mistake bound lies between $4$ and $4/(1 - \eta)$, and
it tends to $4$ as $\eta$ decreases to $0$.** For $0 < \eta < 1$,
$$4 \le \log \frac{1}{1 - \eta} \Big/ \log \frac{1}{1 - \eta/4} \le \frac{4}{1 - \eta},$$
and the ratio tends to $4$ as $\eta$ decreases to $0$.

Source: derived here. -/
theorem log_ratio_bounds :
    (∀ η ∈ Set.Ioo (0 : ℝ) 1, 4 ≤ Real.log (1 / (1 - η)) / Real.log (1 / (1 - η / 4)) ∧
      Real.log (1 / (1 - η)) / Real.log (1 / (1 - η / 4)) ≤ 4 / (1 - η)) ∧
    Tendsto (fun η => Real.log (1 / (1 - η)) / Real.log (1 / (1 - η / 4))) (𝓝[>] 0) (𝓝 4) := by
  have hb : ∀ η ∈ Set.Ioo (0 : ℝ) 1, 4 ≤ Real.log (1 / (1 - η)) / Real.log (1 / (1 - η / 4)) ∧
      Real.log (1 / (1 - η)) / Real.log (1 / (1 - η / 4)) ≤ 4 / (1 - η) := by
    rintro η ⟨h0, h1⟩
    have h4 : (0 : ℝ) < 1 - η / 4 := by linarith
    have h1' : (0 : ℝ) < 1 - η := by linarith
    rw [one_div, Real.log_inv, one_div, Real.log_inv]
    -- `η / 4 ≤ -log (1 - η / 4)`
    have hlb : η / 4 ≤ -Real.log (1 - η / 4) := by
      have := Real.log_le_sub_one_of_pos h4
      linarith
    have hbpos : 0 < -Real.log (1 - η / 4) := by linarith
    -- `-log (1 - η) ≤ η / (1 - η)`
    have hub : -Real.log (1 - η) ≤ η / (1 - η) := by
      have := Real.one_sub_inv_le_log_of_pos h1'
      have e : 1 - (1 - η)⁻¹ = -(η / (1 - η)) := by field_simp; ring
      linarith
    -- `4 log (1 - η / 4) ≥ log (1 - η)`, by Bernoulli's inequality
    have hber : 1 - η ≤ (1 - η / 4) ^ 4 := by
      have := one_add_mul_le_pow (a := -(η / 4)) (by linarith) 4
      norm_num at this ⊢
      linarith
    have h4b : 4 * -Real.log (1 - η / 4) ≤ -Real.log (1 - η) := by
      have := Real.log_le_log h1' hber
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    refine ⟨(le_div_iff₀ hbpos).2 (by linarith), (div_le_iff₀ hbpos).2 ?_⟩
    calc -Real.log (1 - η) ≤ η / (1 - η) := hub
      _ = 4 / (1 - η) * (η / 4) := by field_simp
      _ ≤ 4 / (1 - η) * -Real.log (1 - η / 4) :=
          mul_le_mul_of_nonneg_left hlb (by positivity)
  refine ⟨hb, ?_⟩
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hlim : Tendsto (fun η : ℝ => 4 / (1 - η)) (𝓝[>] 0) (𝓝 4) := by
    have hc : ContinuousAt (fun η : ℝ => 4 / (1 - η)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have := hc.tendsto
    simp only [sub_zero, div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hev.mono fun η h => (hb η h).1) (hev.mono fun η h => (hb η h).2)

end Cslib.MachineLearning.SelfishExperts
