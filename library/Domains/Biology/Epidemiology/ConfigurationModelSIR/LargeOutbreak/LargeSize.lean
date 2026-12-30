/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Asymptotics
public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Constants
public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.RateMatrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large outbreaks, for large graphs

Above threshold, for fixed constants (`OutbreakConstants`), the numerical conditions of
`lower_bound_of_numerics` hold for all large `n`. This gives a lower bound that does not depend on
`n` (`eventually_lower_bound`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

variable {d : (n : ℕ) → Fin n → ℕ} {x₀ : (n : ℕ) → Fin n → Fin 3} {p : ℕ → ℝ}
  {αS αR lam μ μS μR β ρ : ℝ}

private theorem eventually_le_mul_of_tendsto_div {f : ℕ → ℝ} {l u : ℝ}
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 l)) (hlu : l < u) :
    ∀ᶠ n : ℕ in atTop, f n ≤ n * u := by
  filter_upwards [h.eventually_lt_const hlu, eventually_gt_atTop 0] with n hn hn0
  have : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ this] at hn
  linarith

private theorem sum_freeDeg_high {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) (M : ℕ) :
    ∑ i with i ∉ lowSet (Sigma.fst : HalfEdge d → Fin n) x₀ M,
      (freeDeg (Sigma.fst : HalfEdge d → Fin n) univ i : ℝ) = highDegreeSum d x₀ M := by
  rw [highDegreeSum, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [freeDeg_fst_univ]

private theorem sum_freeDeg_state {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) (c : Fin 3) :
    ∑ i with x₀ i = c, (freeDeg (Sigma.fst : HalfEdge d → Fin n) univ i : ℝ) =
      degreeSum d x₀ c := by
  rw [degreeSum, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [freeDeg_fst_univ]

section Numerics

-- The limit equation of the middle phase.
private theorem mul_hI_eq (hβ : 0 < β) (hρ : 0 ≤ ρ) (hμ : μ = αS * lam + μR) (t : ℝ) :
    β / (ρ + β) * hI αS μ μR β ρ p t =
      t ^ 2 * μ - t * (μR + ρ / (ρ + β) * (αS * lam)) - β / (ρ + β) * hS αS p t := by
  have h : ρ + β ≠ 0 := by positivity
  rw [hI, hμ]
  field_simp
  ring

private theorem sum_le_hS (hp : ∀ k, 0 ≤ p k) (hαS : 0 ≤ αS)
    (hsum : Summable fun k : ℕ => (k : ℝ) * p k) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (M : ℕ) :
    ∑ k ∈ range (M + 1), (k : ℝ) * (t ^ k * (αS * p k)) ≤ hS αS p t := by
  have h2 : Summable fun k : ℕ => (k : ℝ) * p k * t ^ k :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hp k)) (pow_nonneg h0 k))
      (fun k => mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg k) (hp k))
        (pow_le_one₀ h0 h1)) hsum
  have h3 := h2.sum_le_tsum (range (M + 1)) fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hp k)) (pow_nonneg h0 k)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hαS)
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

private theorem sum_le_vS (hp : ∀ k, 0 ≤ p k) (hαS : 0 ≤ αS) (hsum : Summable p) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (M : ℕ) : ∑ k ∈ range (M + 1), t ^ k * (αS * p k) ≤ vS αS p t := by
  have h2 : Summable fun k : ℕ => p k * t ^ k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hp k) (pow_nonneg h0 k))
      (fun k => mul_le_of_le_one_right (hp k) (pow_le_one₀ h0 h1)) hsum
  have h3 := h2.sum_le_tsum (range (M + 1)) fun k _ => mul_nonneg (hp k) (pow_nonneg h0 k)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hαS)
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

-- The condition of the middle phase, for one graph size.
private theorem middle_phase (hβ : 0 < β) (hρ : 0 ≤ ρ) (hp : ∀ k, 0 ≤ p k) (hαS : 0 ≤ αS)
    (hsum : Summable fun k : ℕ => (k : ℝ) * p k) (hμ : μ = αS * lam + μR)
    {n N T ε τ a b c₁ : ℝ} {M : ℕ} (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (ha : 0 < a)
    (hb1 : b ≤ 1) (hb0 : 0 ≤ b) (hτ : τ ≤ β / (ρ + β) * c₁)
    (hc₁ : ∀ t ∈ Set.Icc a b, c₁ ≤ hI αS μ μR β ρ p t)
    (hετ : 2 * ε * (1 + ∑ k ∈ range (M + 1), (k : ℝ)) ≤ τ / 4)
    (hT : 1 / n + T / n + |N / n - μ| < τ / 2) (t : ℝ) (hat : a < t) (htb : t ^ 2 * N ≤ b ^ 2 * N) :
    t * (n * (μR + ρ / (ρ + β) * (αS * lam) + ε) + n * ε) + 1 +
      ∑ k ∈ range (M + 1), β / (ρ + β) * (k * (t ^ k * (n * (αS * p k + ε) + n * ε))) + T <
        t ^ 2 * N := by
  have ht0 : 0 < t := ha.trans hat
  have htb' : t ≤ b := by
    have h1 := le_of_mul_le_mul_right htb hN
    exact le_of_sq_le_sq h1 hb0
  have ht1 : t ≤ 1 := htb'.trans hb1
  have hq0 : 0 ≤ β / (ρ + β) := by positivity
  have hq1 : β / (ρ + β) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h1 := hc₁ t ⟨hat.le, htb'⟩
  have h2 := mul_hI_eq (p := p) hβ hρ hμ t
  have h3 := sum_le_hS hp hαS hsum ht0.le ht1 M
  set q := β / (ρ + β) with hq
  set A := μR + ρ / (ρ + β) * (αS * lam) with hA
  set Sk := ∑ k ∈ range (M + 1), (k : ℝ) with hSk
  have h4 : ∑ k ∈ range (M + 1), q * (k * (t ^ k * (n * (αS * p k + ε) + n * ε))) ≤
      n * (q * hS αS p t) + n * (2 * ε * Sk) := by
    calc ∑ k ∈ range (M + 1), q * (k * (t ^ k * (n * (αS * p k + ε) + n * ε)))
        = n * (q * ∑ k ∈ range (M + 1), (k : ℝ) * (t ^ k * (αS * p k))) +
          n * (2 * ε * ∑ k ∈ range (M + 1), q * (k * t ^ k)) := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hq0) hn.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn.le)
          refine sum_le_sum fun k _ => ?_
          have h5 : (k : ℝ) * t ^ k ≤ k := mul_le_of_le_one_right (Nat.cast_nonneg k)
            (pow_le_one₀ ht0.le ht1)
          have h6 : (0 : ℝ) ≤ k * t ^ k := by positivity
          calc q * (k * t ^ k) ≤ 1 * (k * t ^ k) := mul_le_mul_of_nonneg_right hq1 h6
            _ ≤ k := by linarith
  have h5 : t ^ 2 * μ - |N / n - μ| ≤ t ^ 2 * (N / n) := by
    have h6 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
    have h7 : -|N / n - μ| ≤ N / n - μ := neg_abs_le _
    have h8 : 0 ≤ |N / n - μ| := abs_nonneg _
    have h9 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have h6 : q * c₁ ≤ q * hI αS μ μR β ρ p t := mul_le_mul_of_nonneg_left h1 hq0
  have h7 : t * (n * (A + ε) + n * ε) ≤ n * (t * A) + n * (2 * ε) := by
    have : n * ε * t ≤ n * ε * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
    linarith
  have h8 : 1 + T = n * (1 / n + T / n) := by field_simp
  have h9 : N = n * (N / n) := by field_simp
  have hτ0 : 0 < τ := by
    have h10 : 0 ≤ Sk := sum_nonneg fun k _ => Nat.cast_nonneg k
    have h11 : 0 < 2 * ε * (1 + Sk) := by positivity
    linarith
  have h10 : n * (t * A + 2 * ε + q * hS αS p t + 2 * ε * Sk + (1 / n + T / n)) <
      n * (t ^ 2 * (N / n)) := by
    refine mul_lt_mul_of_pos_left ?_ hn
    linarith
  calc _ ≤ n * (t * A) + n * (2 * ε) + (n * (q * hS αS p t) + n * (2 * ε * Sk)) + (1 + T) := by
        linarith
    _ = n * (t * A + 2 * ε + q * hS αS p t + 2 * ε * Sk + (1 / n + T / n)) := by rw [h8]; ring
    _ < n * (t ^ 2 * (N / n)) := h10
    _ = t ^ 2 * N := by rw [h9]; field_simp

-- The condition at the end, for one graph size.
private theorem end_phase (hp : ∀ k, 0 ≤ p k) (hαS : 0 ≤ αS) (hsum : Summable p)
    {n T ε τ a s₀ : ℝ} {M : ℕ} (hn : 0 < n) (hε : 0 < ε) (ha : 0 < a) (ha1 : a ≤ 1)
    (hτ0 : 0 < τ) (hτ : τ ≤ s₀ - vS αS p a)
    (hετ : 2 * ε * (M + 1) ≤ τ / 4) (hT : T / n < τ / 2) :
    ∑ k ∈ range (M + 1), a ^ k * (n * (αS * p k + ε) + n * ε) + T ≤ n * s₀ := by
  have h1 := sum_le_vS hp hαS hsum ha.le ha1 M
  have h2 : ∑ k ∈ range (M + 1), a ^ k * (n * (αS * p k + ε) + n * ε) ≤
      n * vS αS p a + n * (2 * ε * (M + 1)) := by
    calc ∑ k ∈ range (M + 1), a ^ k * (n * (αS * p k + ε) + n * ε)
        = n * ∑ k ∈ range (M + 1), a ^ k * (αS * p k) +
          n * (2 * ε * ∑ k ∈ range (M + 1), a ^ k) := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left h1 hn.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn.le)
          calc ∑ k ∈ range (M + 1), a ^ k ≤ ∑ _k ∈ range (M + 1), (1 : ℝ) :=
                sum_le_sum fun k _ => pow_le_one₀ ha.le ha1
            _ = M + 1 := by simp
  have h3 : T = n * (T / n) := by field_simp
  have h4 : n * (vS αS p a + 2 * ε * (M + 1) + T / n) ≤ n * s₀ :=
    mul_le_mul_of_nonneg_left (by linarith) hn.le
  rw [h3]
  linarith

end Numerics

/-! ### The numerical conditions for large `n` -/

section Eventually

variable (hcond : Conditions d x₀ p αS 0 αR lam μ μS 0 μR ρ)

include hcond

private theorem eventually_early {L A b : ℝ} {f : ℕ → ℝ} {M₁ M₂ : ℕ}
    (h : A * μ + L * (αS * (lam - ∑ k ∈ range (M₂ + 1), (k : ℝ) * p k) + M₂ * ((1 - b ^ 2) * μ)) <
      ∑ k ∈ range (M₁ + 1), f k * (k * (αS * p k - (1 - b ^ 2) * μ))) :
    ∀ᶠ n : ℕ in atTop, A * Fintype.card (HalfEdge (d n)) + 1 +
      L * (∑ i with i ∉ lowSet (Sigma.fst : HalfEdge (d n) → Fin n) (x₀ n) M₂,
        (freeDeg (Sigma.fst : HalfEdge (d n) → Fin n) univ i : ℝ) +
          M₂ * ((1 - b ^ 2) * Fintype.card (HalfEdge (d n)))) ≤
      ∑ k ∈ range (M₁ + 1), f k * (k * (suscDeg (Sigma.fst : HalfEdge (d n) → Fin n) k (x₀ n) -
        (1 - b ^ 2) * Fintype.card (HalfEdge (d n)))) := by
  have h1 : Tendsto (fun n : ℕ => (A * (Fintype.card (HalfEdge (d n)) / n) + 1 / n +
      L * (highDegreeSum (d n) (x₀ n) M₂ / n +
        M₂ * ((1 - b ^ 2) * (Fintype.card (HalfEdge (d n)) / n)))) -
      ∑ k ∈ range (M₁ + 1), f k * (k * ((numSDeg (d n) (x₀ n) k : ℝ) / n -
        (1 - b ^ 2) * (Fintype.card (HalfEdge (d n)) / n)))) atTop
      (𝓝 ((A * μ + 0 + L * (αS * (lam - ∑ k ∈ range (M₂ + 1), (k : ℝ) * p k) +
        M₂ * ((1 - b ^ 2) * μ))) -
        ∑ k ∈ range (M₁ + 1), f k * (k * (αS * p k - (1 - b ^ 2) * μ)))) :=
    (((hcond.tendsto_card.const_mul _).add tendsto_one_div_atTop_nhds_zero_nat).add
      (((hcond.tendsto_highDegreeSum M₂).add
        ((hcond.tendsto_card.const_mul _).const_mul _)).const_mul _)).sub
      (tendsto_finsetSum _ fun k _ => (((hcond.tendsto_numSDeg k).sub
        (hcond.tendsto_card.const_mul _)).const_mul _).const_mul _)
  filter_upwards [h1.eventually_lt_const (show _ < (0 : ℝ) by linarith), eventually_gt_atTop 0]
    with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  simp only [sum_freeDeg_high, suscDeg_fst]
  have h2 := mul_lt_mul_of_pos_left hn hn0'
  rw [mul_zero, mul_sub, mul_sum] at h2
  have h3 : (n : ℝ) * (A * (Fintype.card (HalfEdge (d n)) / n) + 1 / n +
      L * (highDegreeSum (d n) (x₀ n) M₂ / n +
        M₂ * ((1 - b ^ 2) * (Fintype.card (HalfEdge (d n)) / n)))) =
      A * Fintype.card (HalfEdge (d n)) + 1 + L * (highDegreeSum (d n) (x₀ n) M₂ +
          M₂ * ((1 - b ^ 2) * Fintype.card (HalfEdge (d n)))) := by
    field_simp
  have h4 : ∑ k ∈ range (M₁ + 1), (n : ℝ) * (f k * (k * ((numSDeg (d n) (x₀ n) k : ℝ) / n -
        (1 - b ^ 2) * (Fintype.card (HalfEdge (d n)) / n)))) =
      ∑ k ∈ range (M₁ + 1), f k * (k * (numSDeg (d n) (x₀ n) k -
        (1 - b ^ 2) * Fintype.card (HalfEdge (d n)))) := by
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [h3, h4] at h2
  linarith

private theorem eventually_first_stage {c : ℝ} {k₀ : ℕ} (K : ℕ)
    (h : c * μ < k₀ * (αS * p k₀)) :
    ∀ᶠ n : ℕ in atTop, c * Fintype.card (HalfEdge (d n)) + 2 * K * k₀ ≤
      k₀ * suscDeg (Sigma.fst : HalfEdge (d n) → Fin n) k₀ (x₀ n) := by
  have h1 : Tendsto (fun n : ℕ => c * (Fintype.card (HalfEdge (d n)) / n : ℝ) +
      2 * K * k₀ * (1 / (n : ℝ)) - k₀ * ((numSDeg (d n) (x₀ n) k₀ : ℝ) / n)) atTop
      (𝓝 (c * μ + 2 * K * k₀ * 0 - k₀ * (αS * p k₀))) :=
    ((hcond.tendsto_card.const_mul _).add
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)).sub
        ((hcond.tendsto_numSDeg k₀).const_mul _)
  filter_upwards [h1.eventually_lt_const (show _ < (0 : ℝ) by linarith), eventually_gt_atTop 0]
    with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [suscDeg_fst]
  have h2 := mul_lt_mul_of_pos_left hn hn0'
  have h3 : (n : ℝ) * (c * (Fintype.card (HalfEdge (d n)) / n : ℝ) +
      2 * K * k₀ * (1 / (n : ℝ)) - k₀ * ((numSDeg (d n) (x₀ n) k₀ : ℝ) / n)) =
      c * Fintype.card (HalfEdge (d n)) + 2 * K * k₀ - k₀ * numSDeg (d n) (x₀ n) k₀ := by
    field_simp
  rw [h3, mul_zero] at h2
  linarith

private theorem eventually_middle {M : ℕ} {τ : ℝ}
    (h : αS * (lam - ∑ k ∈ range (M + 1), (k : ℝ) * p k) < τ / 2) :
    ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) + (highDegreeSum (d n) (x₀ n) M : ℝ) / n +
      |(Fintype.card (HalfEdge (d n)) : ℝ) / n - μ| < τ / 2 := by
  have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ) + (highDegreeSum (d n) (x₀ n) M : ℝ) / n +
      |(Fintype.card (HalfEdge (d n)) : ℝ) / n - μ|) atTop
      (𝓝 (0 + αS * (lam - ∑ k ∈ range (M + 1), (k : ℝ) * p k) + |μ - μ|)) :=
    (tendsto_one_div_atTop_nhds_zero_nat.add (hcond.tendsto_highDegreeSum M)).add
      (hcond.tendsto_card.sub tendsto_const_nhds).abs
  rw [sub_self, abs_zero, zero_add, add_zero] at h1
  exact h1.eventually_lt_const h

-- For fixed `M` and `K` and all large `n`, the scaled initial counts are below the levels of the
-- law of large numbers, as `lower_bound_of_numerics` asks.
private theorem eventually_initial (hβ : 0 < β) (hρ : 0 ≤ ρ) {ε : ℝ} (hε : 0 < ε) (M K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℝ,
      (∀ k ≤ M + 1, scale (Fintype.card (HalfEdge (d n))) k
        (Fintype.card (HalfEdge (d n)) - 2 * (K + 1)) ≤ q) ∧
      (∀ k ≤ M, suscDeg (Sigma.fst : HalfEdge (d n) → Fin n) k (x₀ n) * q ≤
        n * (αS * p k + ε)) ∧
      (∑ i with x₀ n i = 2, (freeDeg (Sigma.fst : HalfEdge (d n) → Fin n) univ i : ℝ) +
        ρ / (ρ + β) *
          ∑ i with x₀ n i = 0, (freeDeg (Sigma.fst : HalfEdge (d n) → Fin n) univ i : ℝ) +
          ∑ i with x₀ n i = 1, (freeDeg (Sigma.fst : HalfEdge (d n) → Fin n) univ i : ℝ)) * q ≤
        n * (μR + ρ / (ρ + β) * (αS * lam) + ε) := by
  set A := μR + ρ / (ρ + β) * (αS * lam) with hA
  have hA0 : 0 ≤ A := by
    have := hcond.μR_nonneg
    have := hcond.αS_pos
    have := hcond.lam_pos
    positivity
  set q := 1 + ε / (1 + αS + A) with hq
  have hαS := hcond.αS_pos
  have hq1 : 1 < q := by
    have : 0 < ε / (1 + αS + A) := by positivity
    rw [hq]; linarith
  have hqB : ∀ B : ℝ, 0 ≤ B → B ≤ αS + A → B * q < B + ε := by
    intro B hB0 hB
    have h1 : B * (ε / (1 + αS + A)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have h2 : B * ε ≤ (αS + A) * ε := mul_le_mul_of_nonneg_right hB hε.le
      linarith
    rw [hq]; linarith
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range (M + 2), scale (Fintype.card (HalfEdge (d n))) k
      (Fintype.card (HalfEdge (d n)) - 2 * (K + 1)) ≤ q := by
    rw [eventually_all_finset]
    exact fun k _ => (hcond.tendsto_scale k (2 * (K + 1))).eventually_le_const hq1
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range (M + 1),
      (numSDeg (d n) (x₀ n) k : ℝ) * q ≤ n * (αS * p k + ε) := by
    rw [eventually_all_finset]
    intro k _
    refine eventually_le_mul_of_tendsto_div (l := αS * p k * q) ?_ (hqB _ ?_ ?_)
    · exact ((hcond.tendsto_numSDeg k).mul_const q).congr fun n => by ring
    · exact mul_nonneg hαS.le (hcond.p_nonneg k)
    · have h3 : p k ≤ 1 := le_hasSum hcond.hasSum_p k fun j _ => hcond.p_nonneg j
      have h4 : αS * p k ≤ αS * 1 := mul_le_mul_of_nonneg_left h3 hαS.le
      linarith
  have h3 : ∀ᶠ n : ℕ in atTop, ((degreeSum (d n) (x₀ n) 2 : ℝ) +
      ρ / (ρ + β) * degreeSum (d n) (x₀ n) 0 + degreeSum (d n) (x₀ n) 1) * q ≤ n * (A + ε) := by
    refine eventually_le_mul_of_tendsto_div (l := (A + 0) * q) ?_ (by
      rw [add_zero]; exact hqB A hA0 (by linarith))
    refine ((((hcond.d4R.add (hcond.tendsto_degreeSum_zero.const_mul (ρ / (ρ + β)))).add
      hcond.d4I).mul_const q)).congr fun n => ?_
    ring
  filter_upwards [h1, h2, h3] with n h4 h5 h6
  refine ⟨q, fun k hk => h4 k (mem_range.2 (by omega)), fun k hk => ?_, ?_⟩
  · rw [suscDeg_fst]; exact h5 k (mem_range.2 (by omega))
  · rw [sum_freeDeg_state, sum_freeDeg_state, sum_freeDeg_state]; exact h6

-- For large `n` the fluctuations are small.
private theorem eventually_fluctuation {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (((n : ℝ) * ε) ^ 2)⁻¹ *
      (B * (Fintype.card (HalfEdge (d n)) + Fintype.card (Fin n))) ≤ κ := by
  have h1 : Tendsto (fun n : ℕ => (ε ^ 2)⁻¹ * B *
      ((1 / (n : ℝ)) * ((Fintype.card (HalfEdge (d n)) : ℝ) / n + 1))) atTop
      (𝓝 ((ε ^ 2)⁻¹ * B * (0 * (μ + 1)))) :=
    (tendsto_one_div_atTop_nhds_zero_nat.mul (hcond.tendsto_card.add_const 1)).const_mul _
  rw [zero_mul, mul_zero] at h1
  filter_upwards [h1.eventually_le_const hκ, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  refine le_trans (le_of_eq ?_) hn
  rw [Fintype.card_fin]
  field_simp

end Eventually

/-- **Large outbreaks have probability bounded below**, for functions `P n σ x` with the properties
of the probability that at most `n s₀` vertices are susceptible at some time. Assume the degree
conditions `Conditions` with `α_I = μ_I = 0`, `β > 0`, `ρ ≥ 0`, that for every `n ≥ 1` some
initially infective vertex has nonzero degree, `R₀ > 1`, `θ_∞ ∈ (0, 1)` with `h_I > 0` on
`(θ_∞, 1)`, and `s₀ > v_S(θ_∞)`. Let `P n σ x ∈ [0, 1]` be `1` if at most `n s₀` vertices are
susceptible in `x`, and satisfy `fixedGen Sigma.fst β ρ σ (P n σ) x = 0` otherwise. Let `κ₀ > 0` and
let `G n` be sets of matchings such that, for all `K` and `D` and all large `n`, the following holds
for all `x`, `F`, `σ₀` and `s ≤ K + 1` with `Stage Sigma.fst (x₀ n) D x F σ₀ s`: among the matchings
that agree with `σ₀` outside `F`, a proportion at least `2 κ₀` lies in `G n`. Then, for some `c > 0`
and all large `n`, the sum of `P n σ (x₀ n)` over the matchings of `G n` is at least `c` times the
number of all matchings. -/
theorem eventually_lower_bound (hcond : Conditions d x₀ p αS 0 αR lam μ μS 0 μR ρ)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hinf : ∀ n, 0 < n → ∃ i, x₀ n i = 1 ∧ 0 < d n i)
    (hR0 : 1 < R0 αS μ β ρ p) {θinf s₀ : ℝ} (hθ : θinf ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ θ ∈ Set.Ioo θinf 1, 0 < hI αS μ μR β ρ p θ) (hs₀ : vS αS p θinf < s₀)
    (P : (n : ℕ) → Pairing (HalfEdge (d n)) → (Fin n → Fin 3) → ℝ)
    (hP0 : ∀ n σ x, 0 ≤ P n σ x) (hP1 : ∀ n σ x, P n σ x ≤ 1)
    (hPT : ∀ (n : ℕ) σ (x : Fin n → Fin 3), (#{i | x i = 0} : ℝ) ≤ n * s₀ → P n σ x = 1)
    (hPg : ∀ (n : ℕ) σ (x : Fin n → Fin 3), ¬ (#{i | x i = 0} : ℝ) ≤ n * s₀ →
      fixedGen (Sigma.fst : HalfEdge (d n) → Fin n) β ρ σ (P n σ) x = 0)
    (G : (n : ℕ) → Finset (Pairing (HalfEdge (d n)))) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hG : ∀ K D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x F σ₀ s,
      Stage (Sigma.fst : HalfEdge (d n) → Fin n) (x₀ n) D x F σ₀ s → s ≤ K + 1 →
        2 * κ₀ * #(Pairing.agree σ₀ F) ≤ #((Pairing.agree σ₀ F).filter fun σ => σ ∈ G n)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * Fintype.card (Pairing (HalfEdge (d n))) ≤ ∑ σ ∈ G n, P n σ (x₀ n) := by
  have hp := hcond.p_nonneg
  have hsum := hcond.hasSum_mean
  have hαS := hcond.αS_pos
  have hμR := hcond.μR_nonneg
  have hμ := hcond.μ_eq
  have hlam := hcond.lam_pos
  obtain ⟨k⟩ := nonempty_outbreakConstants hp hcond.hasSum_p.summable hαS hcond.μ_pos hμR hβ hρ
    hsum hμ hR0 hθ hpos hs₀ hκ₀
  have ha1 : k.a < 1 := k.hb.1.trans k.hb.2
  have ha0 := k.ha0
  have hr0 := k.hr0
  have hSk0 : 0 ≤ ∑ j ∈ range (k.M + 1), (j : ℝ) := sum_nonneg fun j _ => Nat.cast_nonneg j
  have hM0 : (0 : ℝ) ≤ k.M := Nat.cast_nonneg _
  have hε := k.hε
  have hε1 : 2 * k.ε * (1 + ∑ j ∈ range (k.M + 1), (j : ℝ)) ≤ k.τ / 4 := by
    rw [← k.hε']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hε2 : 2 * k.ε * (k.M + 1) ≤ k.τ / 4 := by
    rw [← k.hε']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  set R : ℝ := (2 / k.a) ^ (k.M + 1) with hR
  set C : ℝ := ((4 + k.M) * R) ^ 2 with hC
  have hcard := hcond.tendsto_card_atTop
  have hN4 : ∀ᶠ n : ℕ in atTop, 4 ≤ k.a ^ 2 * (Fintype.card (HalfEdge (d n)) : ℝ) :=
    (hcard.const_mul_atTop (by positivity)).eventually_ge_atTop 4
  have hNK : ∀ᶠ n : ℕ in atTop, 2 * ((k.K : ℝ) + 1) <
      (1 - k.a ^ 2) * (Fintype.card (HalfEdge (d n)) : ℝ) :=
    (hcard.const_mul_atTop (by nlinarith)).eventually_gt_atTop _
  refine ⟨κ₀ * k.r ^ (k.K + 1), by positivity, ?_⟩
  filter_upwards [hN4, hNK, hG k.K k.D, (eventually_early hcond) k.early,
    (eventually_first_stage hcond) k.K k.hc, (eventually_middle hcond) k.hM,
    (eventually_initial hcond) hβ hρ hε k.M k.K,
    (eventually_fluctuation hcond) hε (show 0 < κ₀ / 2 by positivity) ((k.M + 2) * C),
    eventually_gt_atTop 0] with n hn4 hnK hnG hnE hnF hnM ⟨q, hq, hg, hgB⟩ hnκ hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hN0 : (0 : ℝ) < Fintype.card (HalfEdge (d n)) := by
    have h1 : 0 < k.a ^ 2 * (Fintype.card (HalfEdge (d n)) : ℝ) := by linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1
  have hT0 : (0 : ℝ) ≤ (highDegreeSum (d n) (x₀ n) k.M : ℝ) / n := by positivity
  have hT1 : (highDegreeSum (d n) (x₀ n) k.M : ℝ) / n < k.τ / 2 := by
    have h1 : (0 : ℝ) ≤ 1 / n := by positivity
    have h2 : (0 : ℝ) ≤ |(Fintype.card (HalfEdge (d n)) : ℝ) / n - μ| := abs_nonneg _
    linarith
  rcases isEmpty_or_nonempty (Pairing (HalfEdge (d n))) with hE | ⟨⟨σ₀⟩⟩
  · rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
    exact sum_nonneg fun σ _ => hP0 n σ _
  refine lower_bound_of_numerics (v := (Sigma.fst : HalfEdge (d n) → Fin n)) (β := β) (ρ := ρ)
    (z := k.z) (x₀ := x₀ n) (m := n * s₀) (D := k.D) (K := k.K) (k₀ := k.k₀) (κ₀ := κ₀) (c := k.c)
    (r := k.r) (δ := κ₀ / 2) (M := k.M) (M₁ := k.M₁) (M₂ := k.M₂)
    (g := fun j => n * (αS * p j + k.ε)) (gB := n * (μR + ρ / (ρ + β) * (αS * lam) + k.ε))
    (C := C) (R := R) (e := n * k.ε) (a := k.a) (b := k.b) (q := q)
    hβ hρ k.hz.1 k.hz.2 (G n) (P n) (hP0 n) (hP1 n) (hPT n) (hPg n) hκ₀.le k.hr0.le k.hr1 k.hrc
    k.hc0.le k.hk₀ k.hk₀D k.hK k.hD hnF ?_ hnG ha0 ha1.le hn4 le_rfl le_rfl ?_ ?_ (by positivity)
    hnE ?_ ?_ (by linarith) hq hg hgB ?_ σ₀
  · obtain ⟨i, hi, hi'⟩ := hinf n hn0
    exact ⟨i, hi, by rwa [freeDeg_fst_univ]⟩
  · intro j
    have := hp j
    positivity
  · positivity
  · intro t hat htb
    rw [sum_freeDeg_high]
    exact middle_phase hβ hρ hp hαS.le hsum.summable hμ hn0' hN0 hε ha0 k.hb.2.le
      (ha0.trans k.hb.1).le k.hτ₁ k.hc₁ hε1 hnM t hat htb
  · have h1 : ((#{i | x₀ n i = 0 ∧ k.M < freeDeg (Sigma.fst : HalfEdge (d n) → Fin n) univ i} : ℕ) :
        ℝ) ≤ highDegreeSum (d n) (x₀ n) k.M := by
      simp only [freeDeg_fst_univ]
      exact_mod_cast card_high_le (d n) (x₀ n) k.M
    have h2 := end_phase hp hαS.le hcond.hasSum_p.summable hn0' hε ha0 ha1.le k.hτ0 k.hτ₂ hε2 hT1
    linarith
  · rw [mul_assoc] at hnκ
    linarith

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak
