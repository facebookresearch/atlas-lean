/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.LimitFunctions
public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Potential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The constants of the proof

The constants that the proof of large outbreaks uses, and their existence above threshold.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak

open Finset
open scoped Topology ENNReal

variable {p : ℕ → ℝ} {αS lam μ μR β ρ : ℝ}

-- Above threshold, the auxiliary branching process of the transmission attempts has a
-- supersolution `z < 1`.
private theorem exists_growth_rate (hβ : 0 < β) (hρ : 0 ≤ ρ) {M : ℕ}
    (hM : μ * (1 + ρ / β) < αS * ∑ k ∈ range (M + 1), ((k : ℝ) - 1) * k * p k) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, (1 - z) * μ <
      ∑ k ∈ range (M + 1), (1 - transGen β ρ z (k - 1)) * (k * (αS * p k)) := by
  set Ψ : ℝ → ℝ := fun z => ∑ k ∈ range (M + 1), transSlope β ρ z (k - 1) * (k * (αS * p k)) with hΨ
  have hcont : Continuous Ψ :=
    continuous_finsetSum _ fun k _ => (continuous_transSlope β ρ (k - 1)).mul continuous_const
  have h1 : μ < Ψ 1 := by
    have h2 : Ψ 1 = β / (ρ + β) * (αS * ∑ k ∈ range (M + 1), ((k : ℝ) - 1) * k * p k) := by
      rw [hΨ]
      simp only [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [transSlope_one hβ hρ]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Nat.cast_pred hk]; ring
    have h3 : β / (ρ + β) * (μ * (1 + ρ / β)) = μ := by field_simp; ring
    rw [h2, ← h3]
    exact mul_lt_mul_of_pos_left hM (by positivity)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually_const_lt h1)
  set z := 1 - min (ε / 2) (1 / 2) with hz
  have h3 : 0 < min (ε / 2) (1 / 2) := by positivity
  have h4 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h5 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
  refine ⟨z, ⟨by rw [hz]; linarith, by rw [hz]; linarith⟩, ?_⟩
  have h6 : μ < Ψ z := h2 (by
    rw [Real.dist_eq, hz, sub_sub_cancel_left, abs_neg, abs_of_pos h3]; linarith)
  have h7 : ∑ k ∈ range (M + 1), (1 - transGen β ρ z (k - 1)) * (k * (αS * p k)) =
      (1 - z) * Ψ z := by
    rw [hΨ, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [transGen]; ring
  rw [h7]
  exact mul_lt_mul_of_pos_left h6 (by rw [hz]; linarith)

-- The tails of the mean degree tend to `0`.
private theorem exists_tail_lt (hsum : HasSum (fun k : ℕ => (k : ℝ) * p k) lam) (αS : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : ∃ M : ℕ, αS * (lam - ∑ k ∈ range (M + 1), (k : ℝ) * p k) < τ := by
  have h1 : Filter.Tendsto (fun M : ℕ => αS * (lam - ∑ k ∈ range (M + 1), (k : ℝ) * p k))
      Filter.atTop (𝓝 (αS * (lam - lam))) :=
    (tendsto_const_nhds.sub ((Filter.tendsto_add_atTop_iff_nat 1).2
      hsum.tendsto_sum_nat)).const_mul _
  rw [sub_self, mul_zero] at h1
  exact (h1.eventually_lt_const hτ).exists

-- The cut-offs `M₂` and `b` of the early phase.
private theorem exists_early_cutoff (hsum : HasSum (fun k : ℕ => (k : ℝ) * p k) lam) {a L A : ℝ}
    (ha1 : a < 1) (hL : 0 ≤ L) {f : ℕ → ℝ} {M : ℕ}
    (hA : A < ∑ k ∈ range (M + 1), f k * (k * (αS * p k))) :
    ∃ M₂ : ℕ, ∃ b ∈ Set.Ioo a 1, A + L * (αS * (lam - ∑ k ∈ range (M₂ + 1), (k : ℝ) * p k) +
      M₂ * ((1 - b ^ 2) * μ)) < ∑ k ∈ range (M + 1), f k * (k * (αS * p k - (1 - b ^ 2) * μ)) := by
  set η := ∑ k ∈ range (M + 1), f k * (k * (αS * p k)) - A with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨M₂, hM₂⟩ := exists_tail_lt hsum αS (τ := η / (2 * (L + 1))) (by positivity)
  set T := αS * (lam - ∑ k ∈ range (M₂ + 1), (k : ℝ) * p k) with hT
  have h1 : L * T < η / 2 := by
    have h2 : L * T ≤ L * (η / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hM₂.le hL
    have h3 : L * (η / (2 * (L + 1))) < η / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hcont : Continuous fun b : ℝ =>
      (1 - b ^ 2) * μ * (L * M₂ + ∑ k ∈ range (M + 1), f k * k) := by fun_prop
  have h2 : ∀ᶠ b in 𝓝 (1 : ℝ),
      (1 - b ^ 2) * μ * (L * M₂ + ∑ k ∈ range (M + 1), f k * k) < η / 2 :=
    hcont.continuousAt.eventually_lt_const (by simp only [one_pow, sub_self, zero_mul]; positivity)
  have h3 : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Set.Ioo a 1 := Ioo_mem_nhdsLT ha1
  obtain ⟨b, hb, hb'⟩ := (h3.and (h2.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨M₂, b, hb, ?_⟩
  have h4 : ∑ k ∈ range (M + 1), f k * (k * (αS * p k - (1 - b ^ 2) * μ)) =
      ∑ k ∈ range (M + 1), f k * (k * (αS * p k)) -
        (1 - b ^ 2) * μ * ∑ k ∈ range (M + 1), f k * k := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [h4]
  have h5 : A + η = ∑ k ∈ range (M + 1), f k * (k * (αS * p k)) := by rw [hη]; ring
  rw [← h5]
  linarith

-- Above threshold some susceptible degree `k₀ ≥ 3` has positive probability.
private theorem exists_three_le_degree (hp : ∀ k, 0 ≤ p k) (hαS : 0 < αS) (hμ0 : 0 < μ)
    (hμR : 0 ≤ μR) (hβ : 0 < β) (hρ : 0 ≤ ρ) (hsum : HasSum (fun k : ℕ => (k : ℝ) * p k) lam)
    (hμ : μ = αS * lam + μR) {M : ℕ}
    (hM : μ * (1 + ρ / β) < αS * ∑ k ∈ range (M + 1), ((k : ℝ) - 1) * k * p k) :
    ∃ k₀ : ℕ, 3 ≤ k₀ ∧ 0 < p k₀ := by
  by_contra h
  push Not at h
  have h0 : ∀ k, 3 ≤ k → p k = 0 := fun k hk => le_antisymm (h k hk) (hp k)
  have h1 : ∑ k ∈ range (M + 1), ((k : ℝ) - 1) * k * p k ≤ ∑ k ∈ range (M + 1), (k : ℝ) * p k := by
    refine sum_le_sum fun k _ => ?_
    rcases le_or_gt 3 k with hk | hk
    · rw [h0 k hk]; simp
    · have h2 := hp k
      interval_cases k <;> norm_num
      · linarith
  have h2 : ∑ k ∈ range (M + 1), (k : ℝ) * p k ≤ lam :=
    sum_le_hasSum _ (fun k _ => mul_nonneg (Nat.cast_nonneg k) (hp k)) hsum
  have h3 : αS * ∑ k ∈ range (M + 1), ((k : ℝ) - 1) * k * p k ≤ αS * lam :=
    mul_le_mul_of_nonneg_left (h1.trans h2) hαS.le
  have h4 : 0 ≤ μ * (ρ / β) := by positivity
  linarith

-- `h_I` is bounded below on a compact interval inside `(θ_∞, 1)`.
private theorem exists_pos_le_hI (hp : ∀ k, 0 ≤ p k) (hsum : Summable fun k : ℕ => (k : ℝ) * p k)
    {θinf a b : ℝ} (hθ0 : 0 < θinf) (ha : θinf < a) (hab : a ≤ b) (hb : b < 1)
    (hpos : ∀ θ ∈ Set.Ioo θinf 1, 0 < hI αS μ μR β ρ p θ) :
    ∃ c > 0, ∀ t ∈ Set.Icc a b, c ≤ hI αS μ μR β ρ p t := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc (hθ0.trans ha).le hb.le
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.2 hab⟩
    ((continuousOn_hI αS μ μR β ρ hp hsum).mono hsub)
  exact ⟨_, hpos t₀ ⟨ha.trans_le ht₀.1, ht₀.2.trans_lt hb⟩, fun t ht => hmin ht⟩

-- A level `a` above `θ_∞` at which the limiting number of susceptibles is still below `s₀`.
private theorem exists_level (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) {θinf s₀ : ℝ}
    (hθ : θinf ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : vS αS p θinf < s₀) :
    ∃ a ∈ Set.Ioo θinf 1, vS αS p a < s₀ := by
  have h1 : ContinuousAt (vS αS p) θinf :=
    (continuousOn_vS αS hp hsum).continuousAt (Icc_mem_nhds hθ.1 hθ.2)
  have h2 : ∀ᶠ a in 𝓝[>] θinf, vS αS p a < s₀ :=
    (h1.eventually_lt_const hs₀).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ a in 𝓝[>] θinf, a ∈ Set.Ioo θinf 1 := Ioo_mem_nhdsGT hθ.2
  obtain ⟨a, ha, ha'⟩ := (h3.and h2).exists
  exact ⟨a, ha, ha'⟩

/-- The constants of the proof, chosen in this order: the parameter `z` of `growthPot`, the final
level `a`, the cut-offs `M₂` and `b` of the early phase, a lower bound `c₁` for `h_I` on `[a, b]`,
the cut-off `M` and the precision `ε` of the law of large numbers, and the constants of the first
stage. -/
structure OutbreakConstants (p : ℕ → ℝ) (αS lam μ μR β ρ s₀ κ₀ : ℝ) where
  /-- The parameter `z` of `growthPot`. -/
  z : ℝ
  /-- The final level of `√(X / N)`, for `X` free half-edges out of `N`. -/
  a : ℝ
  /-- The level of `√(X / N)` at the end of the early phase. -/
  b : ℝ
  /-- A lower bound for `h_I` on `[a, b]`. -/
  c₁ : ℝ
  /-- The margin of the law of large numbers. -/
  τ : ℝ
  /-- The precision of the law of large numbers. -/
  ε : ℝ
  /-- A lower bound for the proportion of the half-edges at susceptible vertices of degree `k₀`. -/
  c : ℝ
  /-- The factor lost in one step of the first stage. -/
  r : ℝ
  /-- The degree cut-off of the law of large numbers. -/
  M : ℕ
  /-- The degree cut-off in the choice of `z`. -/
  M₁ : ℕ
  /-- The degree cut-off of the early phase. -/
  M₂ : ℕ
  /-- The number of infective vertices with a free half-edge that ends the first stage. -/
  K : ℕ
  /-- The bound for the free half-edges of a vertex in the first stage. -/
  D : ℕ
  /-- The degree of the vertices infected in the first stage. -/
  k₀ : ℕ
  /-- The parameter `z` is in `(0, 1)`. -/
  hz : z ∈ Set.Ioo (0 : ℝ) 1
  /-- The final level is positive. -/
  ha0 : 0 < a
  /-- The level `b` is between `a` and `1`. -/
  hb : b ∈ Set.Ioo a 1
  /-- The condition of the early phase, in the limit of large graphs. -/
  early : (1 - z) * μ + ((ρ + β) / (β * z) - 1) *
      (αS * (lam - ∑ k ∈ range (M₂ + 1), (k : ℝ) * p k) + M₂ * ((1 - b ^ 2) * μ)) <
    ∑ k ∈ range (M₁ + 1), (1 - transGen β ρ z (k - 1)) * (k * (αS * p k - (1 - b ^ 2) * μ))
  /-- The number `c₁` bounds `h_I` from below on `[a, b]`. -/
  hc₁ : ∀ t ∈ Set.Icc a b, c₁ ≤ hI αS μ μR β ρ p t
  /-- The margin is positive. -/
  hτ0 : 0 < τ
  /-- The margin is at most `β / (ρ + β)` times `c₁`. -/
  hτ₁ : τ ≤ β / (ρ + β) * c₁
  /-- The margin is at most `s₀ - v_S(a)`. -/
  hτ₂ : τ ≤ s₀ - vS αS p a
  /-- In the limit, the initially susceptible vertices of degree above `M` have fewer than `τ / 2`
  half-edges per vertex of the graph. -/
  hM : αS * (lam - ∑ k ∈ range (M + 1), (k : ℝ) * p k) < τ / 2
  /-- The precision is positive. -/
  hε : 0 < ε
  /-- The precision is small compared with the margin. -/
  hε' : 2 * ε * (1 + ∑ k ∈ range (M + 1), (k : ℝ) + (M + 1)) = τ / 4
  /-- The bound for `growthPot` with `K` infective vertices that have a free half-edge is at most
  `κ₀ / 2`. -/
  hK : transGen β ρ z 1 ^ K ≤ κ₀ / 2
  /-- The bound for `growthPot` with an infective vertex that has `D` free half-edges is at most
  `κ₀ / 2`. -/
  hD : transGen β ρ z D ≤ κ₀ / 2
  /-- The degree `k₀` is at least `3`. -/
  hk₀ : 3 ≤ k₀
  /-- The degree `k₀` is at most `D`. -/
  hk₀D : k₀ ≤ D
  /-- The proportion `c` is positive. -/
  hc0 : 0 < c
  /-- In the limit, more than a proportion `c` of the half-edges is at initially susceptible
  vertices of degree `k₀`. -/
  hc : c * μ < k₀ * (αS * p k₀)
  /-- The factor `r` is positive. -/
  hr0 : 0 < r
  /-- The factor `r` is at most `1`. -/
  hr1 : r ≤ 1
  /-- The factor `r` is small enough for one step of the first stage. -/
  hrc : r * (ρ * K + β * (K * D)) ≤ β * c

private theorem exists_rate {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * y ≤ x := by
  have h1 : 0 < x / (y + 1) := by positivity
  refine ⟨min 1 (x / (y + 1)), lt_min one_pos h1, min_le_left _ _, ?_⟩
  calc min 1 (x / (y + 1)) * y ≤ x / (y + 1) * (y + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) hy h1.le
    _ = x := by field_simp

/-- The constants of the proof exist above threshold. Let `p k ≥ 0` be summable with `∑ k p_k = λ`,
let `μ = α_S λ + μ_R`, `α_S, μ, β > 0` and `μ_R, ρ ≥ 0`, let `R₀ > 1`, and let `θ_∞ ∈ (0, 1)` be
such that `h_I > 0` on `(θ_∞, 1)`. Then the constants exist for every `s₀ > v_S(θ_∞)` and every
`κ₀ > 0`. -/
theorem nonempty_outbreakConstants (hp : ∀ k, 0 ≤ p k) (hsum1 : Summable p) (hαS : 0 < αS)
    (hμ0 : 0 < μ) (hμR : 0 ≤ μR) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hsum : HasSum (fun k : ℕ => (k : ℝ) * p k) lam) (hμ : μ = αS * lam + μR)
    (hR0 : 1 < R0 αS μ β ρ p) {θinf s₀ κ₀ : ℝ} (hθ : θinf ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ θ ∈ Set.Ioo θinf 1, 0 < hI αS μ μR β ρ p θ) (hs₀ : vS αS p θinf < s₀)
    (hκ₀ : 0 < κ₀) : Nonempty (OutbreakConstants p αS lam μ μR β ρ s₀ κ₀) := by
  obtain ⟨M₁, hM₁⟩ := exists_sum_of_one_lt_R0 hp hαS hμ0 hβ hρ hR0
  obtain ⟨z, hz, hzM⟩ := exists_growth_rate hβ hρ hM₁
  have hL : 0 ≤ (ρ + β) / (β * z) - 1 := by
    have h1 : β * z ≤ ρ + β := by nlinarith [hz.2]
    have h2 : 1 ≤ (ρ + β) / (β * z) := by rwa [one_le_div (mul_pos hβ hz.1)]
    linarith
  obtain ⟨a, ha, haS⟩ := exists_level hp hsum1 hθ hs₀
  obtain ⟨M₂, b, hb, hb'⟩ := exists_early_cutoff (αS := αS) (μ := μ) hsum (a := a) ha.2 hL
    (f := fun k => 1 - transGen β ρ z (k - 1)) hzM
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_pos_le_hI (αS := αS) (μ := μ) (μR := μR) (β := β) (ρ := ρ) hp
    hsum.summable hθ.1 ha.1 hb.1.le hb.2 hpos
  have hτ0 : 0 < min (β / (ρ + β) * c₁) (s₀ - vS αS p a) := lt_min (by positivity) (by linarith)
  set τ := min (β / (ρ + β) * c₁) (s₀ - vS αS p a) with hτ
  obtain ⟨M, hM⟩ := exists_tail_lt hsum αS (τ := τ / 2) (by positivity)
  have hW0 : 0 < 1 + ∑ k ∈ range (M + 1), (k : ℝ) + (M + 1) := by
    have : 0 ≤ ∑ k ∈ range (M + 1), (k : ℝ) := sum_nonneg fun k _ => Nat.cast_nonneg k
    positivity
  set W := 1 + ∑ k ∈ range (M + 1), (k : ℝ) + (M + 1) with hW
  obtain ⟨k₀, hk₀, hpk₀⟩ := exists_three_le_degree hp hαS hμ0 hμR hβ hρ hsum hμ hM₁
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < κ₀ / 2 by positivity)
    (transGen_one_lt_one hβ hρ hz.2)
  obtain ⟨D, hD, hDk⟩ : ∃ D : ℕ, transGen β ρ z D ≤ κ₀ / 2 ∧ k₀ ≤ D :=
    (((tendsto_transGen_atTop hβ hρ hz.1 hz.2).eventually_le_const
      (show 0 < κ₀ / 2 by positivity)).and (Filter.eventually_ge_atTop k₀)).exists
  have hk₀0 : (0 : ℝ) < k₀ := by
    have : 0 < k₀ := by omega
    exact_mod_cast this
  have hc0 : 0 < k₀ * (αS * p k₀) / (2 * μ) := by positivity
  obtain ⟨r, hr0, hr1, hrc⟩ := exists_rate (x := β * (k₀ * (αS * p k₀) / (2 * μ)))
    (y := ρ * K + β * (K * D)) (by positivity) (by positivity)
  exact ⟨{ z := z, a := a, b := b, c₁ := c₁, τ := τ, ε := τ / (8 * W), M := M, M₁ := M₁,
           M₂ := M₂, K := K, D := D, k₀ := k₀, c := k₀ * (αS * p k₀) / (2 * μ), r := r
           hz := hz
           ha0 := hθ.1.trans ha.1
           hb := hb
           early := hb'
           hc₁ := hc₁'
           hτ0 := hτ0
           hτ₁ := min_le_left _ _
           hτ₂ := min_le_right _ _
           hM := hM
           hε := by positivity
           hε' := by rw [← hW]; field_simp; norm_num
           hK := hK.le
           hD := hD
           hk₀ := hk₀
           hk₀D := hDk
           hc0 := hc0
           hc := by
             have h1 : 0 < k₀ * (αS * p k₀) := by positivity
             have h2 : k₀ * (αS * p k₀) / (2 * μ) * μ = k₀ * (αS * p k₀) / 2 := by field_simp
             rw [h2]; linarith
           hr0 := hr0
           hr1 := hr1
           hrc := hrc }⟩

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak
