/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limit function `h_I` above threshold

The function `hIQuot` is `h_I(θ) / θ` for `θ ≠ 0` and extends this quotient to `θ = 0` by its
formula. Under the hypotheses of `exists_unique_zero_hI`, it is concave on `[0, 1]`, it vanishes at
`1` because `μ_I = 0`, its value at `0` is negative because of (D6) (`p_1 > 0` or `ρ > 0` or
`μ_R > 0`), and it is positive somewhere in `(0, 1)` because `R₀ > 1`. So `h_I` has a unique zero in
`(0, 1)`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset
open scoped Topology ENNReal

variable {p : ℕ → ℝ} {αS lam μ μR β ρ : ℝ}

/-- For nonnegative `p k` with a finite sum, `v_S(θ) = α_S ∑ p_k θ^k` is continuous on `[0, 1]`. -/
theorem continuousOn_vS (αS : ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) :
    ContinuousOn (vS αS p) (Set.Icc 0 1) := by
  refine ContinuousOn.mul continuousOn_const (continuousOn_tsum (u := p)
    (fun k => (continuous_const.mul (continuous_pow k)).continuousOn) hsum fun k θ hθ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp k) (pow_nonneg hθ.1 k))]
  exact mul_le_of_le_one_right (hp k) (pow_le_one₀ hθ.1 hθ.2)

/-- For nonnegative `p k` such that `∑ k p_k` is finite, `h_S(θ) = α_S ∑ k p_k θ^k` is continuous
on `[0, 1]`. -/
theorem continuousOn_hS (αS : ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable fun k : ℕ => (k : ℝ) * p k) :
    ContinuousOn (hS αS p) (Set.Icc 0 1) := by
  refine ContinuousOn.mul continuousOn_const (continuousOn_tsum (u := fun k : ℕ => (k : ℝ) * p k)
    (fun k => (continuous_const.mul (continuous_pow k)).continuousOn) hsum fun k θ hθ => ?_)
  have h1 : 0 ≤ (k : ℝ) * p k := mul_nonneg (Nat.cast_nonneg k) (hp k)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (pow_nonneg hθ.1 k))]
  exact mul_le_of_le_one_right h1 (pow_le_one₀ hθ.1 hθ.2)

/-- For nonnegative `p k` such that `∑ k p_k` is finite, the function `h_I` is continuous on
`[0, 1]`. -/
theorem continuousOn_hI (αS μ μR β ρ : ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : Summable fun k : ℕ => (k : ℝ) * p k) :
    ContinuousOn (hI αS μ μR β ρ p) (Set.Icc 0 1) := by
  unfold hI
  exact ((by fun_prop : Continuous fun θ : ℝ => μ * θ ^ 2).continuousOn.sub
    (continuousOn_hS αS hp hsum)).sub
      (by fun_prop : Continuous fun θ : ℝ => μR * θ + μ * ρ / β * θ * (1 - θ)).continuousOn

/-- If `R₀ > 1` in `[0, ∞]`, where `p k ≥ 0`, `α_S, μ, β > 0` and `ρ ≥ 0`, then a partial sum of the
series of `R₀` already witnesses it: `μ (1 + ρ / β) < α_S ∑_{k ≤ M} (k - 1) k p_k` for some `M`. -/
theorem exists_sum_of_one_lt_R0 (hp : ∀ k, 0 ≤ p k) (hαS : 0 < αS) (hμ : 0 < μ) (hβ : 0 < β)
    (hρ : 0 ≤ ρ) (hR0 : 1 < R0 αS μ β ρ p) :
    ∃ M : ℕ, μ * (1 + ρ / β) < αS * ∑ k ∈ range (M + 1), ((k : ℝ) - 1) * k * p k := by
  have hnn : ∀ k : ℕ, 0 ≤ ((k : ℝ) - 1) * k * p k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hp k)
  set c := β / (ρ + β) * (αS / μ) with hc
  have hc0 : 0 < c := by positivity
  rw [R0, ← hc, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup, lt_iSup_iff] at hR0
  obtain ⟨N, hN⟩ := hR0
  refine ⟨N, ?_⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k, ← ENNReal.ofReal_mul hc0.le,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff'] at hN
  have h1 : ∑ k ∈ range N, ((k : ℝ) - 1) * k * p k ≤
      ∑ k ∈ range (N + 1), ((k : ℝ) - 1) * k * p k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) fun k _ _ => hnn k
  have h2 : 1 < c * ∑ k ∈ range (N + 1), ((k : ℝ) - 1) * k * p k :=
    hN.1.trans_le (mul_le_mul_of_nonneg_left h1 hc0.le)
  set S := ∑ k ∈ range (N + 1), ((k : ℝ) - 1) * k * p k with hS
  have h3 : c * S = αS * S / (μ * (1 + ρ / β)) := by
    rw [hc]; field_simp; ring
  rw [h3, lt_div_iff₀ (by positivity), one_mul] at h2
  exact h2

/-- The function `μ θ - α_S ∑ k p_k θ^(k - 1) - μ_R - (μ ρ / β) (1 - θ)`. It is the quotient
`h_I(θ) / θ` for `θ ≠ 0` (`hI_eq_mul_hIQuot`), and its formula extends this quotient to `θ = 0`. -/
noncomputable def hIQuot (αS μ μR β ρ : ℝ) (p : ℕ → ℝ) (θ : ℝ) : ℝ :=
  μ * θ - αS * ∑' k : ℕ, (k : ℝ) * p k * θ ^ (k - 1) - μR - μ * ρ / β * (1 - θ)

/-- `h_I(θ) = θ * hIQuot(θ)` for every real `θ`. -/
theorem hI_eq_mul_hIQuot (αS μ μR β ρ : ℝ) (p : ℕ → ℝ) (θ : ℝ) :
    hI αS μ μR β ρ p θ = θ * hIQuot αS μ μR β ρ p θ := by
  have h1 : ∑' k : ℕ, (k : ℝ) * p k * θ ^ k = θ * ∑' k : ℕ, (k : ℝ) * p k * θ ^ (k - 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [hI, hIQuot, hS, h1]
  ring

private theorem summable_mean_pow (hp : ∀ k, 0 ≤ p k) (hsum : Summable fun k : ℕ => (k : ℝ) * p k)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Summable fun k : ℕ => (k : ℝ) * p k * θ ^ (k - 1) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hp k)) (pow_nonneg h0 _)
  · exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg k) (hp k)) (pow_le_one₀ h0 h1)

/-- For `α_S ≥ 0` and nonnegative `p k` such that `∑ k p_k` is finite, `hIQuot` is concave on
`[0, 1]`. -/
theorem concaveOn_hIQuot (hαS : 0 ≤ αS) (hp : ∀ k, 0 ≤ p k)
    (hsum : Summable fun k : ℕ => (k : ℝ) * p k) :
    ConcaveOn ℝ (Set.Icc 0 1) (hIQuot αS μ μR β ρ p) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have hsx := summable_mean_pow hp hsum hx.1 hx.2
  have hsy := summable_mean_pow hp hsum hy.1 hy.2
  have h1 : ∑' k : ℕ, (k : ℝ) * p k * (a * x + b * y) ^ (k - 1) ≤
      a * ∑' k : ℕ, (k : ℝ) * p k * x ^ (k - 1) + b * ∑' k : ℕ, (k : ℝ) * p k * y ^ (k - 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hsx.mul_left a).tsum_add (hsy.mul_left b)]
    refine (summable_mean_pow hp hsum hxy.1 hxy.2).tsum_le_tsum (fun k => ?_)
      ((hsx.mul_left a).add (hsy.mul_left b))
    have h2 := (convexOn_pow (𝕜 := ℝ) (k - 1)).2 (show x ∈ Set.Ici 0 from hx.1)
      (show y ∈ Set.Ici 0 from hy.1) ha hb hab
    simp only [smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg k) (hp k))
    linarith
  simp only [smul_eq_mul, hIQuot]
  have h2 := mul_le_mul_of_nonneg_left h1 hαS
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith

private theorem continuousOn_hIQuot (αS μ μR β ρ : ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : Summable fun k : ℕ => (k : ℝ) * p k) :
    ContinuousOn (hIQuot αS μ μR β ρ p) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun θ : ℝ => ∑' k : ℕ, (k : ℝ) * p k * θ ^ (k - 1)) (Set.Icc 0 1) := by
    refine continuousOn_tsum (u := fun k : ℕ => (k : ℝ) * p k)
      (fun k => (continuous_const.mul (continuous_pow (k - 1))).continuousOn) hsum fun k θ hθ => ?_
    have h1 : 0 ≤ (k : ℝ) * p k := mul_nonneg (Nat.cast_nonneg k) (hp k)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (pow_nonneg hθ.1 _))]
    exact mul_le_of_le_one_right h1 (pow_le_one₀ hθ.1 hθ.2)
  unfold hIQuot
  exact (((by fun_prop : Continuous fun θ : ℝ => μ * θ).continuousOn.sub
    (continuousOn_const.mul h1)).sub continuousOn_const).sub
      (by fun_prop : Continuous fun θ : ℝ => μ * ρ / β * (1 - θ)).continuousOn

private theorem hIQuot_one (hsum : HasSum (fun k : ℕ => (k : ℝ) * p k) lam)
    (hμ : μ = αS * lam + μR) :
    hIQuot αS μ μR β ρ p 1 = 0 := by
  simp only [hIQuot, one_pow, mul_one, hsum.tsum_eq]
  rw [hμ]; ring

private theorem hIQuot_zero (αS μ μR β ρ : ℝ) (p : ℕ → ℝ) :
    hIQuot αS μ μR β ρ p 0 = -(αS * p 1 + μR + μ * ρ / β) := by
  have h1 : ∑' k : ℕ, (k : ℝ) * p k * (0 : ℝ) ^ (k - 1) = p 1 := by
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [zero_pow (by omega), mul_zero]
  rw [hIQuot, h1]; ring

-- If `R₀ > 1` and `μ_I = 0`, then `h_I` is positive somewhere in `(0, 1)`.
private theorem exists_hIQuot_pos (hp : ∀ k, 0 ≤ p k) (hαS : 0 < αS) (hμ0 : 0 < μ) (hβ : 0 < β)
    (hρ : 0 ≤ ρ) (hsum : HasSum (fun k : ℕ => (k : ℝ) * p k) lam) (hμ : μ = αS * lam + μR)
    (hR0 : 1 < R0 αS μ β ρ p) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, 0 < hIQuot αS μ μR β ρ p θ := by
  obtain ⟨M, hM⟩ := exists_sum_of_one_lt_R0 hp hαS hμ0 hβ hρ hR0
  set S := ∑ k ∈ range (M + 1), ((k : ℝ) - 1) * k * p k with hS
  have hcont : Continuous fun θ : ℝ => θ ^ M * (αS * S) := by fun_prop
  have h1 : ∀ᶠ θ in 𝓝 (1 : ℝ), μ * (1 + ρ / β) < θ ^ M * (αS * S) :=
    hcont.continuousAt.eventually_const_lt (by simpa using hM)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set θ := 1 - min (ε / 2) (1 / 2) with hθ
  have h3 : 0 < min (ε / 2) (1 / 2) := by positivity
  have h4 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h5 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
  have h0θ : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  refine ⟨θ, ⟨h0θ, hθ1⟩, ?_⟩
  have h6 : μ * (1 + ρ / β) < θ ^ M * (αS * S) := h2 (by
    rw [Real.dist_eq, hθ, sub_sub_cancel_left, abs_neg, abs_of_pos h3]; linarith)
  have hs1 := summable_mean_pow hp hsum.summable h0θ.le hθ1.le
  have h7 : (1 - θ) * (θ ^ M * S) ≤ lam - ∑' k : ℕ, (k : ℝ) * p k * θ ^ (k - 1) := by
    rw [← hsum.tsum_eq, ← hsum.summable.tsum_sub hs1]
    have hterm : ∀ k : ℕ, 0 ≤ (k : ℝ) * p k - (k : ℝ) * p k * θ ^ (k - 1) := by
      intro k
      have h8 : 0 ≤ (k : ℝ) * p k := mul_nonneg (Nat.cast_nonneg k) (hp k)
      have h9 := mul_le_of_le_one_right h8 (pow_le_one₀ (n := k - 1) h0θ.le hθ1.le)
      linarith
    refine le_trans ?_ ((hsum.summable.sub hs1).sum_le_tsum (range (M + 1)) fun k _ => hterm k)
    rw [hS, mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have h8 : 0 ≤ (k : ℝ) * p k := mul_nonneg (Nat.cast_nonneg k) (hp k)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have h9 : (1 - θ) * (((k : ℝ) - 1) * θ ^ M) ≤ 1 - θ ^ (k - 1) := by
      have h10 := mul_neg_geom_sum θ (k - 1)
      rw [← h10]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      calc ((k : ℝ) - 1) * θ ^ M = ∑ _i ∈ range (k - 1), θ ^ M := by
            rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pred hk0]
        _ ≤ ∑ i ∈ range (k - 1), θ ^ i := by
            refine sum_le_sum fun i hi => pow_le_pow_of_le_one h0θ.le hθ1.le ?_
            have := mem_range.1 hi
            have := mem_range.1 hk
            omega
    calc (1 - θ) * (θ ^ M * (((k : ℝ) - 1) * k * p k))
        = (k : ℝ) * p k * ((1 - θ) * (((k : ℝ) - 1) * θ ^ M)) := by ring
      _ ≤ (k : ℝ) * p k * (1 - θ ^ (k - 1)) := mul_le_mul_of_nonneg_left h9 h8
      _ = _ := by ring
  have h8 : hIQuot αS μ μR β ρ p θ =
      αS * (lam - ∑' k : ℕ, (k : ℝ) * p k * θ ^ (k - 1)) - μ * (1 + ρ / β) * (1 - θ) := by
    rw [hIQuot]
    have : μR = μ - αS * lam := by linarith
    rw [this]; ring
  rw [h8]
  have h9 := mul_le_mul_of_nonneg_left h7 hαS.le
  have h10 : 0 < (1 - θ) * (θ ^ M * (αS * S) - μ * (1 + ρ / β)) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- **The zero of `h_I` above threshold.** Let `p k ≥ 0` with `∑ k p_k = λ`, let `μ = α_S λ + μ_R`
(so that `μ_I = 0`), `α_S, μ, β > 0` and `μ_R, ρ ≥ 0`, and suppose that `p_1 > 0` or `ρ > 0` or
`μ_R > 0`. If `R₀ > 1`, then `h_I` has exactly one zero `θ_∞` in `(0, 1)`; it is positive on
`(θ_∞, 1)` and negative on `(0, θ_∞)`. -/
theorem exists_unique_zero_hI (hp : ∀ k, 0 ≤ p k) (hαS : 0 < αS) (hμ0 : 0 < μ) (hμR : 0 ≤ μR)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hsum : HasSum (fun k : ℕ => (k : ℝ) * p k) lam)
    (hμ : μ = αS * lam + μR) (hd6 : 0 < p 1 ∨ 0 < ρ ∨ 0 < μR) (hR0 : 1 < R0 αS μ β ρ p) :
    ∃ θinf : ℝ, θinf ∈ Set.Ioo 0 1 ∧ hI αS μ μR β ρ p θinf = 0 ∧
      (∀ θ ∈ Set.Ioo θinf 1, 0 < hI αS μ μR β ρ p θ) ∧
      (∀ θ ∈ Set.Ioo 0 θinf, hI αS μ μR β ρ p θ < 0) ∧
      (∀ θ' ∈ Set.Ioo (0 : ℝ) 1, hI αS μ μR β ρ p θ' = 0 → θ' = θinf) := by
  set f := hIQuot αS μ μR β ρ p with hf
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) f := concaveOn_hIQuot hαS.le hp hsum.summable
  have hf1 : f 1 = 0 := hIQuot_one hsum hμ
  have hf0 : f 0 < 0 := by
    rw [hf, hIQuot_zero, neg_lt_zero]
    have h1 : 0 ≤ αS * p 1 := mul_nonneg hαS.le (hp 1)
    have h2 : 0 ≤ μ * ρ / β := by positivity
    rcases hd6 with h | h | h
    · have : 0 < αS * p 1 := mul_pos hαS h
      linarith
    · have : 0 < μ * ρ / β := by positivity
      linarith
    · linarith
  obtain ⟨u, hu, hfu⟩ := exists_hIQuot_pos hp hαS hμ0 hβ hρ hsum hμ hR0
  rw [← hf] at hfu
  have conc : ∀ x y w : ℝ, 0 ≤ x → w ≤ 1 → x < y → y < w →
      (w - y) * f x + (y - x) * f w ≤ (w - x) * f y := by
    intro x y w hx hw hxy hyw
    have hwx : 0 < w - x := by linarith
    have h1 := hconc.2 (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx, by linarith⟩)
      (show w ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, hw⟩)
      (show 0 ≤ (w - y) / (w - x) from div_nonneg (by linarith) hwx.le)
      (show 0 ≤ (y - x) / (w - x) from div_nonneg (by linarith) hwx.le) (by field_simp; ring)
    simp only [smul_eq_mul] at h1
    have h2 : (w - y) / (w - x) * x + (y - x) / (w - x) * w = y := by field_simp; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hwx.le
    calc (w - y) * f x + (y - x) * f w
        = (w - x) * ((w - y) / (w - x) * f x + (y - x) / (w - x) * f w) := by field_simp
      _ ≤ _ := h3
  have hcont : ContinuousOn f (Set.Icc 0 u) :=
    (continuousOn_hIQuot αS μ μR β ρ hp hsum.summable).mono (Set.Icc_subset_Icc_right hu.2.le)
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hu.1.le hcont ⟨hf0.le, hfu.le⟩
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hcu : c < u := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  have hpos : ∀ θ ∈ Set.Ioo c 1, 0 < f θ := by
    intro θ hθ
    rcases lt_trichotomy θ u with h | h | h
    · have h1 := conc c θ u hc0.le hu.2.le hθ.1 h
      rw [hfc, mul_zero, zero_add] at h1
      have h2 : 0 < (θ - c) * f u := mul_pos (by linarith [hθ.1]) hfu
      exact (mul_pos_iff_of_pos_left (show 0 < u - c by linarith)).1 (h2.trans_le h1)
    · rwa [h]
    · have h1 := conc u θ 1 hu.1.le le_rfl h hθ.2
      rw [hf1, mul_zero, add_zero] at h1
      have h2 : 0 < (1 - θ) * f u := mul_pos (by linarith [hθ.2]) hfu
      exact (mul_pos_iff_of_pos_left (show 0 < 1 - u by linarith [hu.2])).1 (h2.trans_le h1)
  have hneg : ∀ θ ∈ Set.Ioo 0 c, f θ < 0 := by
    intro θ hθ
    by_contra h
    push Not at h
    have h1 := conc θ c u hθ.1.le hu.2.le hθ.2 hcu
    rw [hfc, mul_zero] at h1
    have h2 : 0 ≤ (u - c) * f θ := mul_nonneg (by linarith) h
    have h3 : 0 < (c - θ) * f u := mul_pos (by linarith [hθ.2]) hfu
    linarith
  have hhI : ∀ θ, hI αS μ μR β ρ p θ = θ * f θ := hI_eq_mul_hIQuot αS μ μR β ρ p
  have hc1 : c < 1 := hcu.trans hu.2
  refine ⟨c, ⟨hc0, hc1⟩, by rw [hhI, hfc, mul_zero], fun θ hθ => ?_, fun θ hθ => ?_,
    fun θ hθ h => ?_⟩
  · rw [hhI]; exact mul_pos (hc0.trans hθ.1) (hpos θ hθ)
  · rw [hhI]; exact mul_neg_of_pos_of_neg hθ.1 (hneg θ hθ)
  · rw [hhI, mul_eq_zero] at h
    have h1 : f θ = 0 := h.resolve_left hθ.1.ne'
    rcases lt_trichotomy θ c with h2 | h2 | h2
    · exact absurd h1 (hneg θ ⟨hθ.1, h2⟩).ne
    · exact h2
    · exact absurd h1 (hpos θ ⟨h2, hθ.2⟩).ne'

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
