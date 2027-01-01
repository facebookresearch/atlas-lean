/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.StockAssembly

import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseStage
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.MidPieces
import Mathlib.Tactic

/-!
# Uniform choices of parameters for the sparse suffix
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset Filter MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- Constants for all stages with reserve degree at least `η log n`. -/
structure SuffixParams (η θ ξ ρ u K K' δ ε : ℝ) : Prop where
  η0 : 0 < η
  θ0 : 0 < θ
  ξ0 : 0 < ξ
  ρ0 : 0 < ρ
  ρ1 : ρ ≤ 1
  K1 : 1 ≤ K
  ξu : 4000 * ξ ≤ u
  uθ : 4 * u ≤ θ ^ 2 / 10 ^ 5
  cost : 2 * ρ * K ≤ ξ / 100
  inv : 2 / K ≤ ξ / 100
  K'1 : 10 ^ 6 ≤ K'
  K'η : 10 ^ 10 ≤ K' * η
  ε0 : 0 < ε
  ε1 : ε ≤ 1
  δ0 : 0 < δ
  δ1 : 9 * δ * K' ≤ ρ * θ / 10000
  small : 3 * ε ≤ ρ * θ / 10000 * δ
  large : 3 * ε + 100 / K' ≤ θ ^ 2 / (8 * 10 ^ 6)

variable {η θ ξ ρ u K K' δ ε : ℝ}

/-- Any positive `η` and `θ` admit a choice of the remaining suffix parameters. -/
theorem exists_suffix_params (hη : 0 < η) (hθ : 0 < θ) :
    ∃ ξ ρ u K K' δ ε : ℝ, SuffixParams η θ ξ ρ u K K' δ ε := by
  let u := θ ^ 2 / 10 ^ 6
  let ξ := u / 4000
  let K := max 1 (200 / ξ)
  let ρ := min 1 (ξ / (200 * K))
  let K' := max (10 ^ 6) (max (10 ^ 10 / η) (16 * 10 ^ 8 / θ ^ 2))
  let δ := ρ * θ / 10000 / (9 * K')
  let ε := min 1 (min (ρ * θ / 10000 * δ / 3) (θ ^ 2 / (48 * 10 ^ 6)))
  have hu : 0 < u := by unfold u; positivity
  have hx : 0 < ξ := by unfold ξ; positivity
  have hk : 0 < K := by unfold K; positivity
  have hp : 0 < ρ := by unfold ρ; positivity
  have hk' : 0 < K' := by unfold K'; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have he : 0 < ε := by unfold ε; positivity
  have h1 := (div_le_iff₀ hx).mp (show 200 / ξ ≤ K from le_max_right _ _)
  have h2 := (div_le_iff₀ hη).mp (show 10 ^ 10 / η ≤ K' from
    le_trans (le_max_left _ _) (le_max_right _ _))
  have h3 := (div_le_iff₀ (sq_pos_of_pos hθ)).mp (show 16 * 10 ^ 8 / θ ^ 2 ≤ K' from
    le_trans (le_max_right _ _) (le_max_right _ _))
  have h4 := (le_div_iff₀ (by positivity : 0 < 200 * K)).mp
    (show ρ ≤ ξ / (200 * K) from min_le_right _ _)
  have h5 : ε ≤ ρ * θ / 10000 * δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have h6 : ε ≤ θ ^ 2 / (48 * 10 ^ 6) := (min_le_right _ _).trans (min_le_right _ _)
  have h7 : 100 / K' ≤ θ ^ 2 / (16 * 10 ^ 6) := by rw [div_le_iff₀ hk']; linarith
  exact ⟨ξ, ρ, u, K, K', δ, ε, hη, hθ, hx, hp, min_le_left _ _, le_max_left _ _,
    by unfold ξ; linarith, by unfold u; linarith [sq_nonneg θ], by linarith,
    (div_le_iff₀ hk).mpr (by linarith), le_max_left _ _, h2, he, min_le_left _ _, hd,
    by unfold δ; apply le_of_eq; field_simp, by linarith, by linarith⟩

/-- Under `SuffixParams`, `StockSize` holds for all sufficiently large `R`, uniformly in positive
`n`. -/
theorem SuffixParams.stockSize (h : SuffixParams η θ ξ ρ u K K' δ ε) :
    ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, 0 < n → StockSize n K' R θ ρ δ ε := by
  have he := h.ε0
  have hk : 0 < K' := by linarith [h.K'1]
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop (sq_pos_of_pos he)).eventually_ge_atTop 64,
    eventually_pow_le_exp (80 * K') 1 (by norm_num : (0 : ℝ) < 1 / (8 * 10 ^ 6))]
    with R hr hg hloc n hn
  have hr0 : 0 < R := by linarith
  change 64 ≤ ε ^ 2 * R at hg
  have h1 := mul_le_mul_of_nonneg_right h.K'1 hr0.le
  refine ⟨hn, hr0, h.θ0, h.ρ0, h.K'1, he, h.ε1, h.δ0, h.δ1, h.small, h.large,
    by linarith, ?_, ?_⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
    rw [pow_one, one_div_mul_eq_div] at hloc
    linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (n : ℝ))]

/-- Under `SuffixParams`, for sufficiently large `l`, `SupplySize` holds whenever `n ≥ 1`,
`η l ≤ R ≤ D ≤ l ^ 402`, `d ≤ 3D` and `1 ≤ Δ ≤ l ^ 402`. -/
theorem SuffixParams.supplySize (h : SuffixParams η θ ξ ρ u K K' δ ε) :
    ∀ᶠ l : ℝ in atTop, ∀ (n d : ℕ) (D R Δ : ℝ), 1 ≤ n → η * l ≤ R → R ≤ D →
      (d : ℝ) ≤ 3 * D → D ≤ l ^ 402 → 1 ≤ Δ → Δ ≤ l ^ 402 →
      SupplySize n d D R Δ u ξ ρ K := by
  have hη := h.η0
  have hx := h.ξ0
  have he := Real.isLittleO_log_id_atTop.bound (show 0 < ξ * η / 10 ^ 6 by positivity)
  filter_upwards [eventually_ge_atTop 1, he,
    (tendsto_id.const_mul_atTop (mul_pos hx hη)).eventually_ge_atTop 100000,
    eventually_pow_le_exp 120 402 (show 0 < η / 16000 by positivity)]
    with l hl hlog hbig hexp n d D R Δ hn hr hrd hd hD hΔ hΔ'
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hΔ0 : 0 < Δ := by linarith
  have hl0 : 0 < l := by linarith
  refine ⟨hn, hR, hrd, hd, hΔ, hx, h.ξu, h.ρ0, h.K1, h.cost, h.inv, ?_, ?_⟩
  · have h1 := Real.log_le_log hΔ0 hΔ'
    rw [Real.log_pow] at h1
    push_cast at h1
    simp only [id_eq, Real.norm_of_nonneg (Real.log_nonneg hl), Real.norm_of_nonneg hl0.le] at hlog
    change 100000 ≤ ξ * η * l at hbig
    linarith [mul_le_mul_of_nonneg_left hr hx.le]
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
    refine le_trans ?_ (hexp.trans (Real.exp_le_exp.mpr (by linarith)))
    linarith [one_le_pow₀ hl (n := 402)]

/-- Under `SuffixParams`, for large `n` and `R ≥ η log n` with `K' R ≤ n`, a board subset of
density `K' R / n` fails `Stock` at scale `K' R` with probability at most
`1 / n³ + 1 / n⁴ + exp (-n)`. -/
theorem SuffixParams.stockLaw (h : SuffixParams η θ ξ ρ u K K' δ ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, η * Real.log n ≤ R → K' * R ≤ n →
    pr (completeBoard n) (K' * R / n) (fun P => ¬ Stock P (K' * R) δ ε) ≤
      1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 4 + Real.exp (-(n : ℝ))) := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hε := h.ε0
  have hδ := h.δ0
  have hd : ∀ᶠ D : ℝ in atTop,
      10 ^ 6 ≤ D ∧ 512 ≤ ε ^ 2 * D ∧ 1 ≤ Real.log D ∧ 100 * Real.log D ≤ δ * D := by
    filter_upwards [eventually_ge_atTop (10 ^ 6),
      (tendsto_id.const_mul_atTop (sq_pos_of_pos hε)).eventually_ge_atTop 512,
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.isLittleO_log_id_atTop.bound (show 0 < δ / 100 by positivity)] with D h1 h2 h3 h4
    have h0 : 0 ≤ D := by linarith
    simp only [id_eq, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log D),
      Real.norm_of_nonneg h0] at h4
    exact ⟨h1, h2, h3, by linarith⟩
  obtain ⟨M, hm⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop 100, (hL.const_mul_atTop (show (0 : ℝ) < 10 ^ 10 by
    norm_num)).eventually_ge_atTop M,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 2]
    with n hn hn' hεn R hR hRn
  have h0 := Real.log_natCast_nonneg n
  have hK : 0 < K' := by linarith [h.K'1]
  have h1 : 10 ^ 10 * Real.log n ≤ K' * R := by
    calc _ ≤ K' * η * Real.log n := by gcongr; exact h.K'η
      _ = K' * (η * Real.log n) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨h2, h3, h4, h5⟩ := hm _ (hn'.trans h1)
  have hd' : 0 < K' * R := by linarith
  refine pr_not_stock hn hd' hRn hε h.ε1 hεn h3 (by linarith) ?_ h4 h5
  have hs : √(K' * R * Real.log n) ≤ K' * R / 100000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    linarith [mul_le_mul_of_nonneg_left h1 hd'.le]
  linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
