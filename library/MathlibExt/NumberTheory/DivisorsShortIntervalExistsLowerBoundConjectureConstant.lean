/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DivisorsShortInterval
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Logic.Godel.GodelBetaFunction
import MathlibExt.InformationTheory.BinaryTypeStirlingBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Many divisors in a short window near `n ^ θ`

For `0 < θ < 1` and `0 < ε < θ` this module builds integers `n` with many divisors in the window
`[n ^ θ, n ^ θ + n ^ (θ - ε)]`. This gives the lower bound
`c √ε (θ (1 - θ)) ^ (3 / 2) (1 / (θ ^ θ (1 - θ) ^ (1 - θ))) ^ (1 / ε) ≤ k`, with `c = 1 / (2 e⁴)`,
for every `k` that bounds the number of such divisors for all `n ≥ 1`.

Let `m` be the largest integer below `1 / ε - 1 / θ` and `j = ⌊θ m⌋ + 1`. The numbers
`a_i = 1 + (K + i + 1) m!` with `i < m` are pairwise coprime (`Nat.coprime_mul_succ`), so the
products of `j` of them are `C(m, j)` distinct divisors of `n = R a_0 ⋯ a_{m-1}`, all between
`(K m!) ^ j` and `((K + m + 1) m!) ^ j`. With `R` chosen so that `n ^ θ > (K₀ m!) ^ j`, the least
`K ≥ K₀` with `n ^ θ ≤ (K m!) ^ j` puts `n ^ θ` just below all these products. Since
`ε (m + (j - θ m) / θ) < 1`, for `K₀` large the window is wider than their spread, so all of them
lie in the window. The binary type bound `InformationTheory.binary_type_stirling_bounds` gives
`C(m, j) ≥ e ^ (m h(j / m)) / √(8 j (m - j) / m)`, where `h` is the binary entropy in nats, and
estimates of `h` compare this with the bound when `m θ (1 - θ) ≥ 1`. When `m θ (1 - θ) < 1` the
bound is at most `1`, and `n = 1` gives `k ≥ 1`.

The construction, the constant and the proof are derived here.

## References

* [Patrick Letendre, *Divisors of an Integer in a Short Interval*
  (Theorem 2 (not read; unverified))][letendre2026divisors]
-/

namespace MetaMathlibExt

namespace LowerBoundConjectureConstant

open Finset Real

-- An upper bound for the binary entropy in nats divided by `θ`.
private theorem entropy_div_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    (-(θ * Real.log θ) - (1 - θ) * Real.log (1 - θ)) / θ ≤ -Real.log θ + 1 := by
  have h1θ : 0 < 1 - θ := by linarith
  have hl : -Real.log (1 - θ) ≤ θ / (1 - θ) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1θ)
    rw [Real.log_inv] at this
    have : (1 - θ)⁻¹ - 1 = θ / (1 - θ) := by field_simp; ring
    linarith
  rw [div_le_iff₀ h0]
  have : (1 - θ) * (-Real.log (1 - θ)) ≤ θ := by
    have := mul_le_mul_of_nonneg_left hl h1θ.le
    rwa [mul_div_cancel₀ _ h1θ.ne'] at this
  nlinarith

private theorem main_regime {θ ε : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hε₀ : 0 < ε)
    {j k : ℕ} (hm : ((j + k : ℕ) : ℝ) ≤ 1 / ε) (hAm : 1 / ε - 1 / θ ≤ ((j + k : ℕ) : ℝ) + 1)
    (hj₁ : θ * ((j + k : ℕ) : ℝ) < j) (hj₂ : (j : ℝ) ≤ θ * ((j + k : ℕ) : ℝ) + 1)
    (hreg : 1 ≤ ((j + k : ℕ) : ℝ) * θ * (1 - θ)) (hj0 : j ≠ 0) (hk0 : k ≠ 0) :
    1 / (2 * exp 4) * √ε * (θ * (1 - θ)) ^ (3 / 2 : ℝ) *
        (1 / (θ ^ θ * (1 - θ) ^ (1 - θ))) ^ (1 / ε) ≤ ((j + k).choose j : ℝ) := by
  have hst := (InformationTheory.binary_type_stirling_bounds j k (Nat.pos_of_ne_zero hj0)
    (Nat.pos_of_ne_zero hk0)).1
  refine le_trans ?_ hst
  push_cast at hm hAm hj₁ hj₂ hreg ⊢
  set J : ℝ := (j : ℝ) with hJ
  set K : ℝ := (k : ℝ) with hK
  have hJ0 : 0 < J := by rw [hJ]; exact_mod_cast Nat.pos_of_ne_zero hj0
  have hK0 : 0 < K := by rw [hK]; exact_mod_cast Nat.pos_of_ne_zero hk0
  have h1θ : 0 < 1 - θ := by linarith
  have hJK : 0 < J + K := by linarith
  have heqH : Real.binEntropy θ = -(θ * Real.log θ) - (1 - θ) * Real.log (1 - θ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_eq_neg]
    ring
  have hH0 := heqH ▸ Real.binEntropy_nonneg hθ₀.le hθ₁.le
  have hH2 := heqH ▸ Real.binEntropy_le_log_two (p := θ)
  have hHθ := entropy_div_le hθ₀ hθ₁
  set t := Real.log θ with ht
  set u := Real.log (1 - θ) with hu
  set hl := -(θ * t) - (1 - θ) * u with hhl
  have ht0 : t < 0 := Real.log_neg hθ₀ hθ₁
  have hu0 : u < 0 := Real.log_neg h1θ (by linarith)
  -- logarithms of both sides
  have hlogT : Real.log (1 / (2 * exp 4) * √ε * (θ * (1 - θ)) ^ (3 / 2 : ℝ) *
      (1 / (θ ^ θ * (1 - θ) ^ (1 - θ))) ^ (1 / ε)) =
      -(Real.log 2 + 4) + Real.log ε / 2 + 3 / 2 * (t + u) + 1 / ε * hl := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_sqrt hε₀.le, one_div, Real.log_inv,
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_mul hθ₀.ne' h1θ.ne',
      one_div (θ ^ θ * (1 - θ) ^ (1 - θ)), Real.log_inv,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hθ₀, Real.log_rpow h1θ, hhl]
    ring
  have hp1 : 1 - J / (J + K) = K / (J + K) := by field_simp; ring
  have hv : (J + K) * (J / (J + K)) * (1 - J / (J + K)) = J * K / (J + K) := by
    rw [hp1]; field_simp
  have hent : (J + K) * Real.binEntropy (J / (J + K)) =
      (J + K) * Real.log (J + K) - J * Real.log J - K * Real.log K := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hp1]
    simp only [Real.negMulLog_eq_neg]
    rw [Real.log_div hJ0.ne' hJK.ne', Real.log_div hK0.ne' hJK.ne']
    field_simp
    ring
  have hlogB : Real.log (exp ((J + K) * Real.binEntropy (J / (J + K))) /
      √(8 * ((J + K) * (J / (J + K)) * (1 - J / (J + K))))) =
      ((J + K) * Real.log (J + K) - J * Real.log J - K * Real.log K) -
        (3 * Real.log 2 + Real.log J + Real.log K - Real.log (J + K)) / 2 := by
    rw [Real.log_div (by positivity) (by rw [hv]; positivity), Real.log_exp, hent, hv,
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_div (by positivity) hJK.ne', Real.log_mul hJ0.ne' hK0.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hLB : 0 < exp ((J + K) * Real.binEntropy (J / (J + K))) /
      √(8 * ((J + K) * (J / (J + K)) * (1 - J / (J + K)))) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by rw [hv]; positivity))
  rw [← Real.log_le_log_iff (by positivity) hLB, hlogT, hlogB]
  -- the elementary estimates
  set f := J - θ * (J + K) with hf
  have hf0 : 0 < f := by rw [hf]; linarith
  have hf1 : f ≤ 1 := by rw [hf]; linarith
  have F1 : J * (Real.log J - Real.log (J + K) - t) ≤ J * (J / ((J + K) * θ) - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < J / ((J + K) * θ) by positivity)
    rw [Real.log_div hJ0.ne' (by positivity), Real.log_mul hJK.ne' hθ₀.ne'] at this
    exact mul_le_mul_of_nonneg_left (by linarith) hJ0.le
  have F2 : K * (Real.log K - Real.log (J + K) - u) ≤ K * (K / ((J + K) * (1 - θ)) - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < K / ((J + K) * (1 - θ)) by positivity)
    rw [Real.log_div hK0.ne' (by positivity), Real.log_mul hJK.ne' h1θ.ne'] at this
    exact mul_le_mul_of_nonneg_left (by linarith) hK0.le
  have F3 : J * (J / ((J + K) * θ) - 1) + K * (K / ((J + K) * (1 - θ)) - 1) =
      f ^ 2 / ((J + K) * θ * (1 - θ)) := by
    rw [hf]; field_simp; ring
  have F4 : f ^ 2 / ((J + K) * θ * (1 - θ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have F5 : -(J * t) - K * u = (J + K) * hl + f * (u - t) := by rw [hhl, hf]; ring
  have F6 : u ≤ f * (u - t) := by
    rcases le_or_gt 0 (u - t) with h | h
    · linarith [mul_nonneg hf0.le h]
    · have := mul_le_mul_of_nonpos_right hf1 h.le
      linarith
  have F7 : (1 / ε - 1 / θ - 1) * hl ≤ (J + K) * hl := mul_le_mul_of_nonneg_right (by linarith) hH0
  have F8 : 1 / θ * hl ≤ -t + 1 := by rw [one_div_mul_eq_div]; exact hHθ
  have F10 : Real.log ε - Real.log 2 - t - u ≤ Real.log (J + K) - Real.log J - Real.log K := by
    have hθJK : (J + K) * θ * (1 - θ) ≤ (J + K) * θ :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have hJle : J ≤ 2 * θ * (J + K) := by linarith
    have hKle : K ≤ (1 - θ) * (J + K) := by linarith
    have hprod : J * K ≤ 2 * θ * (1 - θ) * (J + K) ^ 2 := by
      calc J * K ≤ (2 * θ * (J + K)) * ((1 - θ) * (J + K)) :=
            mul_le_mul hJle hKle hK0.le (by positivity)
        _ = 2 * θ * (1 - θ) * (J + K) ^ 2 := by ring
    have hεJK : ε * (J + K) ≤ 1 := by
      rw [le_div_iff₀ hε₀] at hm; linarith
    have hle : ε / (2 * θ * (1 - θ)) ≤ (J + K) / (J * K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ε * (J * K) ≤ ε * (2 * θ * (1 - θ) * (J + K) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod hε₀.le
        _ = 2 * θ * (1 - θ) * (J + K) * (ε * (J + K)) := by ring
        _ ≤ 2 * θ * (1 - θ) * (J + K) * 1 :=
            mul_le_mul_of_nonneg_left hεJK (by positivity)
        _ = (J + K) * (2 * θ * (1 - θ)) := by ring
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_div hε₀.ne' (by positivity), Real.log_mul (by positivity) h1θ.ne',
      Real.log_mul (by norm_num) hθ₀.ne', Real.log_div hJK.ne' (by positivity),
      Real.log_mul hJ0.ne' hK0.ne'] at this
    linarith
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  linarith [F1, F2, F3, F4, F5, F6, F7, F8, hH2, F10, hl2, ht0, hu0]

-- The small regime: the target is at most `1`.
private theorem small_regime {θ ε : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hε₀ : 0 < ε) (hε : ε < θ)
    {m : ℕ} (hAm : 1 / ε - 1 / θ ≤ (m : ℝ) + 1) (hreg : (m : ℝ) * θ * (1 - θ) < 1) :
    1 / (2 * exp 4) * √ε * (θ * (1 - θ)) ^ (3 / 2 : ℝ) *
        (1 / (θ ^ θ * (1 - θ) ^ (1 - θ))) ^ (1 / ε) ≤ 1 := by
  have h1θ : 0 < 1 - θ := by linarith
  have heqH : Real.binEntropy θ = -(θ * Real.log θ) - (1 - θ) * Real.log (1 - θ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_eq_neg]
    ring
  have hH0 := heqH ▸ Real.binEntropy_nonneg hθ₀.le hθ₁.le
  have hH2 := heqH ▸ Real.binEntropy_le_log_two (p := θ)
  have hHθ := entropy_div_le hθ₀ hθ₁
  set t := Real.log θ with ht
  set u := Real.log (1 - θ) with hu
  set hl := -(θ * t) - (1 - θ) * u with hhl
  have ht0 : t < 0 := Real.log_neg hθ₀ hθ₁
  have hu0 : u < 0 := Real.log_neg h1θ (by linarith)
  -- `hl / (θ (1 - θ)) ≤ 2 - t - u`
  have hθlog : θ * (-t) ≤ 1 - θ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hθ₀)
    rw [Real.log_inv] at h
    have h' := mul_le_mul_of_nonneg_left h hθ₀.le
    rw [mul_sub, mul_inv_cancel₀ hθ₀.ne', mul_one] at h'
    rw [ht]; linarith
  have hHθ' : hl / (1 - θ) ≤ -u + 1 := by
    rw [div_le_iff₀ h1θ, hhl]; nlinarith
  have hprod : hl / (θ * (1 - θ)) ≤ 2 - t - u := by
    have : hl / (θ * (1 - θ)) = hl / θ + hl / (1 - θ) := by field_simp; ring
    linarith
  rw [← Real.log_nonpos_iff (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_sqrt hε₀.le, one_div (2 * exp 4), Real.log_inv,
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_mul hθ₀.ne' h1θ.ne',
    one_div (θ ^ θ * (1 - θ) ^ (1 - θ)), Real.log_inv,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hθ₀, Real.log_rpow h1θ]
  -- `1 / ε ≤ m + 1 + 1 / θ` and `m ≤ 1 / (θ (1 - θ))`
  have hm : (m : ℝ) ≤ 1 / (θ * (1 - θ)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hεθ : Real.log ε ≤ t := Real.log_le_log hε₀ hε.le
  have hpow : 1 / ε * hl ≤ (1 / (θ * (1 - θ)) + 1 + 1 / θ) * hl :=
    mul_le_mul_of_nonneg_right (by linarith) hH0
  have e1 : 1 / (θ * (1 - θ)) * hl ≤ 2 - t - u := by rw [one_div_mul_eq_div]; exact hprod
  have e2 : 1 / θ * hl ≤ -t + 1 := by rw [one_div_mul_eq_div]; exact hHθ
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hhl] at hpow e1 e2 hH2
  nlinarith

-- Products of distinct subsets of pairwise coprime factors larger than one differ.
private theorem prod_injOn {ι : Type*} (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 2 ≤ a i)
    (hco : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → Nat.Coprime (a i) (a i')) :
    Set.InjOn (fun S : Finset ι => ∏ i ∈ S, a i) (s.powerset : Set (Finset ι)) := by
  intro S hS S' hS' h
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hS'
  have sub : ∀ {T T' : Finset ι}, T ⊆ s → T' ⊆ s → ∏ i ∈ T, a i = ∏ i ∈ T', a i → T ⊆ T' := by
    intro T T' hT hT' hTT i hi
    by_contra hni
    have hdvd : a i ∣ ∏ i ∈ T', a i := hTT ▸ Finset.dvd_prod_of_mem a hi
    have hcop : Nat.Coprime (a i) (∏ i ∈ T', a i) :=
      Nat.Coprime.prod_right fun i' hi' => hco i (hT hi) i' (hT' hi') (fun h => hni (h ▸ hi'))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := ha i (hT hi)
    omega
  exact Finset.Subset.antisymm (sub hS hS' h) (sub hS' hS h.symm)

private theorem factor_bounds {m M K i : ℕ} (hM : 1 ≤ M) (hi : i < m) :
    K * M ≤ 1 + (K + i + 1) * M ∧ 1 + (K + i + 1) * M ≤ (K + m + 1) * M := by
  constructor
  · nlinarith
  · have : (K + i + 1) * M + M ≤ (K + m + 1) * M := by
      have : K + i + 1 + 1 ≤ K + m + 1 := by omega
      nlinarith
    omega

private theorem construction {θ ε : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hε₀ : 0 < ε)
    {m j : ℕ} (hj0 : 0 < j) (hjm : j ≤ m) (hf : θ * m < j)
    (hβ : ε * (m + (j - θ * m) / θ) < 1) :
    ∃ n : ℕ, 0 < n ∧
      m.choose j ≤ shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ (θ - ε)) := by
  classical
  set M := m.factorial with hMdef
  have hM : 1 ≤ M := Nat.factorial_pos m
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set f : ℝ := j - θ * m with hfdef
  have hf0 : 0 < f := by rw [hfdef]; linarith
  set β : ℝ := ε * (m + f / θ) with hβdef
  have hβ1 : 0 < 1 - β := by linarith
  set B₀ : ℝ := 2 ^ (1 / θ + 1 + m) with hB₀
  set C : ℝ := 2 * j * (m + 2) * B₀ ^ ε * (M : ℝ) ^ β with hC
  have hC0 : 0 ≤ C := by positivity
  set K₀ : ℕ := max (4 * j * (m + 1) + m + 2) ⌈C ^ (1 / (1 - β))⌉₊ with hK₀
  have hK₀1 : 4 * j * (m + 1) + m + 2 ≤ K₀ := le_max_left _ _
  have hK₀2 : C ^ (1 / (1 - β)) ≤ K₀ := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  set R : ℕ := ⌈(2 : ℝ) ^ (1 / θ) * ((K₀ : ℝ) * M) ^ (f / θ)⌉₊ with hR
  have hK₀pos : (0 : ℝ) < (K₀ : ℝ) * M := by
    have : (1 : ℝ) ≤ K₀ := by exact_mod_cast (show 1 ≤ K₀ by omega)
    positivity
  have hRge : (2 : ℝ) ^ (1 / θ) * ((K₀ : ℝ) * M) ^ (f / θ) ≤ R := Nat.le_ceil _
  have hRle : (R : ℝ) < (2 : ℝ) ^ (1 / θ) * ((K₀ : ℝ) * M) ^ (f / θ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hRge
  -- products and the candidate integers
  let P : ℕ → ℕ := fun K => ∏ i ∈ range m, (1 + (K + i + 1) * M)
  have hPpos : ∀ K, 0 < P K := fun K => Finset.prod_pos fun i _ => by positivity
  have hPlow : ∀ K : ℕ, ((K : ℝ) * M) ^ m ≤ (P K : ℝ) := fun K => by
    have := Finset.pow_card_le_prod (range m) (fun i => 1 + (K + i + 1) * M) (K * M)
      fun i hi => (factor_bounds hM (Finset.mem_range.mp hi)).1
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hPhigh : ∀ K : ℕ, (P K : ℝ) ≤ (((K : ℝ) + m + 1) * M) ^ m := fun K => by
    have := Finset.prod_le_pow_card (range m) (fun i => 1 + (K + i + 1) * M) ((K + m + 1) * M)
      fun i hi => (factor_bounds hM (Finset.mem_range.mp hi)).2
    rw [Finset.card_range] at this
    exact_mod_cast this
  let N : ℕ → ℕ := fun K => R * P K
  have hNcast : ∀ K, ((N K : ℕ) : ℝ) = R * P K := fun K => by push_cast [N]; rfl
  have hRnat : 0 < R := by exact_mod_cast hRpos
  have hNpos : ∀ K, 0 < N K := fun K => Nat.mul_pos hRnat (hPpos K)
  -- `K₀` fails the test `N K ^ θ ≤ (K M) ^ j`
  have hfail : ((K₀ : ℝ) * M) ^ j < ((N K₀ : ℕ) : ℝ) ^ θ := by
    have h1 : ((R : ℝ) * ((K₀ : ℝ) * M) ^ m) ^ θ ≤ ((N K₀ : ℕ) : ℝ) ^ θ := by
      apply Real.rpow_le_rpow (by positivity) _ hθ₀.le
      rw [hNcast]
      exact mul_le_mul_of_nonneg_left (hPlow K₀) hRpos.le
    have hR' : 2 * ((K₀ : ℝ) * M) ^ f ≤ (R : ℝ) ^ θ := by
      have e : ((2 : ℝ) ^ (1 / θ) * ((K₀ : ℝ) * M) ^ (f / θ)) ^ θ = 2 * ((K₀ : ℝ) * M) ^ f := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul hK₀pos.le, one_div_mul_cancel hθ₀.ne', div_mul_cancel₀ _ hθ₀.ne',
          Real.rpow_one]
      rw [← e]; exact Real.rpow_le_rpow (by positivity) hRge hθ₀.le
    have hpow : (((K₀ : ℝ) * M) ^ m) ^ θ = ((K₀ : ℝ) * M) ^ (θ * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK₀pos.le, mul_comm (m : ℝ) θ]
    have h2 : 2 * ((K₀ : ℝ) * M) ^ f * ((K₀ : ℝ) * M) ^ (θ * m) ≤
        ((R : ℝ) * ((K₀ : ℝ) * M) ^ m) ^ θ := by
      rw [Real.mul_rpow hRpos.le (by positivity), hpow]
      exact mul_le_mul_of_nonneg_right hR' (by positivity)
    have h3 : 2 * ((K₀ : ℝ) * M) ^ f * ((K₀ : ℝ) * M) ^ (θ * m) = 2 * ((K₀ : ℝ) * M) ^ j := by
      rw [mul_assoc, ← Real.rpow_add hK₀pos, hfdef,
        show (j : ℝ) - θ * m + θ * m = j by ring, Real.rpow_natCast]
    have : 0 < ((K₀ : ℝ) * M) ^ j := by positivity
    linarith
  -- some `K₁ ≥ K₀` passes the test
  set T : ℝ := ((R : ℝ) ^ θ * 2 ^ (θ * m)) ^ (1 / f) with hT
  set K₁ : ℕ := max K₀ ⌈T⌉₊ with hK₁
  have hK₁K₀ : K₀ ≤ K₁ := le_max_left _ _
  have hgood : ((N K₁ : ℕ) : ℝ) ^ θ ≤ ((K₁ : ℝ) * M) ^ j := by
    have hK₁T : T ≤ K₁ := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hK₁m : (m : ℝ) + 2 ≤ K₁ := by
      have : m + 2 ≤ K₁ := by omega
      exact_mod_cast this
    have hK₁pos : (0 : ℝ) < (K₁ : ℝ) * M := by
      have : (1 : ℝ) ≤ K₁ := by linarith
      positivity
    have hN : ((N K₁ : ℕ) : ℝ) ≤ R * (2 * ((K₁ : ℝ) * M)) ^ m := by
      rw [hNcast]
      refine mul_le_mul_of_nonneg_left ((hPhigh K₁).trans ?_) hRpos.le
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    have hTf : T ^ f = (R : ℝ) ^ θ * 2 ^ (θ * m) := by
      rw [hT, ← Real.rpow_mul (by positivity), one_div_mul_cancel hf0.ne', Real.rpow_one]
    have hTle : (R : ℝ) ^ θ * 2 ^ (θ * m) ≤ ((K₁ : ℝ) * M) ^ f := by
      rw [← hTf]
      apply Real.rpow_le_rpow (by positivity) _ hf0.le
      nlinarith
    calc ((N K₁ : ℕ) : ℝ) ^ θ ≤ ((R : ℝ) * (2 * ((K₁ : ℝ) * M)) ^ m) ^ θ :=
          Real.rpow_le_rpow (by positivity) hN hθ₀.le
      _ = (R : ℝ) ^ θ * 2 ^ (θ * m) * ((K₁ : ℝ) * M) ^ (θ * m) := by
          rw [Real.mul_rpow hRpos.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hK₁pos.le,
            mul_comm (m : ℝ) θ,
            mul_assoc]
      _ ≤ ((K₁ : ℝ) * M) ^ f * ((K₁ : ℝ) * M) ^ (θ * m) :=
          mul_le_mul_of_nonneg_right hTle (by positivity)
      _ = ((K₁ : ℝ) * M) ^ j := by
          rw [← Real.rpow_add hK₁pos, hfdef, show (j : ℝ) - θ * m + θ * m = j by ring,
            Real.rpow_natCast]
  -- the first `K ≥ K₀` that passes the test
  have hex : ∃ K, K₀ ≤ K ∧ ((N K : ℕ) : ℝ) ^ θ ≤ ((K : ℝ) * M) ^ j := ⟨K₁, hK₁K₀, hgood⟩
  obtain ⟨hKK₀, hKgood⟩ := Nat.find_spec hex
  set K := Nat.find hex with hKdef
  have hKne : K ≠ K₀ := fun h => by rw [h] at hKgood; linarith
  have hKgt : K₀ < K := lt_of_le_of_ne hKK₀ (Ne.symm hKne)
  have hprev : ¬ (K₀ ≤ K - 1 ∧ ((N (K - 1) : ℕ) : ℝ) ^ θ ≤ (((K - 1 : ℕ) : ℝ) * M) ^ j) :=
    Nat.find_min hex (by omega)
  have hprev' : (((K - 1 : ℕ) : ℝ) * M) ^ j < ((N (K - 1) : ℕ) : ℝ) ^ θ := by
    rw [not_and, not_le] at hprev; exact hprev (by omega)
  have hNmono : N (K - 1) ≤ N K := by
    change R * P (K - 1) ≤ R * P K
    apply Nat.mul_le_mul_left
    have : ∏ i ∈ range m, (1 + (K - 1 + i + 1) * M) ≤
        ∏ i ∈ range m, (1 + (K - 1 + 1 + i + 1) * M) :=
      Finset.prod_le_prod fun i _ => by nlinarith
    rwa [show K - 1 + 1 = K by omega] at this
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hKpos : (0 : ℝ) < K := by linarith
  have hUpos : (0 : ℝ) < (K : ℝ) * M := by positivity
  have hlow : (1 - (j : ℝ) / K) * ((K : ℝ) * M) ^ j < ((N K : ℕ) : ℝ) ^ θ := by
    have h1 : (((K - 1 : ℕ) : ℝ) * M) ^ j < ((N K : ℕ) : ℝ) ^ θ :=
      hprev'.trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNmono) hθ₀.le)
    have h2 : (1 - (j : ℝ) / K) * ((K : ℝ) * M) ^ j ≤ (((K - 1 : ℕ) : ℝ) * M) ^ j := by
      have hb : 1 - (j : ℝ) / K ≤ (((K - 1 : ℕ) : ℝ) / K) ^ j := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -1 / K by
          rw [le_div_iff₀ hKpos]; linarith) j
        have e1 : ((K : ℝ) - 1) / K = 1 + -1 / K := by field_simp; ring
        have e2 : 1 - (j : ℝ) / K = 1 + j * (-1 / K) := by ring
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, e1, e2]
        exact h
      have e : (((K - 1 : ℕ) : ℝ) * M) ^ j = (((K - 1 : ℕ) : ℝ) / K) ^ j * ((K : ℝ) * M) ^ j := by
        rw [← mul_pow]; congr 1; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right hb (by positivity)
    linarith
  -- the size of `N K`
  set n := N K with hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hNpos K
  have hKm : (m : ℝ) + 2 ≤ K := by
    have : m + 2 ≤ K := by omega
    exact_mod_cast this
  have hKj : 4 * (j : ℝ) * (m + 1) ≤ K := by
    have : 4 * j * (m + 1) ≤ K := by omega
    exact_mod_cast this
  have hKC : C ≤ (K : ℝ) ^ (1 - β) := by
    have hK₀K : (K₀ : ℝ) ≤ K := by exact_mod_cast hKK₀
    calc C = (C ^ (1 / (1 - β))) ^ (1 - β) := by
          rw [← Real.rpow_mul hC0, one_div_mul_cancel hβ1.ne', Real.rpow_one]
      _ ≤ (K : ℝ) ^ (1 - β) := Real.rpow_le_rpow (by positivity) (hK₀2.trans hK₀K) hβ1.le
  have hnle : (n : ℝ) ≤ B₀ * ((K : ℝ) * M) ^ (m + f / θ) := by
    have hKM1 : (1 : ℝ) ≤ (K : ℝ) * M := one_le_mul_of_one_le_of_one_le hK1 hMR
    have hfθ : 0 ≤ f / θ := div_nonneg hf0.le hθ₀.le
    have hR2 : (R : ℝ) ≤ 2 ^ (1 / θ + 1) * ((K : ℝ) * M) ^ (f / θ) := by
      have hmono : ((K₀ : ℝ) * M) ^ (f / θ) ≤ ((K : ℝ) * M) ^ (f / θ) := by
        apply Real.rpow_le_rpow hK₀pos.le _ hfθ
        have : (K₀ : ℝ) ≤ K := by exact_mod_cast hKK₀
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h1 : (1 : ℝ) ≤ ((K : ℝ) * M) ^ (f / θ) := Real.one_le_rpow hKM1 hfθ
      have h2 : (1 : ℝ) ≤ 2 ^ (1 / θ) := Real.one_le_rpow (by norm_num) (by positivity)
      have h3 : (1 : ℝ) ≤ 2 ^ (1 / θ) * ((K : ℝ) * M) ^ (f / θ) :=
        one_le_mul_of_one_le_of_one_le h2 h1
      have h4 : (2 : ℝ) ^ (1 / θ) * ((K₀ : ℝ) * M) ^ (f / θ) ≤
          2 ^ (1 / θ) * ((K : ℝ) * M) ^ (f / θ) := mul_le_mul_of_nonneg_left hmono (by positivity)
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      linarith
    have hP2 : (P K : ℝ) ≤ 2 ^ m * ((K : ℝ) * M) ^ m := by
      refine (hPhigh K).trans ?_
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      calc ((K : ℝ) + m + 1) * M ≤ (2 * K) * M :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * ((K : ℝ) * M) := by ring
    calc (n : ℝ) = R * P K := hNcast K
      _ ≤ (2 ^ (1 / θ + 1) * ((K : ℝ) * M) ^ (f / θ)) * (2 ^ m * ((K : ℝ) * M) ^ m) :=
          mul_le_mul hR2 hP2 (by positivity) (by positivity)
      _ = B₀ * ((K : ℝ) * M) ^ (m + f / θ) := by
          have e1 : (2 : ℝ) ^ (1 / θ + 1 + (m : ℝ)) = 2 ^ (1 / θ) * 2 * 2 ^ m := by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
              Real.rpow_natCast]
          have e2 : ((K : ℝ) * M) ^ ((m : ℝ) + f / θ) =
              ((K : ℝ) * M) ^ m * ((K : ℝ) * M) ^ (f / θ) := by
            rw [Real.rpow_add hUpos, Real.rpow_natCast]
          have e3 : (2 : ℝ) ^ (1 / θ + 1) = 2 ^ (1 / θ) * 2 := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
          rw [hB₀, e1, e2, e3]
          ring
  -- `n ^ (-ε)` is not too small
  have hz : 2 * j * (m + 2) / K ≤ (n : ℝ) ^ (-ε) := by
    have hnε : (n : ℝ) ^ ε ≤ B₀ ^ ε * (M : ℝ) ^ β * (K : ℝ) ^ β := by
      calc (n : ℝ) ^ ε ≤ (B₀ * ((K : ℝ) * M) ^ (m + f / θ)) ^ ε :=
            Real.rpow_le_rpow hnpos.le hnle hε₀.le
        _ = B₀ ^ ε * (M : ℝ) ^ β * (K : ℝ) ^ β := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hUpos.le,
              Real.mul_rpow hKpos.le (by positivity), hβdef, mul_comm (m + f / θ) ε]
            ring
    rw [Real.rpow_neg hnpos.le, div_le_iff₀ hKpos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc 2 * (j : ℝ) * (m + 2) * (n : ℝ) ^ ε ≤
          2 * j * (m + 2) * (B₀ ^ ε * (M : ℝ) ^ β * (K : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left hnε (by positivity)
      _ = C * (K : ℝ) ^ β := by rw [hC]; ring
      _ ≤ (K : ℝ) ^ (1 - β) * (K : ℝ) ^ β := mul_le_mul_of_nonneg_right hKC (by positivity)
      _ = K := by rw [← Real.rpow_add hKpos, sub_add_cancel, Real.rpow_one]
  -- every product of `j` of the factors lies in the window
  have hwin : ∀ S ∈ (range m).powersetCard j,
      (n : ℝ) ^ θ ≤ ((∏ i ∈ S, (1 + (K + i + 1) * M) : ℕ) : ℝ) ∧
        ((∏ i ∈ S, (1 + (K + i + 1) * M) : ℕ) : ℝ) ≤ (n : ℝ) ^ θ + (n : ℝ) ^ (θ - ε) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨hSsub, hScard⟩ := hS
    have hlo := Finset.pow_card_le_prod S (fun i => 1 + (K + i + 1) * M) (K * M)
      fun i hi => (factor_bounds hM (Finset.mem_range.mp (hSsub hi))).1
    have hhi := Finset.prod_le_pow_card S (fun i => 1 + (K + i + 1) * M) ((K + m + 1) * M)
      fun i hi => (factor_bounds hM (Finset.mem_range.mp (hSsub hi))).2
    rw [hScard] at hlo hhi
    have hlo' : ((K : ℝ) * M) ^ j ≤ ((∏ i ∈ S, (1 + (K + i + 1) * M) : ℕ) : ℝ) := by
      exact_mod_cast hlo
    have hhi' : ((∏ i ∈ S, (1 + (K + i + 1) * M) : ℕ) : ℝ) ≤ (((K : ℝ) + m + 1) * M) ^ j := by
      exact_mod_cast hhi
    refine ⟨hKgood.trans hlo', hhi'.trans ?_⟩
    set z := (n : ℝ) ^ (-ε) with hzdef
    have hz1 : z ≤ 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hNpos K
      exact Real.rpow_le_one_of_one_le_of_nonpos this (by linarith)
    have hsplit : (n : ℝ) ^ (θ - ε) = (n : ℝ) ^ θ * z := by
      rw [hzdef, sub_eq_add_neg, Real.rpow_add hnpos]
    rw [hsplit]
    have hfac : (((K : ℝ) + m + 1) * M) ^ j = (1 + ((m : ℝ) + 1) / K) ^ j * ((K : ℝ) * M) ^ j := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [hfac]
    have hjm1 : (j : ℝ) * (((m : ℝ) + 1) / K) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hKpos]
      have : (j : ℝ) * (m + 1) ≤ 4 * j * (m + 1) := by
        have : (0 : ℝ) ≤ j * (m + 1) := by positivity
        linarith
      linarith
    have hx : (1 + ((m : ℝ) + 1) / K) ^ j ≤ 1 + 2 * (j * (((m : ℝ) + 1) / K)) := by
      calc (1 + ((m : ℝ) + 1) / K) ^ j ≤ (Real.exp (((m : ℝ) + 1) / K)) ^ j := by
            apply pow_le_pow_left₀ (by positivity)
            have := Real.add_one_le_exp (((m : ℝ) + 1) / K)
            linarith
        _ = Real.exp (j * (((m : ℝ) + 1) / K)) := by rw [← Real.exp_nat_mul]
        _ ≤ 1 + 2 * (j * (((m : ℝ) + 1) / K)) := by
            have h := Real.exp_bound' (by positivity) hjm1 (n := 1) one_pos
            norm_num at h
            linarith
    have hsum : 2 * (j : ℝ) * (m + 2) / K = 2 * (j * (((m : ℝ) + 1) / K)) + 2 * (j / K) := by
      field_simp; ring
    have hyz : (j : ℝ) / K * z ≤ j / K := mul_le_of_le_one_right (by positivity) hz1
    have hmid : 1 + 2 * (j * (((m : ℝ) + 1) / K)) ≤ (1 - (j : ℝ) / K) * (1 + z) := by
      have e : (1 - (j : ℝ) / K) * (1 + z) = 1 + z - j / K - j / K * z := by ring
      rw [e]
      linarith [hz, hsum, hyz]
    calc (1 + ((m : ℝ) + 1) / K) ^ j * ((K : ℝ) * M) ^ j
        ≤ (1 + 2 * (j * (((m : ℝ) + 1) / K))) * ((K : ℝ) * M) ^ j :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ ≤ (1 - (j : ℝ) / K) * (1 + z) * ((K : ℝ) * M) ^ j :=
          mul_le_mul_of_nonneg_right hmid (by positivity)
      _ = ((1 - (j : ℝ) / K) * ((K : ℝ) * M) ^ j) * (1 + z) := by ring
      _ ≤ (n : ℝ) ^ θ * (1 + z) := mul_le_mul_of_nonneg_right hlow.le (by positivity)
      _ = (n : ℝ) ^ θ + (n : ℝ) ^ θ * z := by ring
  -- count the products
  refine ⟨n, hNpos K, ?_⟩
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ i ∈ S, (1 + (K + i + 1) * M))
      ((range m).powersetCard j : Set (Finset ℕ)) := by
    refine (prod_injOn (range m) (fun i => 1 + (K + i + 1) * M) (fun i _ => ?_) ?_).mono ?_
    · have : 1 ≤ (K + i + 1) * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    · intro i hi i' hi' hii'
      rw [Finset.mem_range] at hi hi'
      rw [add_comm 1, add_comm 1]
      rcases lt_or_gt_of_ne hii' with h | h
      · exact Nat.coprime_mul_succ (Nat.dvd_factorial (by omega) (by omega))
      · exact (Nat.coprime_mul_succ (Nat.dvd_factorial (by omega) (by omega))).symm
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hS.1)
  have hsub : ((range m).powersetCard j).image
      (fun S : Finset ℕ => ∏ i ∈ S, (1 + (K + i + 1) * M)) ⊆
      n.divisors.filter fun e : ℕ =>
        (n : ℝ) ^ θ ≤ (e : ℝ) ∧ (e : ℝ) ≤ (n : ℝ) ^ θ + (n : ℝ) ^ (θ - ε) := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨S, hS, rfl⟩ := he
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, (hNpos K).ne'⟩, hwin S hS⟩
    exact Dvd.dvd.mul_left
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powersetCard.mp hS).1) R
  calc m.choose j = ((range m).powersetCard j).card := by
        rw [Finset.card_powersetCard, Finset.card_range]
    _ = (((range m).powersetCard j).image
          (fun S : Finset ℕ => ∏ i ∈ S, (1 + (K + i + 1) * M))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

end LowerBoundConjectureConstant

open LowerBoundConjectureConstant

/-- **Lower bound for constants bounding divisors in short windows.** There is an absolute
constant $c > 0$ with the following property. Let $\theta$, $\varepsilon$ and $k$ be real numbers
with $0 < \theta < 1$ and $0 < \varepsilon < \theta$, and suppose that for every integer $n \ge 1$
the number of divisors $d$ of $n$ with $n^\theta \le d \le n^\theta + n^{\theta - \varepsilon}$ is
at most $k$. Then $c \sqrt{\varepsilon} \, (\theta(1 - \theta))^{3/2} \,
\left(1 / (\theta^\theta (1 - \theta)^{1 - \theta})\right)^{1/\varepsilon} \le k$.

Source: Patrick Letendre, *Divisors of an Integer in a Short Interval*, INTEGERS 26 (2026),
Article A115, Theorem 2 (`integers-2026-A115-thm-2`). -/
public theorem exists_lower_bound_conjecture_constant :
    ∃ c : ℝ, 0 < c ∧ ∀ θ ε k : ℝ, 0 < θ → θ < 1 → 0 < ε → ε < θ →
      (∀ n : ℕ, 1 ≤ n →
        (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ (θ - ε)) : ℝ) ≤ k) →
      c * Real.sqrt ε * (θ * (1 - θ)) ^ (3 / 2 : ℝ) *
          (1 / (θ ^ θ * (1 - θ) ^ (1 - θ))) ^ (1 / ε) ≤ k := by
  refine ⟨1 / (2 * Real.exp 4), by positivity, ?_⟩
  intro θ ε k hθ₀ hθ₁ hε₀ hε hk
  -- `n = 1` has the divisor `1` in its window, so `k ≥ 1`.
  have hk1 : 1 ≤ k := by
    have h := hk 1 le_rfl
    have hD : shortIntervalDivisorCount 1 (((1 : ℕ) : ℝ) ^ θ) (((1 : ℕ) : ℝ) ^ (θ - ε)) = 1 := by
      norm_num [shortIntervalDivisorCount, Finset.filter_singleton]
    rw [hD, Nat.cast_one] at h
    exact h
  have hA : 0 < 1 / ε - 1 / θ := by
    have := one_div_lt_one_div_of_lt hε₀ hε
    linarith
  set m : ℕ := ⌈1 / ε - 1 / θ⌉₊ - 1 with hm
  have hceil : 1 ≤ ⌈1 / ε - 1 / θ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hA).ne'
  have hmcast : (m : ℝ) = ⌈1 / ε - 1 / θ⌉₊ - 1 := by
    rw [hm, Nat.cast_sub hceil, Nat.cast_one]
  have hmA : (m : ℝ) < 1 / ε - 1 / θ := by
    have := Nat.ceil_lt_add_one hA.le
    linarith
  have hAm : 1 / ε - 1 / θ ≤ (m : ℝ) + 1 := by
    have := Nat.le_ceil (1 / ε - 1 / θ)
    linarith
  by_cases hreg : 1 ≤ (m : ℝ) * θ * (1 - θ)
  · -- Many divisors: `C(m, j)` of them for `j = ⌊θ m⌋ + 1`.
    have hθm0 : 0 ≤ θ * m := by positivity
    set j : ℕ := ⌊θ * m⌋₊ + 1 with hj
    have hj₁ : θ * m < j := by
      rw [hj]; push_cast; exact Nat.lt_floor_add_one _
    have hj₂ : (j : ℝ) ≤ θ * m + 1 := by
      rw [hj]; push_cast; linarith [Nat.floor_le hθm0]
    have hjm : j < m := by
      have hm1 : 1 < (m : ℝ) * (1 - θ) := by
        have : (m : ℝ) * θ * (1 - θ) < (m : ℝ) * (1 - θ) := by
          have : 0 < (m : ℝ) * (1 - θ) := by
            by_contra hcon
            push Not at hcon
            have : (m : ℝ) * θ * (1 - θ) ≤ 0 := by
              have h' : (m : ℝ) * θ * (1 - θ) = θ * ((m : ℝ) * (1 - θ)) := by ring
              rw [h']; exact mul_nonpos_of_nonneg_of_nonpos hθ₀.le hcon
            linarith
          have h' : (m : ℝ) * θ * (1 - θ) = θ * ((m : ℝ) * (1 - θ)) := by ring
          rw [h']; nlinarith
        linarith
      have : (j : ℝ) < m := by nlinarith
      exact_mod_cast this
    have hβ : ε * (m + (j - θ * m) / θ) < 1 := by
      have hle : (j - θ * m) / θ ≤ 1 / θ := div_le_div_of_nonneg_right (by linarith) hθ₀.le
      have hlt : (m : ℝ) + 1 / θ < 1 / ε := by linarith
      calc ε * (m + (j - θ * m) / θ) ≤ ε * (m + 1 / θ) :=
            mul_le_mul_of_nonneg_left (by linarith) hε₀.le
        _ < ε * (1 / ε) := mul_lt_mul_of_pos_left hlt hε₀
        _ = 1 := by field_simp
    obtain ⟨n, hn, hcount⟩ := construction hθ₀ hθ₁ hε₀ (Nat.succ_pos _) hjm.le hj₁ hβ
    have hck : (m.choose j : ℝ) ≤ k := (Nat.cast_le.mpr hcount).trans (hk n hn)
    obtain ⟨k', hk'⟩ : ∃ k', m = j + k' := ⟨m - j, by omega⟩
    have hk'0 : k' ≠ 0 := by omega
    have hmk : ((j + k' : ℕ) : ℝ) = m := by rw [← hk']
    have hθinv : 0 < 1 / θ := one_div_pos.mpr hθ₀
    have hmain := main_regime hθ₀ hθ₁ hε₀ (j := j) (k := k') (by rw [hmk]; linarith)
      (by rw [hmk]; exact hAm) (by rw [hmk]; exact hj₁) (by rw [hmk]; exact hj₂)
      (by rw [hmk]; exact hreg) (Nat.succ_ne_zero _) hk'0
    rw [← hk'] at hmain
    exact hmain.trans hck
  · -- Few divisors: the bound is at most `1`.
    push Not at hreg
    exact (small_regime hθ₀ hθ₁ hε₀ hε hAm hreg).trans hk1

end MetaMathlibExt
