/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauZeros

open Filter Asymptotics MetaMathlibExt

-- No tuple resonates when no `x * ℓ ^ m` is an integer.
example (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hℓF : F.coeff ℓ ≠ 0) (hmin : ∀ n, 2 ≤ n → n < ℓ → F.coeff n = 0) (x : ℝ) (hx : 1 < x)
    (hn : ∀ m n : ℕ, (n : ℝ) ≠ x * (ℓ : ℝ) ^ m) (E₂ E₁ τ : ℝ)
    (h₁ : ∀ s : ℂ, E₁ ≤ s.re → iteratedDeriv k F.toFun s ≠ 0)
    (h₂ : ∀ s : ℂ, s.re ≤ E₂ → τ ≤ |s.im| → iteratedDeriv k F.toFun s ≠ 0) :
    (fun T : ℝ ↦ ∑ᶠ ρ ∈ {ρ : ℂ | E₂ < ρ.re ∧ ρ.re < E₁ ∧ 0 < ρ.im ∧ ρ.im < T ∧
        iteratedDeriv k F.toFun ρ = 0},
      (analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - 0) ρ : ℂ) * (x : ℂ) ^ ρ)
      =O[atTop] Real.log := by
  simpa only [hn, and_false, ite_false, tsum_zero, mul_zero, sub_zero] using
    F.sum_zero_pow k hk ℓ hℓ hℓF hmin x hx E₂ E₁ τ h₁ h₂

-- For `ℓ = 2` and `x = 3 / 2` only the tuples `(3)` and `(2, 3)` resonate, one of each length.
example (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (h2 : F.coeff 2 ≠ 0) (E₂ E₁ τ : ℝ)
    (h₁ : ∀ s : ℂ, E₁ ≤ s.re → iteratedDeriv k F.toFun s ≠ 0)
    (h₂ : ∀ s : ℂ, s.re ≤ E₂ → τ ≤ |s.im| → iteratedDeriv k F.toFun s ≠ 0) :
    (fun T : ℝ ↦ (∑ᶠ ρ ∈ {ρ : ℂ | E₂ < ρ.re ∧ ρ.re < E₁ ∧ 0 < ρ.im ∧ ρ.im < T ∧
          iteratedDeriv k F.toFun ρ = 0},
        (analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - 0) ρ : ℂ) *
          ((3 / 2 : ℝ) : ℂ) ^ ρ) -
        ((T / (2 * Real.pi) : ℝ) : ℂ) *
          ((Real.log 2 - Real.log 3) * (Real.log 3 : ℂ) ^ k * F.coeff 3 /
            ((Real.log 2 : ℂ) ^ k * F.coeff 2)))
      =O[atTop] Real.log := by
  have h := F.sum_zero_pow k hk 2 le_rfl h2 (fun n hn hn' ↦ by omega) (3 / 2) (by norm_num)
    E₂ E₁ τ h₁ h₂
  convert h using 5
  symm
  rw [tsum_eq_sum (s := {⟨0, ![3]⟩, ⟨1, ![2, 3]⟩})]
  · have hlog : Complex.log 2 ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
    rw [Finset.sum_pair (by simp)]
    norm_num [Fin.prod_univ_succ]
    field_simp
    ring
  · rintro ⟨l, n⟩ hp
    refine ite_eq_right fun ⟨h0, hi, hx⟩ ↦ hp ?_
    have hn : ∏ i, n i = 3 * 2 ^ l := by
      have : ((∏ i, n i : ℕ) : ℝ) = ((3 * 2 ^ l : ℕ) : ℝ) := by
        rw [hx]
        push_cast
        ring
      exact_mod_cast this
    rw [Fin.prod_univ_succ] at hn
    have hle : 3 ^ l ≤ ∏ i : Fin l, n i.succ := by
      simpa using Finset.univ.pow_card_le_prod (fun i : Fin l ↦ n i.succ) 3 fun i _ ↦ hi i
    match l with
    | 0 =>
      have : n = ![3] := by
        ext i
        fin_cases i
        simpa using hn
      simp [this]
    | 1 =>
      have hn : n 0 * n 1 = 6 := by simpa using hn
      have hn1 : 3 ≤ n 1 := hi 0
      have hn0 : n 0 = 2 := by nlinarith
      have hn1 : n 1 = 3 := by rw [hn0] at hn; omega
      have : n = ![2, 3] := by
        ext i
        fin_cases i <;> assumption
      simp [this]
    | m + 2 =>
      have h := hn ▸ Nat.mul_le_mul h0 hle
      rw [pow_add, pow_add] at h
      have := Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) m
      have := Nat.two_pow_pos m
      omega
