/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.GeneralizedGronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `WantedExt.Analysis.GeneralizedGronwallWanted.generalized_gronwall`
-/

namespace MathlibExtTest.Analysis.ODE.GeneralizedGronwall

open MeasureTheory WantedExt.Analysis.GeneralizedGronwallWanted

/-- Positive test of `generalized_gronwall` on `[0, 2]` with `α(t) = 1 + t` (monotone),
`β(t) = 1`, and `ψ(t) = 2 * exp t - 1` (which satisfies `ψ(t) = α(t) + ∫₀ᵗ β(s) ψ(s) ds`
exactly): both parts of the theorem yield explicit nonzero bounds at `t = 2`. -/
theorem generalized_gronwall_linear_forcing :
    let ψ : ℝ → ℝ := fun t ↦ 2 * Real.exp t - 1
    let α : ℝ → ℝ := fun t ↦ 1 + t
    let β : ℝ → ℝ := fun _ ↦ 1
    ψ 2 ≤ α 2 + ∫ s in (0 : ℝ)..2, α s * β s * Real.exp (∫ r in s..2, β r) ∧
      ψ 2 ≤ α 2 * Real.exp (∫ s in (0 : ℝ)..2, β s) := by
  intro ψ α β
  have hβ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 2, 0 ≤ β t := fun _ _ ↦ by norm_num [β]
  have hβ_int : IntervalIntegrable β volume 0 2 := intervalIntegrable_const
  have hβψ_int : IntervalIntegrable (fun s ↦ β s * ψ s) volume 0 2 := by
    have hcont : Continuous (fun s : ℝ ↦ 2 * Real.exp s - 1) :=
      (continuous_const.mul Real.continuous_exp).sub continuous_const
    exact (hcont.intervalIntegrable 0 2).congr fun s _ ↦ by simp [β, ψ]
  have hweighted_int : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      IntervalIntegrable (fun s ↦ α s * β s * Real.exp (∫ r in s..t, β r)) volume 0 t := by
    intro t _
    have hcont : Continuous (fun s : ℝ ↦ (1 + s) * 1 * Real.exp (t - s)) :=
      ((continuous_const.add continuous_id).mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.sub continuous_id))
    refine (hcont.intervalIntegrable 0 t).congr fun s _ ↦ ?_
    simp [α, β]
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 2, ψ t ≤ α t + ∫ s in (0 : ℝ)..t, β s * ψ s := by
    intro t _
    have hint : ∫ s in (0 : ℝ)..t, β s * ψ s = 2 * Real.exp t - 2 - t := by
      have h1 : (fun s ↦ β s * ψ s) = fun s ↦ 2 * Real.exp s - 1 := by ext s; simp [β, ψ]
      rw [h1, intervalIntegral.integral_sub
        ((Real.continuous_exp.intervalIntegrable 0 t).const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hint]
    dsimp only [ψ, α]
    linarith
  have h := generalized_gronwall 2 (by norm_num) ψ α β hβ_nonneg hβ_int hβψ_int hweighted_int hψ
  have hα_mono : MonotoneOn α (Set.Icc 0 2) := fun a _ b _ hab ↦ by dsimp only [α]; linarith
  exact ⟨h.1 2 (by norm_num), h.2 hα_mono 2 (by norm_num)⟩

/-- Negative boundary test when `hβ_nonneg` is dropped: on `[0, 5/4]` with `α = 0` (monotone),
`β = -1`, and `ψ(t) = t - 1`, all integrability hypotheses and the integral inequality
`ψ(t) ≤ α(t) + ∫₀ᵗ β(s) ψ(s) ds` hold on `[0, 5/4]`, yet `ψ(5/4) = 1/4 > 0 = α(5/4) exp(-5/4)`. -/
theorem generalized_gronwall_fails_without_beta_nonneg :
    let ψ : ℝ → ℝ := fun t ↦ t - 1
    let α : ℝ → ℝ := fun _ ↦ 0
    let β : ℝ → ℝ := fun _ ↦ -1
    (∀ t ∈ Set.Icc (0 : ℝ) (5 / 4), ψ t ≤ α t + ∫ s in (0 : ℝ)..t, β s * ψ s) ∧
      ¬(ψ (5 / 4) ≤ α (5 / 4) * Real.exp (∫ s in (0 : ℝ)..(5 / 4), β s)) := by
  intro ψ α β
  constructor
  · intro t ht
    have hint : ∫ s in (0 : ℝ)..t, β s * ψ s = t - t ^ 2 / 2 := by
      have h1 : (fun s ↦ β s * ψ s) = fun s ↦ 1 - s := by ext s; dsimp only [β, ψ]; ring
      have hid : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 t :=
        (continuous_id : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 t
      rw [h1, intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring
    rw [hint]
    dsimp only [ψ, α]
    have ht1 : 0 ≤ t := ht.1
    have ht2 : t ≤ 5 / 4 := ht.2
    nlinarith
  · dsimp only [ψ, α]
    norm_num

end MathlibExtTest.Analysis.ODE.GeneralizedGronwall
