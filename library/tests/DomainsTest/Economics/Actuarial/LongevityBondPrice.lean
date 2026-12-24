/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.LongevityBondPrice
import Mathlib.Tactic.Ring

/-! # Longevity bonds with deterministic and with independent random factors -/

open Actuarial MeasureTheory ProbabilityTheory

-- A constant short rate `ρ` and a constant force of mortality `m` are measurable for the
-- trivial filtrations, which are independent. The two factors are then the deterministic
-- discount factor `exp (-ρ (T - t))` and survival probability `exp (-m T)`.
example {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ρ m t T x : ℝ) (htT : t ≤ T) :
    Q[fun _ => 1 * Real.exp (∫ _ in (0 : ℝ)..t, ρ) / (1 * Real.exp (∫ _ in (0 : ℝ)..T, ρ)) *
        Real.exp (-∫ _ in (0 : ℝ)..T, m) | ⊥ ⊔ ⊥] =ᵐ[Q]
      fun _ => Real.exp (-(ρ * (T - t))) * Real.exp (-(m * T)) := by
  have hind : Indep (⨆ _ : ℝ, (⊥ : MeasurableSpace Ω)) (⨆ _ : ℝ, ⊥) Q := by
    simpa only [iSup_bot] using indep_bot_left (⊥ : MeasurableSpace Ω)
  have h := longevityBond_price_eq_mul Q Q ⟨.rfl, .rfl⟩ (fun _ _ => ρ) (fun _ _ _ => m) 1
    (Filtration.const ℝ ⊥ bot_le) (Filtration.const ℝ ⊥ bot_le) (fun _ => measurable_const)
    (fun _ _ => measurable_const) hind t T x htT
  refine h.trans (Filter.Eventually.of_forall fun _ => ?_)
  simp only [Filtration.const_apply, condExp_const bot_le, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, one_mul]
  rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

-- On a product of two probability spaces, a short rate driven by the first coordinate and a
-- force of mortality driven by the second are independent, and so are the filtrations they
-- generate; the price then factors with genuinely random discount factor and survivor index.
example (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (ρ m : ℝ → ℝ)
    (hρ : Measurable ρ) (hm : Measurable m) (t T x : ℝ) (htT : t ≤ T) :
    (μ₁.prod μ₂)[fun ω => 1 * Real.exp (∫ _ in (0 : ℝ)..t, ρ ω.1) /
        (1 * Real.exp (∫ _ in (0 : ℝ)..T, ρ ω.1)) * Real.exp (-∫ _ in (0 : ℝ)..T, m ω.2) |
        MeasurableSpace.comap Prod.fst inferInstance ⊔
          MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[μ₁.prod μ₂]
      fun ω => (μ₁.prod μ₂)[fun ω => 1 * Real.exp (∫ _ in (0 : ℝ)..t, ρ ω.1) /
          (1 * Real.exp (∫ _ in (0 : ℝ)..T, ρ ω.1)) |
          MeasurableSpace.comap Prod.fst inferInstance] ω *
        (μ₁.prod μ₂)[fun ω => Real.exp (-∫ _ in (0 : ℝ)..T, m ω.2) |
          MeasurableSpace.comap Prod.snd inferInstance] ω := by
  have hind : Indep (MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance)
      (MeasurableSpace.comap (Prod.snd : ℝ × ℝ → ℝ) inferInstance) (μ₁.prod μ₂) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  refine longevityBond_price_eq_mul (μ₁.prod μ₂) (μ₁.prod μ₂) ⟨.rfl, .rfl⟩ (fun _ ω => ρ ω.1)
    (fun _ _ ω => m ω.2) 1 (Filtration.const ℝ _ measurable_fst.comap_le)
    (Filtration.const ℝ _ measurable_snd.comap_le) (fun s => ?_) (fun s y => ?_)
    (by simpa only [Filtration.const_apply, iSup_const] using hind) t T x htT
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    exact measurable_const.mul (hρ.comp (comap_measurable Prod.fst))
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    exact measurable_const.mul (hm.comp (comap_measurable Prod.snd))
