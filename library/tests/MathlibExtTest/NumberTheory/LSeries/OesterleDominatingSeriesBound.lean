/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesBound

/-!
# Bounding Oesterlé's `J(U*)` by a dominating Dirichlet series: API checks
-/

@[expose] public section

open Complex MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity
open scoped ComplexOrder

/-- The kernel `K(2)` is nonnegative, here for `d = M = 1` and `σ = 1`. -/
example : 0 ≤ mellinInv 1 (fun s => ((1 : ℝ) : ℂ) ^ (s - 1 / 2) *
    (((1 : ℝ) : ℂ) ^ (s + 1 / 2) * Gamma (s + 1 / 2) ^ 2) * ((s - 1 / 2) ^ 3)⁻¹) 2 :=
  (oesterleIntegral_shift_kernel_nonneg_norm_le one_pos one_pos).2.1 1 2 (by norm_num)
    (by norm_num)

/-- The shift (3.4.1), for `d = M = 1` and `σ = 1`. -/
example (ψ : ℕ → ℂ) (H : ℂ → ℂ) :
    oesterleIntegral 1 1 ψ H (1 + 1 / 2) =
      (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((1 : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I - 1 / 2) *
          (((1 : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I + 1 / 2) *
            Gamma (((1 : ℝ) : ℂ) + t * I + 1 / 2) ^ 2) *
          LSeries ψ (((1 : ℝ) : ℂ) + t * I + 1 / 2) * H (((1 : ℝ) : ℂ) + t * I + 1 / 2) *
            ((((1 : ℝ) : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ :=
  (oesterleIntegral_shift_kernel_nonneg_norm_le one_pos one_pos).1 ψ H 1

/-- The bound (3.4.2) for `Ψ = L(δ, ·) = 1` and `H = 1`, dominated by `φ = δ` itself. -/
example :
    ((‖oesterleIntegral 1 1 LSeries.delta (fun _ => 1) (1 + 1 / 2)‖ : ℝ) : ℂ) ≤
      (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((1 : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I - 1 / 2) *
          (((1 : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + t * I + 1 / 2) *
            Gamma (((1 : ℝ) : ℂ) + t * I + 1 / 2) ^ 2) *
          LSeries (fun n => ((if n = 1 then 1 else 0 : ℝ) : ℂ)) (((1 : ℝ) : ℂ) + t * I) *
            ((((1 : ℝ) : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ := by
  have hδ : (fun n : ℕ => ((if n = 1 then 1 else 0 : ℝ) : ℂ)) = LSeries.delta := by
    funext n; by_cases h : n = 1 <;> simp [LSeries.delta, h]
  refine (oesterleIntegral_shift_kernel_nonneg_norm_le one_pos one_pos).2.2 LSeries.delta
    (fun _ => 1) LSeries.delta (fun n => if n = 1 then 1 else 0) 1 (by norm_num)
    (fun t => by simp [LSeries_delta]) (fun n => by by_cases h : n = 1 <;> simp [LSeries.delta, h])
    ?_
  rw [hδ]
  unfold LSeriesSummable
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  rw [Finset.mem_singleton] at hn
  simp [LSeries.term, LSeries.delta, hn]

#check @oesterleIntegral_shift_kernel_nonneg_norm_le

/-- The transform of `gammaMeasure` at `s = 1/2` is `Γ(1) = 1`. -/
example : ∫ t in Set.Ioi 0, (t : ℂ) ^ (-(1 / 2 : ℂ))
    ∂OesterleDominatingSeriesBound.gammaMeasure = 1 := by
  rw [OesterleDominatingSeriesBound.transform_gammaMeasure (by norm_num)]
  norm_num [Complex.Gamma_one]
