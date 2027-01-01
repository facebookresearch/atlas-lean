/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.StatisticalMechanics.SommerfeldExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!

# Tests for the Sommerfeld expansion of Fermi–Dirac integrals

-/

open MeasureTheory Set Filter Topology Asymptotics Real

namespace PhyslibExtTest.StatisticalMechanics.SommerfeldExpansion

/-!

## A. The density of states of free electrons in three dimensions

-/

/-- For `H = √E` (zero for `E < 0`), as for the density of states of free electrons in three
dimensions, the leading correction at `μ > 0` is `π ^ 2 / 12 * (kB * T) ^ 2 / √μ`, uniformly for `μ`
in a compact interval of positive numbers. -/
example {kB : ℝ} (hkB : 0 < kB) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) :
    (fun q : ℝ × ℝ => (∫ E, √E * (1 / (exp ((E - q.2) / (kB * q.1)) + 1))) -
        ((∫ E in Iic q.2, √E) + π ^ 2 / 12 * (kB * q.1) ^ 2 / √q.2))
      =O[𝓝[>] 0 ×ˢ 𝓟 (Icc μ₁ μ₂)] fun q => (kB * q.1) ^ 4 := by
  have h := (PhyslibExt.StatisticalMechanics.sommerfeld_expansion hkB (H := fun E => √E) (E₀ := 0)
    (C := 1) (p := 1) (μ₁ := μ₁) (μ₂ := μ₂) (fun E hE => sqrt_eq_zero_of_nonpos hE.le)
    continuous_sqrt.locallyIntegrable zero_le_one (fun E => by
      rw [abs_of_nonneg (sqrt_nonneg E), rpow_one, one_mul]
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [le_abs_self E, sq_nonneg |E|, abs_nonneg E])).2.1
    ⟨Ioi 0, isOpen_Ioi, fun μ hμ => hμ₁.trans_le hμ.1,
      fun E hE => (contDiffAt_sqrt (ne_of_gt hE)).contDiffWithinAt⟩
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [prod_mem_prod univ_mem (mem_principal_self (Icc μ₁ μ₂))] with q hq
  have hq2 : 0 < q.2 := hμ₁.trans_le hq.2.1
  rw [(hasDerivAt_sqrt hq2.ne').deriv]
  ring

/-!

## B. A constant density of states

-/

/-- For the unit step `H` at `0`, as for free electrons in two dimensions, every correction at
`μ > 0` vanishes: the integral is `μ + O((kB * T) ^ (2 * N))` for every `N`. -/
example {kB : ℝ} (hkB : 0 < kB) {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    (fun T : ℝ => (∫ E, (Ici (0 : ℝ)).indicator 1 E * (1 / (exp ((E - μ) / (kB * T)) + 1))) - μ)
      =O[𝓝[>] 0] fun T => (kB * T) ^ (2 * N) := by
  have hloc : (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) =ᶠ[𝓝 μ] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hμ] with E hE
    exact indicator_of_mem (mem_Ici.2 (le_of_lt hE)) _
  have h := (PhyslibExt.StatisticalMechanics.sommerfeld_expansion hkB
    (H := (Ici (0 : ℝ)).indicator 1) (E₀ := 0) (C := 1) (p := 0) (μ₁ := μ) (μ₂ := μ)
    (fun E hE => indicator_of_notMem (by simpa using hE) _)
    ((locallyIntegrable_const 1).indicator measurableSet_Ici) le_rfl (fun E => by
      by_cases hE : E ∈ Ici (0 : ℝ) <;> simp [hE])).2.2.1 N
    ⟨Ioi 0, isOpen_Ioi, fun E hE => hμ.trans_le hE.1, contDiffOn_const.congr fun E hE =>
      indicator_of_mem (mem_Ici.2 (le_of_lt hE)) 1⟩
  have h2 := h.comp_tendsto (tendsto_id.prodMk
    (tendsto_principal.2 (Eventually.of_forall fun _ => ⟨le_refl μ, le_refl μ⟩)))
  refine h2.congr' (Eventually.of_forall fun T => ?_) EventuallyEq.rfl
  have h3 : ∫ E in Iic μ, (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) E = μ := by
    rw [setIntegral_indicator measurableSet_Ici, Iic_inter_Ici]
    simp [hμ.le]
  have h4 : ∀ n ∈ Finset.Ico 1 N,
      iteratedDeriv (2 * n - 1) ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) μ = 0 := fun n hn => by
    rw [hloc.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right]
    have := (Finset.mem_Ico.1 hn).1
    omega
  simp only [Function.comp_apply, id_eq, h3]
  rw [Finset.sum_eq_zero fun n hn => by rw [h4 n hn, mul_zero], add_zero]

end PhyslibExtTest.StatisticalMechanics.SommerfeldExpansion
