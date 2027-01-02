/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinPhiPsiProperties
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues

/-!
# Tests for the Eisenstein elliptic function identities

The real and rotated half-periods exercise the symmetries, derivatives, and cubic and reciprocal
identities. The two punctured limits give a joint limit in the affine plane.
-/

namespace MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinPhiPsiProperties

open Complex Filter
open scoped Topology

private noncomputable def a : ℝ := ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ)

private noncomputable def ρ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem a_pos : 0 < a := by
  change 0 < ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ)
  rw [MetaMathlibExt.eisensteinRealPeriod_eq_beta_gamma.2.1]
  have h : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

private theorem rho_im_pos : 0 < ρ.im := by
  have e : (2 * (Real.pi : ℂ) * I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [ρ, e, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private noncomputable def periods : PeriodPair where
  ω₁ := a
  ω₂ := (a : ℂ) * ρ
  indep := LinearIndependent.pair_iff.mpr fun x y h => by
    have hi : y * (a * ρ.im) = 0 := by
      simpa [Complex.add_im, Complex.mul_im, Complex.real_smul] using congrArg Complex.im h
    have hy : y = 0 := (mul_eq_zero.mp hi).resolve_right (mul_pos a_pos rho_im_pos).ne'
    have hr : x * a = 0 := by
      simpa [hy, Complex.real_smul, Complex.mul_re] using congrArg Complex.re h
    exact ⟨(mul_eq_zero.mp hr).resolve_right a_pos.ne', hy⟩

private noncomputable def φ (u : ℂ) : ℂ :=
  6 * periods.weierstrassP ((a : ℂ) * u) / (9 + periods.derivWeierstrassP ((a : ℂ) * u))

private noncomputable def ψ (u : ℂ) : ℂ :=
  (-9 + periods.derivWeierstrassP ((a : ℂ) * u)) / (9 + periods.derivWeierstrassP ((a : ℂ) * u))

example :
    φ (ρ * (1 / 2)) = ρ * φ (1 / 2) ∧ ψ (ρ * (1 / 2)) = -1 ∧
    φ (starRingEnd ℂ (ρ * (1 / 2))) = starRingEnd ℂ (ρ * φ (1 / 2)) ∧
    ψ (starRingEnd ℂ (ρ * (1 / 2))) = -1 ∧
    HasDerivAt φ (-3 * (a : ℂ)) (1 / 2) ∧
    HasDerivAt ψ (3 * (a : ℂ) * φ (1 / 2) ^ 2) (1 / 2) ∧
    φ (1 / 2) ^ 3 = 2 ∧ φ (-(1 / 2)) = φ (1 / 2) ∧ ψ (-(1 / 2)) = -1 ∧
    2 * (φ (1 / 2))⁻¹ = 3 / periods.weierstrassP ((a : ℂ) * (1 / 2)) := by
  have hall := MetaMathlibExt.eisensteinPhiPsi_properties periods a rfl rfl rfl
  have h₁ : (a : ℂ) * (1 / 2) = periods.ω₁ / 2 := by
    change (a : ℂ) * (1 / 2) = (a : ℂ) / 2
    ring
  have h₂ : (a : ℂ) * (ρ * (1 / 2)) = periods.ω₂ / 2 := by
    change (a : ℂ) * (ρ * (1 / 2)) = (a : ℂ) * ρ / 2
    ring
  have hz₁ : (a : ℂ) * (1 / 2) ∉ periods.lattice :=
    h₁ ▸ periods.ω₁_div_two_notMem_lattice
  have hz₂ : (a : ℂ) * (ρ * (1 / 2)) ∉ periods.lattice :=
    h₂ ▸ periods.ω₂_div_two_notMem_lattice
  have hd₁ : periods.derivWeierstrassP ((a : ℂ) * (1 / 2)) = 0 := by
    apply (periods.derivWeierstrassP_eq_zero_iff hz₁).mpr
    rw [h₁, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    exact periods.ω₁_mem_lattice
  have hd₂ : periods.derivWeierstrassP ((a : ℂ) * (ρ * (1 / 2))) = 0 := by
    apply (periods.derivWeierstrassP_eq_zero_iff hz₂).mpr
    rw [h₂, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    exact periods.ω₂_mem_lattice
  obtain ⟨hφρ, hψρ, -, -, hφ', hψ', hcube⟩ := hall.1 _ hz₁ (by norm_num [hd₁])
  obtain ⟨-, -, hφc, hψc, -, -, -⟩ := hall.1 _ hz₂ (by norm_num [hd₂])
  have hψ : ψ (1 / 2) = -1 := by norm_num [ψ, hd₁]
  change φ (1 / 2) ^ 3 + ψ (1 / 2) ^ 3 = 1 at hcube
  have hc : φ (1 / 2) ^ 3 = 2 := by
    rw [hψ] at hcube
    linear_combination hcube
  have hne : periods.weierstrassP ((a : ℂ) * (1 / 2)) ≠ 0 := by
    intro hz
    norm_num [φ, hz] at hc
  obtain ⟨hφn, hψn, hsum⟩ := hall.2.2.2 _ hz₁ (by norm_num [hd₁])
  change φ (-(1 / 2)) = -φ (1 / 2) / ψ (1 / 2) at hφn
  change ψ (-(1 / 2)) = (ψ (1 / 2))⁻¹ at hψn
  change φ (ρ * (1 / 2)) = ρ * φ (1 / 2) at hφρ
  change ψ (ρ * (1 / 2)) = ψ (1 / 2) at hψρ
  change φ (starRingEnd ℂ (ρ * (1 / 2))) = starRingEnd ℂ (φ (ρ * (1 / 2))) at hφc
  change ψ (starRingEnd ℂ (ρ * (1 / 2))) = starRingEnd ℂ (ψ (ρ * (1 / 2))) at hψc
  change HasDerivAt φ (-3 * (a : ℂ) * ψ (1 / 2) ^ 2) (1 / 2) at hφ'
  have hφn' : φ (-(1 / 2)) = φ (1 / 2) := by
    rw [hψ] at hφn
    simpa using hφn
  refine ⟨hφρ, hψρ.trans hψ, ?_, ?_, ?_, hψ', hc, hφn', ?_, ?_⟩
  · simpa only [hφρ] using hφc
  · rw [hψρ, hψ] at hψc
    simpa only [map_neg, map_one] using hψc
  · rw [hψ] at hφ'
    simpa only [neg_sq, one_pow, mul_one] using hφ'
  · rw [hψ] at hψn
    simpa only [inv_neg, inv_one] using hψn
  · have h := hsum hne
    change (φ (1 / 2))⁻¹ + (φ (-(1 / 2)))⁻¹ = _ at h
    simpa only [hφn', two_mul] using h

example : Tendsto (fun u => (φ u, ψ u)) (𝓝[≠] 0) (𝓝 (0, 1)) := by
  have h := MetaMathlibExt.eisensteinPhiPsi_properties periods a rfl rfl rfl
  exact h.2.1.prodMk_nhds h.2.2.1

end MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinPhiPsiProperties
