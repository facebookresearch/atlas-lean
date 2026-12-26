/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceWeierstrassPEisensteinLattice
import MathlibExt.Analysis.SpecialFunctions.Elliptic.Homothety
import MathlibExt.NumberTheory.QuadraticForms.RootLattice

/-!
# Tests for the Weierstrass function of the Eisenstein lattice

The examples evaluate the function and its derivative at the two third-period points and
combine the symmetries at the real third-period point.
-/

namespace MathlibExtTest.NumberTheory
namespace ClassNumberBernoulliEulerCongruenceWeierstrassPEisensteinLattice

open Complex MetaMathlibExt
open scoped ComplexConjugate

private noncomputable def p : ℝ := ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ)

private noncomputable def ρ : ℂ := exp (2 * Real.pi * I / 3)

private lemma p_pos : 0 < p := by
  rw [p, eisensteinRealPeriod_eq_beta_gamma.2.1]
  have h := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  positivity

private lemma ρ_im_ne : ρ.im ≠ 0 := by
  rw [ρ, show (2 * (Real.pi : ℂ) * I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

private noncomputable def L : PeriodPair :=
  (PeriodPair.ofTau ρ ρ_im_ne).scale (Units.mk0 (p : ℂ) (ofReal_ne_zero.mpr p_pos.ne'))

private lemma L_periods : L.ω₁ = p ∧ L.ω₂ = p * ρ := by simp [L]

example : L.weierstrassP ((p : ℂ) / 3) * L.derivWeierstrassP ((p : ℂ) / 3) = -27 := by
  obtain ⟨_, hP, _, hD, _⟩ := weierstrassP_eisenstein_lattice L p rfl L_periods.1 L_periods.2
  rw [hP, hD]
  norm_num

example : L.weierstrassP ((1 - ρ) * p / 3) +
    L.derivWeierstrassP ((1 - ρ) * p / 3) = -3 * Real.sqrt 3 * I := by
  obtain ⟨_, _, hP, _, hD⟩ := weierstrassP_eisenstein_lattice L p rfl L_periods.1 L_periods.2
  change L.weierstrassP ((1 - ρ) * p / 3) = 0 at hP
  change L.derivWeierstrassP ((1 - ρ) * p / 3) = _ at hD
  rw [hP, hD, zero_add]

example :
    L.weierstrassP (-(ρ * ((p : ℂ) / 3))) = ρ * conj (L.weierstrassP ((p : ℂ) / 3)) ∧
    L.derivWeierstrassP (-(ρ * ((p : ℂ) / 3))) = -conj (L.derivWeierstrassP ((p : ℂ) / 3)) ∧
    L.derivWeierstrassP ((p : ℂ) / 3) ^ 2 =
      4 * L.weierstrassP ((p : ℂ) / 3) ^ 3 - 27 := by
  obtain ⟨h, h₃, _, _, _⟩ := weierstrassP_eisenstein_lattice L p rfl L_periods.1 L_periods.2
  let u : ℂ := (p : ℂ) / 3
  have hu : u ∉ L.lattice := by
    intro hm
    have hz := L.weierstrassP_coe ⟨u, hm⟩
    change L.weierstrassP ((p : ℂ) / 3) = 0 at hz
    rw [h₃] at hz
    norm_num at hz
  obtain ⟨hP, _, hD, _, hPC, hDC, hs⟩ := h u hu
  change L.weierstrassP (ρ * u) = ρ * L.weierstrassP u at hP
  change L.derivWeierstrassP (ρ * u) = _ at hD
  have hρu : ρ * u ∉ L.lattice := by
    intro hm
    have hz := L.weierstrassP_coe ⟨ρ * u, hm⟩
    change L.weierstrassP (ρ * u) = 0 at hz
    rw [hP, show L.weierstrassP u = 3 from h₃] at hz
    exact (mul_ne_zero (exp_ne_zero _) (by norm_num)) hz
  have hn := h (ρ * u) hρu
  have hCu : conj u = u := by simp [u, map_ofNat]
  rw [hCu] at hPC hDC
  exact ⟨by rw [hn.2.1, hP, ← hPC], by rw [hn.2.2.2.1, hD, ← hDC], hs⟩

end ClassNumberBernoulliEulerCongruenceWeierstrassPEisensteinLattice
end MathlibExtTest.NumberTheory
