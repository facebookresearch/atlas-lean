/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.PoleFunctions
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Tactic

/-!
# Series used for the level eleven coordinates

Take the weight-two eta product divided by `q`, half the weight-two
Eisenstein difference and the normalized weight-four series. The first
nine coefficients of these series (the last at `11z`) give the inputs
for the coordinate calculation.
-/

open UpperHalfPlane ModularForm EisensteinSeries PowerSeries MetaMathlibExt
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped ArithmeticFunction.sigma Manifold

noncomputable section

namespace MathlibExt.PartitionCongruences.Eleven

/-- The regular factor of the level eleven eta product. -/
@[expose] public def G : ℂ⟦X⟧ :=
  pentagonalSeries ℂ ^ 2 * expand 11 (by decide) (pentagonalSeries ℂ) ^ 2

/-- Half of the Fourier series of `11 E₂(11z) - E₂(z)`. -/
@[expose] public def H : ℂ⟦X⟧ :=
  C (2 : ℂ)⁻¹ * PowerSeries.mk fun n ↦ (eisensteinTwoCoeff 11 n : ℂ)

/-- The Fourier series of `E₄` as a series of divisor sums. -/
@[expose] public def E : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (σ 3 n : ℂ)

/-- Constant terms of the three inputs to the level eleven calculation. -/
public theorem input_leads :
    constantCoeff G = 1 ∧ constantCoeff H = 5 ∧ constantCoeff E = 1 := by
  refine ⟨by simp [G, euler_lead], ?_, ?_⟩ <;>
    norm_num [H, E, ← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, eisensteinTwoCoeff_zero]

/-- The three inputs have coefficients in any subring of `ℂ`. -/
public theorem input_integral (S : Subring ℂ) :
    G ∈ seriesOver S ∧ H ∈ seriesOver S ∧ E ∈ seriesOver S := by
  refine ⟨mul_mem (pow_mem euler_integral _) (pow_mem (expand_integral _ euler_integral) _),
    mem_seriesOver.mpr fun n ↦ ?_, mem_seriesOver.mpr fun n ↦ ?_⟩
  · by_cases hn : n = 0
    · rw [hn, coeff_zero_eq_constantCoeff_apply, input_leads.2.1]
      norm_num
    rw [H, coeff_C_mul, coeff_mk, eisensteinTwoCoeff_of_ne_zero _ hn]
    push_cast
    rw [← mul_assoc, show (2 : ℂ)⁻¹ * 24 = 12 by norm_num]
    exact mul_mem (by norm_num) (natCast_mem S _)
  · rw [E, coeff_mk]
    split
    · exact one_mem _
    · exact mul_mem (by norm_num) (natCast_mem S _)

/-- The inverse regular factor represents `q/g` on the upper half-plane. -/
public theorem inverse_product : HasQSeries G⁻¹ (seriesParam / Eta.product) := by
  have h := regular_product.reciprocal (show constantCoeff G ≠ 0 by simp [input_leads.1])
    (Eta.product_md.div param_md (fun z ↦ Function.Periodic.qParam_ne_zero _))
    (fun z ↦ div_ne_zero (Eta.product_ne _) (Function.Periodic.qParam_ne_zero _))
  rwa [inv_div] at h

private theorem euler_jet : X ^ 9 ∣ pentagonalSeries ℂ - (1 - X - X ^ 2 + X ^ 5 + X ^ 7) := by
  have absent (i : ℕ) (hi : i < 9)
      (h : ∀ j : ℤ, -2 ≤ j → j ≤ 2 → pentagonal j ≠ i) :
      coeff i (pentagonalSeries ℂ) = 0 := by
    refine coeff_pentagonalSeries_eq_zero _ ?_
    rintro ⟨j, rfl⟩
    have he := two_mul_natCast_pentagonal j
    have hl : -2 ≤ j := by by_contra! hf; nlinarith
    have hu : j ≤ 2 := by by_contra! hf; nlinarith
    exact h j hl hu rfl
  have hp (k : ℤ) (n : ℕ) (e : pentagonal k = n) :
      coeff n (pentagonalSeries ℂ) = (-1 : ℂ) ^ k.natAbs := by
    rw [← e, coeff_pentagonalSeries_pentagonal]
    simp
  rw [X_pow_dvd_iff]
  intro n hn
  interval_cases n <;>
    norm_num [coeff_X_pow, coeff_X, coeff_one, euler_lead,
      hp 1 1 (by rw [pentagonal_def]; decide), hp (-1) 2 (by rw [pentagonal_def]; decide),
      hp 2 5 (by rw [pentagonal_def]; decide), hp (-2) 7 (by rw [pentagonal_def]; decide),
      absent 3 (by decide) (by intro k hk hu; interval_cases k <;> rw [pentagonal_def] <;> decide),
      absent 4 (by decide) (by intro k hk hu; interval_cases k <;> rw [pentagonal_def] <;> decide),
      absent 6 (by decide) (by intro k hk hu; interval_cases k <;> rw [pentagonal_def] <;> decide),
      absent 8 (by decide) (by intro k hk hu; interval_cases k <;> rw [pentagonal_def] <;> decide)]

private theorem expand_jet {a : ℂ⟦X⟧} (h : constantCoeff a = 1) :
    X ^ 9 ∣ expand 11 (by decide) a - 1 := by
  rw [X_pow_dvd_iff]
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0, coeff_zero_eq_constantCoeff_apply, h]
  rw [map_sub, coeff_expand_of_not_dvd _ _ _ (by omega), coeff_one, ite_eq_right hn0, sub_zero]

private theorem product_jet :
    X ^ 9 ∣ G - (1 - 2 * X - X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 - 2 * X ^ 6 - 2 * X ^ 8) := by
  have hd := euler_jet
  have he := expand_jet euler_lead
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hd he ⊢
  let π := Ideal.Quotient.mk (Ideal.span ({(X : ℂ⟦X⟧) ^ 9} : Set ℂ⟦X⟧))
  have hq : π X ^ 9 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  dsimp only [π] at hq
  simp only [G, map_mul, map_pow, hd, he, map_one, map_add, map_sub, map_ofNat]
  ring_nf
  simp (disch := decide) only [fun m (hm : 9 ≤ m) ↦ pow_eq_zero_of_le hm hq,
    zero_mul, add_zero, sub_zero]

private theorem difference_jet :
    X ^ 9 ∣ H - (5 + 12 * X + 36 * X ^ 2 + 48 * X ^ 3 + 84 * X ^ 4 +
      72 * X ^ 5 + 144 * X ^ 6 + 96 * X ^ 7 + 180 * X ^ 8) := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hc (a : ℕ) [a.AtLeastTwo] : (OfNat.ofNat a : ℂ⟦X⟧) = C (a : ℂ) := by rw [map_natCast]; rfl
  simp only [H, hc, map_sub, map_add, coeff_C_mul, coeff_mk, coeff_C, coeff_X_pow, coeff_X]
  interval_cases n <;> norm_num [
    show eisensteinTwoCoeff 11 0 = 10 by decide +kernel,
    show eisensteinTwoCoeff 11 1 = 24 by decide +kernel,
    show eisensteinTwoCoeff 11 2 = 72 by decide +kernel,
    show eisensteinTwoCoeff 11 3 = 96 by decide +kernel,
    show eisensteinTwoCoeff 11 4 = 168 by decide +kernel,
    show eisensteinTwoCoeff 11 5 = 144 by decide +kernel,
    show eisensteinTwoCoeff 11 6 = 288 by decide +kernel,
    show eisensteinTwoCoeff 11 7 = 192 by decide +kernel,
    show eisensteinTwoCoeff 11 8 = 360 by decide +kernel]

/-- After dividing the three series as specified and solving the two
equations for the scaled coordinates, one can remove `X²` and
`X³`, respectively, and the terms through degree five are as displayed. -/
public theorem coordinate_jets {u v a b : ℂ⟦X⟧}
    (hu : G * u = H) (hv : G ^ 2 * v = expand 11 (by decide) E)
    (ha : 3000 * a = u ^ 2 - 24 * X * u - 456 * X ^ 2 - 25 * v)
    (hb : 55 * b = (u - 47 * X) * a - 5 * X ^ 3) :
    ∃ x y, a = X ^ 2 * x ∧ b = X ^ 3 * y ∧
      X ^ 6 ∣ x - (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 + 185 * X ^ 5) ∧
      X ^ 6 ∣ y - (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5) := by
  obtain ⟨h₁, h₂⟩ := input_jets product_jet difference_jet (expand_jet input_leads.2.2) hu hv
  obtain ⟨h₃, h₄⟩ := scaled_jets h₁ h₂ ha hb
  exact unscale h₃ h₄

end MathlibExt.PartitionCongruences.Eleven
