/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Operations on convergent Fourier series of period one

A power series represents a function on the whole upper half-plane
when it sums to that function at every Fourier parameter. We use this
description also for functions with a pole after multiplying by a
suitable power of the parameter.
-/

open Function UpperHalfPlane PowerSeries Filter
open scoped Manifold Topology

namespace MathlibExt.PartitionCongruences

/-- The Fourier parameter of period one on the upper half-plane. -/
@[expose] public noncomputable def seriesParam (z : ℍ) : ℂ := Periodic.qParam 1 z

end MathlibExt.PartitionCongruences

open MathlibExt.PartitionCongruences

namespace MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein.HasQSeries

variable {a b : ℂ⟦X⟧} {f g : ℍ → ℂ}

/-- A series that represents a function throughout the upper half-plane
has constant coefficient equal to its limit at infinity, by
`UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion`. -/
public theorem limit (h : HasQSeries a f) : Tendsto f atImInfty (𝓝 (constantCoeff a)) := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact tendsto_atImInfty_of_hasSum_qExpansion (c := fun m ↦ coeff m a) one_pos h

/-- If two series represent the same function on the upper half-plane,
they agree coefficientwise. -/
public theorem unique (ha : HasQSeries a f) (hb : HasQSeries b f) : a = b := by
  have h : HasQSeries (a - b) 0 := by simpa only [sub_self] using ha.sub hb
  have hz : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
    simp only [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
    exact analyticAt_const
  rw [← sub_eq_zero]
  ext1 n
  simpa only [ContinuousMap.coe_zero, qExpansion_zero] using
    qExpansion_coeff_unique (0 : C(ℍ, ℂ)) (c := fun m ↦ coeff m (a - b)) one_pos hz h n

/-- A single power series represents at most one function on the upper half-plane. -/
public theorem unique_fun (hf : HasQSeries a f) (hg : HasQSeries a g) : f = g :=
  funext fun z ↦ (hf z).unique (hg z)

/-- The series `X` represents the period-one Fourier parameter, by
`HasQSeries.monomial` with exponent and coefficient one. -/
public theorem variable_series : HasQSeries X seriesParam := by
  change HasQSeries X (fun z : ℍ ↦ Periodic.qParam 1 z)
  simpa only [map_one, one_mul, pow_one] using monomial 1 1

/-- The constant series `C c` represents the constant function of value `c`,
by `HasQSeries.monomial` at exponent zero. -/
public theorem constant (c : ℂ) : HasQSeries (PowerSeries.C c) (fun _ ↦ c) := by
  simpa only [pow_zero, mul_one] using monomial 0 c

/-- If `Xⁿ a` represents `qⁿ f` on the upper half-plane, then `a` represents `f`. -/
public theorem unshift (n : ℕ) (h : HasQSeries (X ^ n * a) (seriesParam ^ n * f)) :
    HasQSeries a f := by
  intro z
  have hq : seriesParam z ^ n ≠ 0 := pow_ne_zero _ (Periodic.qParam_ne_zero _)
  have h0 : ∑ i ∈ Finset.range n, coeff i (X ^ n * a) * seriesParam z ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)), zero_mul]
  have hs : HasSum (fun i ↦ coeff i (X ^ n * a) * seriesParam z ^ i)
      ((seriesParam z ^ n * f z) + ∑ i ∈ Finset.range n, coeff i (X ^ n * a) * seriesParam z ^ i) :=
    by rw [h0, add_zero]; exact h z
  have ht := ((hasSum_nat_add_iff n).mpr hs).div_const (seriesParam z ^ n)
  change HasSum (fun i ↦ coeff i a * seriesParam z ^ i) (f z)
  simpa only [coeff_X_pow_mul, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hq,
    mul_div_cancel_left₀ _ hq] using ht

/-- Every function represented by a period-one Fourier series is periodic
after composition with `ofComplex`. -/
public theorem periodic (h : HasQSeries a f) : Periodic (f ∘ ofComplex) 1 := by
  intro z
  simp only [comp_apply]
  by_cases hz : 0 < z.im
  · rw [ofComplex_apply_of_im_pos (show 0 < (z + 1).im by simpa),
      ofComplex_apply_of_im_pos hz]
    apply (h _).unique
    have hq : Periodic.qParam 1 (z + 1) = Periodic.qParam 1 z := by
      simp [Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
    simpa only [hq] using (h (⟨z, hz⟩ : ℍ))
  · rw [ofComplex_apply_of_im_nonpos (show (z + 1).im ≤ 0 by simpa using le_of_not_gt hz),
      ofComplex_apply_of_im_nonpos (le_of_not_gt hz)]

/-- If a series with nonzero constant term represents a holomorphic,
nowhere zero function on the upper half-plane, its reciprocal represents
the reciprocal function. -/
public theorem reciprocal (h : HasQSeries a f) (ha : constantCoeff a ≠ 0)
    (hd : MDiff f) (hn : ∀ z, f z ≠ 0) : HasQSeries a⁻¹ f⁻¹ := by
  have hu : HasQSeries (qExpansion 1 f⁻¹) f⁻¹ := by
    apply hasSum_qExpansion one_pos
    · rw [Complex.ofReal_one]
      exact fun z ↦ congrArg Inv.inv (h.periodic z)
    · exact hd.inv hn
    · exact (h.limit.inv₀ ha).isBigO_one ℝ
  have h1 : HasQSeries 1 (1 : ℍ → ℂ) := by simpa only [pow_zero] using variable_series.pow 0
  have hm := h.mul hu
  rw [show f * f⁻¹ = 1 by ext z; exact mul_inv_cancel₀ (hn z)] at hm
  have he := hm.unique h1
  rwa [show a⁻¹ = qExpansion 1 f⁻¹ by
    calc a⁻¹ = a⁻¹ * (a * qExpansion 1 f⁻¹) := by rw [he, mul_one]
         _ = _ := by rw [← mul_assoc, PowerSeries.inv_mul_cancel a ha, one_mul]]

end MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein.HasQSeries
