/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.FourierSeries
public import MathlibExt.NumberTheory.PartitionCongruences.EtaFunctions
public import MathlibExt.Combinatorics.Enumerative.PentagonalNumber
import MathlibExt.NumberTheory.EisensteinRamanujanCongruence
import Mathlib.Tactic

/-!
# Fourier series of the eta factors

Strip the initial exponential from eta. The resulting Euler product
is represented by the pentagonal series, and its reciprocal by the
ordinary partition generating series.
-/

open Function UpperHalfPlane PowerSeries ModularForm MetaMathlibExt
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped Manifold Real

namespace MathlibExt.PartitionCongruences

/-- The complex pentagonal series starts with one, by
`MetaMathlibExt.constantCoeff_pentagonalSeries_pow` at exponent one. -/
public theorem euler_lead : constantCoeff (pentagonalSeries ℂ) = 1 := by
  simpa only [pow_one] using constantCoeff_pentagonalSeries_pow ℂ 1

/-- The reciprocal of the complex pentagonal series is the ordinary
partition series, by `mk_partitionFunction_mul_pentagonalSeries`. -/
public theorem partition_series :
    (pentagonalSeries ℂ)⁻¹ = PowerSeries.mk (fun n ↦ (partitionFunction n : ℂ)) := by
  let ι := PowerSeries.map (Int.castRingHom ℂ)
  have he : ι (pentagonalSeries ℤ) = pentagonalSeries ℂ := by
    ext1 n
    rw [coeff_map]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  have hp : ι (PowerSeries.mk (fun n ↦ (partitionFunction n : ℤ))) =
      PowerSeries.mk (fun n ↦ (partitionFunction n : ℂ)) := by
    ext1 n
    simp [ι]
  have h := congrArg ι mk_partitionFunction_mul_pentagonalSeries
  rw [map_mul, hp, he, map_one] at h
  calc
    _ = 1 * (pentagonalSeries ℂ)⁻¹ := by simp
    _ = _ := by rw [← h, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [euler_lead]), mul_one]

/-- The Euler product at the period-one Fourier parameter. -/
@[expose] public noncomputable def euler (z : ℍ) : ℂ :=
  ∏' n, (1 - eta_q n z)

/-- The Euler product has the pentagonal series as its Fourier expansion,
by `hasSum_eulerFunction_pentagonalSeries` at the Fourier parameter. -/
public theorem euler_expansion : HasQSeries (pentagonalSeries ℂ) euler := by
  intro z
  have hq := Periodic.norm_qParam_lt_one one_pos z.im_pos
  rw [euler, show (∏' n, (1 - eta_q n z)) = eulerFunction (seriesParam z) from
    (eulerFunction_eq_tprod hq).symm]
  exact hasSum_eulerFunction_pentagonalSeries hq

/-- The Fourier expansion of the reciprocal Euler product has coefficients
equal to the ordinary partition numbers. -/
public theorem inverse_expansion :
    HasQSeries (PowerSeries.mk (fun n ↦ (partitionFunction n : ℂ))) euler⁻¹ := by
  rw [← partition_series]
  apply euler_expansion.reciprocal
  · simp [euler_lead]
  · exact fun z ↦ (differentiableAt_eta_tprod z.2).mdifferentiableAt.comp z
      (mdifferentiable_coe z)
  · exact fun z ↦ eta_tprod_ne_zero z.2

/-- When `N > 0` and `24h = (N−1)r`, the `r`th power of `η(Nz)/η(z)`
is represented by `X^h` times the `r`th power of the product of the
expanded Euler series and the partition series. -/
public theorem quotient_expansion {N r h : ℕ} (hn : N ≠ 0) (he : 24 * h + r = N * r) :
    HasQSeries (X ^ h * (expand N hn (pentagonalSeries ℂ) *
      PowerSeries.mk (fun n ↦ (partitionFunction n : ℂ))) ^ r)
      (fun z ↦ Eta.quotient N z ^ r) := by
  have heq := (HasQSeries.variable_series.pow h).mul
    (((euler_expansion.expand hn).mul inverse_expansion).pow r)
  convert heq using 1
  funext z
  have hc : (24 : ℂ) * h + r = N * r := by exact_mod_cast he
  have hp : (Periodic.qParam 24 (N * (z : ℂ)) / Periodic.qParam 24 z) ^ r =
      seriesParam z ^ h := by
    rw [seriesParam, Periodic.qParam, Periodic.qParam, Periodic.qParam, ← Complex.exp_sub,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    linear_combination - (2 * Real.pi * Complex.I * (z : ℂ) / 24) * hc
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Eta.quotient, eta, euler,
    coe_heckeDiagMatrix_smul hn, ← hp]
  rw [mul_div_mul_comm, mul_pow, div_eq_mul_inv (∏' n, (1 - eta_q n (N * (z : ℂ))))]

/-- The weight-two product at level eleven has Fourier series
`X D(X)² D(X¹¹)²`, where `D` is the pentagonal series. -/
public theorem product_expansion :
    HasQSeries (X * ((pentagonalSeries ℂ) ^ 2 * (expand 11 (by decide)
      (pentagonalSeries ℂ)) ^ 2)) Eta.product := by
  have heq := HasQSeries.variable_series.mul
    ((euler_expansion.pow 2).mul ((euler_expansion.expand (d := 11) (by decide)).pow 2))
  convert heq using 1
  funext z
  have h : Periodic.qParam 24 z ^ 2 * Periodic.qParam 24 (11 * (z : ℂ)) ^ 2 =
      seriesParam z := by
    simp only [seriesParam, Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp only [Pi.mul_apply, Pi.pow_apply, Eta.product, eta, euler,
    coe_heckeDiagMatrix_smul (show 11 ≠ (0 : ℕ) by decide), ← h]
  push_cast
  ring

end MathlibExt.PartitionCongruences
