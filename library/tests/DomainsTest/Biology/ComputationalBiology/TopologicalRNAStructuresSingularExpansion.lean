/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.ComplexSeries
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.Specialization
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for the singular expansion of RNA structures

For `λ = r = 1` every partial chord diagram is a structure and the discriminant at `y = 1` is
`(1 + x)(1 - 3x)`, so the theorem gives the growth `n^{3/2} 3ⁿ` of the number of genus-one
diagrams on `n` vertices. The next example takes the largest arc length allowed for stack length
one, `λ = 2`. The last ones check the notions of the proof on small cases.
-/

namespace DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures Filter Topology
open WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

private theorem rho_one : rho 1 1 1 = 1 / 3 := by
  have h : ∀ x : ℝ, MvPolynomial.aeval ![x, 1] (discriminant 1 1) = (1 + x) * (1 - 3 * x) := by
    intro x
    simp [discriminant, polyB, polyA, arcMonomial]
    ring
  refine IsLeast.csInf_eq ⟨⟨by norm_num, by rw [h]; norm_num⟩, fun x hx => ?_⟩
  rw [Set.mem_ofPred_eq, h] at hx
  rcases mul_eq_zero.mp hx.2 with h1 | h1 <;> linarith [hx.1]

/-- The number of genus-one diagrams on `n` vertices grows like a constant times `n^{3/2} 3ⁿ`. -/
example : ∃ c : ℂ, c ≠ 0 ∧ Tendsto
    (fun n : ℕ => coeffAt 1 1 1 n 1 / ((((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * 3 ^ n)) atTop (𝓝 c) := by
  obtain ⟨U, hU, ρ, δ, c, -, hρ, -, -, -, -, hc, K, N, hK⟩ :=
    singular_expansion (g := 1) (lam := 1) (r := 1) le_rfl le_rfl le_rfl (by decide)
  have h1 : (1 : ℂ) ∈ U := mem_of_mem_nhds hU
  have hρ1 : ρ 1 = 1 / 3 := by
    have := hρ 1 (by simpa using h1)
    rw [rho_one] at this
    simpa using this
  refine ⟨c 1, hc 1 h1, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => K * ‖c 1‖ / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1).trans hn
  have h := hK 1 h1 n ((le_max_left N 1).trans hn)
  have hP : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  set P : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) with hPdef
  have hexp : (6 * ((1 : ℕ) : ℝ) - 3) / 2 = 3 / 2 := by norm_num
  rw [hexp, ← hPdef, hρ1, one_div, inv_inv] at h
  have hz : ((P : ℂ)) * 3 ^ n ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hP.ne') (pow_ne_zero _ (by norm_num))
  have hz' : 0 < ‖(P : ℂ) * 3 ^ n‖ := norm_pos_iff.mpr hz
  rw [mul_assoc, norm_mul (c 1)] at h
  rw [show coeffAt 1 1 1 n 1 / ((P : ℂ) * 3 ^ n) - c 1 =
    (coeffAt 1 1 1 n 1 - c 1 * ((P : ℂ) * 3 ^ n)) / ((P : ℂ) * 3 ^ n) by
      rw [sub_div, mul_div_cancel_right₀ _ hz], norm_div, div_le_iff₀ hz']
  calc _ ≤ _ := h
    _ = _ := by ring

/-- At the arc-length threshold `λ = r + 1`, the least positive root still solves the equation. -/
example : MvPolynomial.aeval ![(rho 2 1 1 : ℂ), 1] (discriminant 2 1) = 0 := by
  obtain ⟨U, hU, ρ, -, -, h0, hρ, -⟩ :=
    singular_expansion (g := 1) (lam := 2) (r := 1) le_rfl (by decide) le_rfl (by decide)
  have h1 : (1 : ℂ) ∈ U := mem_of_mem_nhds hU
  have := h0 1 h1
  rwa [show ρ 1 = (rho 2 1 1 : ℂ) by simpa using hρ 1 (by simpa using h1)] at this

/-! ### The notions of the proof -/

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal
open scoped Polynomial PowerSeries

/-- The geometric series `(1 - x / 2)⁻¹` has the value `2` at `x = 1`. -/
example :
    valueAt (PowerSeries.rescale (-(1 / 2)) (PowerSeries.binomialSeries ℂ (-1 : ℝ))) 1 = 2 := by
  rw [valueAt_rescale_binomialSeries _ (by norm_num)]
  norm_num [Complex.cpow_neg_one]

/-- The series `∑ₙ 2ⁿ xⁿ` has coefficient bound `2ⁿ`. -/
example : CoeffBound (PowerSeries.mk fun n => 2 ^ n) 1 0 2 := fun n => by simp

/-- For `λ = r = 1` and `y = 1`, the series `rootAt` is a square root of `(1 + x)(1 - 3x)`. -/
example : rootAt 1 1 1 ^ 2 = (((1 + Polynomial.X) * (1 - 3 * Polynomial.X) : ℂ[X]) : ℂ⟦X⟧) := by
  rw [rootAt_sq le_rfl le_rfl]
  congr 1
  simp only [atY_discriminant, atY_polyB, atY_polyA, atY_arcMonomial]
  simp
  ring

/-- For `λ = r = 1` and `y = 1`, the numerator in genus one is `x⁴`. -/
example : atY 1 (numerator 1 1 1 1) = Polynomial.X ^ 4 := by
  simp [numerator, atY_polyA, atY_arcMonomial, ← pow_mul]

end DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion
