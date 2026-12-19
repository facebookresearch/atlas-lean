/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.FirstOrderChargeCurrent
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for first-order charge and current about a resting plasma

This module instantiates `WantedExt.Physics.first_order_charge_current` with charge
magnitude `2`, equilibrium density `3`, the time coordinate as density perturbation,
and the position as velocity perturbation. It checks equilibrium neutrality including
the density and velocity at zero amplitude, the polynomial identities, and the
first-order coefficients. It also checks the continuity implication on the perturbation
with density `-9` times the time coordinate and velocity the position, proving its
number-balance hypothesis and both the linearized number and charge continuity
conclusions.
-/

namespace MathlibExtTest.Physics.FirstOrderChargeCurrent

open scoped ContDiff

private def n₁ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p => p.1

private def u₁ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun p => p.2

private theorem hn₁ : ContDiff ℝ ∞ n₁ := contDiff_fst

private theorem hu₁ : ContDiff ℝ ∞ u₁ := contDiff_snd

private def n₁c : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p => -9 * p.1

private theorem hn₁c : ContDiff ℝ ∞ n₁c := contDiff_const.mul contDiff_fst

private theorem cont_time_hasderiv (η t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s => 3 + η * n₁c (s, x)) (-9 * η) t := by
  have hfun : (fun s => 3 + η * n₁c (s, x)) = (fun s => 3 + s * (-9 * η)) := by
    funext s
    simp only [n₁c]
    ring
  rw [hfun]
  simpa only [one_mul, id_eq] using ((hasDerivAt_id t).mul_const (-9 * η)).const_add 3

private theorem cont_time_deriv (η t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    WantedExt.Physics.plasmaTimeDerivative (fun p => 3 + η * n₁c p) t x = -9 * η := by
  rw [WantedExt.Physics.plasmaTimeDerivative_eq]
  exact (cont_time_hasderiv η t x).deriv

private theorem cont_flux_div (η t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    WantedExt.Physics.plasmaDivergence
      (fun p => (3 + η * n₁c p) • (η • u₁ p)) t x = 9 * η - 27 * t * η ^ 2 := by
  rw [WantedExt.Physics.plasmaDivergence_eq]
  simp only [n₁c, u₁]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) => (3 + η * (-9 * t)) • (η • y))
      = (((3 + η * (-9 * t)) * η) • id) := by
    funext y
    simp [smul_smul]
  rw [hfun, fderiv_const_smul_field]
  simp
  ring

private theorem cont_residual_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (fun η => WantedExt.Physics.plasmaNumberBalance
      (fun p => 3 + η * n₁c p) (fun p => η • u₁ p) t x)
      = (fun η => -27 * t * η ^ 2) := by
  funext η
  rw [WantedExt.Physics.plasmaNumberBalance_eq, cont_time_deriv, cont_flux_div]
  ring

private theorem continuity_hypothesis (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun η => WantedExt.Physics.plasmaNumberBalance
      (fun p => 3 + η * n₁c p) (fun p => η • u₁ p) t x) 0 0 := by
  rw [cont_residual_eq t x]
  have hpow : HasDerivAt (fun η : ℝ => η * η * (-27 * t)) 0 0 := by
    simpa only [one_mul, mul_zero, zero_mul, add_zero, pow_two, id_eq, Pi.mul_apply] using
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const (-27 * t))
  have hfun : (fun η : ℝ => -27 * t * η ^ 2) = (fun η => η * η * (-27 * t)) := by
    funext η
    ring
  rw [hfun]
  exact hpow

theorem equilibrium_neutral (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (3 + 0 * n₁ p) = 3 ∧
    (0 : ℝ) • u₁ p = 0 ∧
    2 * 3 - 2 * (3 + 0 * n₁ p) = 0 ∧
    (-2 : ℝ) • ((3 + 0 * n₁ p) • (0 : ℝ) • u₁ p) = 0 := by
  have h := WantedExt.Physics.first_order_charge_current (2 : ℝ) (3 : ℝ) (by norm_num)
    (by norm_num) n₁ u₁ hn₁ hu₁
  dsimp only at h
  obtain ⟨hneut, -, -, -⟩ := h
  exact hneut p

theorem polynomial_identities (η : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    2 * 3 - 2 * (3 + η * n₁ p) = -2 * η * n₁ p ∧
    (-2 : ℝ) • ((3 + η * n₁ p) • η • u₁ p) =
      (-2 * 3 * η) • u₁ p + (-2 * η ^ 2 * n₁ p) • u₁ p := by
  have h := WantedExt.Physics.first_order_charge_current (2 : ℝ) (3 : ℝ) (by norm_num)
    (by norm_num) n₁ u₁ hn₁ hu₁
  dsimp only at h
  obtain ⟨-, hpoly, -, -⟩ := h
  exact hpoly η p

theorem first_order_coefficients (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun η => 2 * 3 - 2 * (3 + η * n₁ p)) (-2 * n₁ p) 0 ∧
    HasDerivAt (fun η => (-2 : ℝ) • ((3 + η * n₁ p) • η • u₁ p))
      ((-2 * 3 : ℝ) • u₁ p) 0 ∧
    deriv (fun η => 2 * 3 - 2 * (3 + η * n₁ p)) 0 = -2 * n₁ p ∧
    deriv (fun η => (-2 : ℝ) • ((3 + η * n₁ p) • η • u₁ p)) 0 =
      (-2 * 3 : ℝ) • u₁ p := by
  have h := WantedExt.Physics.first_order_charge_current (2 : ℝ) (3 : ℝ) (by norm_num)
    (by norm_num) n₁ u₁ hn₁ hu₁
  dsimp only at h
  obtain ⟨-, -, hderiv, -⟩ := h
  exact hderiv p

theorem linearized_continuity (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    WantedExt.Physics.plasmaTimeDerivative n₁c t x +
      3 * WantedExt.Physics.plasmaDivergence u₁ t x = 0 ∧
    WantedExt.Physics.plasmaTimeDerivative
      (fun p => deriv (fun η => 2 * 3 - 2 * (3 + η * n₁c p)) 0) t x +
      WantedExt.Physics.plasmaDivergence
        (fun p => deriv (fun η => (-2 : ℝ) • ((3 + η * n₁c p) • η • u₁ p)) 0) t x = 0 := by
  have h := WantedExt.Physics.first_order_charge_current (2 : ℝ) (3 : ℝ) (by norm_num)
    (by norm_num) n₁c u₁ hn₁c hu₁
  dsimp only at h
  obtain ⟨-, -, -, hcont⟩ := h
  exact hcont (fun t x => continuity_hypothesis t x) t x

end MathlibExtTest.Physics.FirstOrderChargeCurrent
