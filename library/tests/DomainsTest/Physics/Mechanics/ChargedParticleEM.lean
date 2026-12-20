/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.Mechanics.ChargedParticleEM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Tests for the charged particle in an electromagnetic field

Exercises the symmetric gauge potential, gauge transformations, Legendre transform, and circular
cyclotron orbit in a uniform magnetic field.
-/

namespace DomainsTest.Physics.Mechanics.ChargedParticleEM

open Domains.Physics.Mechanics.ChargedParticleEM

/-- Symmetric gauge `A = (B₀ / 2) (-y, x, 0)` gives `E = 0` and `B = B₀ ẑ`. -/
example (B₀ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    electricField (fun _ ↦ 0) (symmetricGaugePotential B₀) x t = 0 ∧
    magneticField (symmetricGaugePotential B₀) x t = ![0, 0, B₀] :=
  ⟨(symmetricGaugePotential_fields B₀).2.2.1 x t, (symmetricGaugePotential_fields B₀).2.2.2 x t⟩

/-- Canonical momentum is bijective for `m = 1` and Legendre transform yields `hamiltonian`. -/
example (e : ℝ) (φ : (Fin 3 → ℝ) × ℝ → ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x p : Fin 3 → ℝ) (t : ℝ) :
    Function.Bijective (fun v ↦ canonicalMomentum 1 e A x v t) ∧
    ((1 : ℝ)⁻¹ • (p - e • A (x, t))) ⬝ᵥ p -
      lagrangian 1 e φ A x ((1 : ℝ)⁻¹ • (p - e • A (x, t))) t =
      hamiltonian 1 e φ A x p t :=
  ⟨canonicalMomentum_bijective one_pos e A x t,
    legendreTransform_eq_hamiltonian one_pos e φ A x p t⟩

/-- Gauge transformation by `χ(x, t) = x₀ * x₁` preserves `E` and `B` of the symmetric gauge. -/
example (x : Fin 3 → ℝ) (t : ℝ) :
    let A := symmetricGaugePotential 1
    let χ : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ p.1 0 * p.1 1
    let A' : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ := fun p ↦ A p + spaceGrad χ p.1 p.2
    let φ' : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ (0 : ℝ) - timePartial χ p.1 p.2
    electricField φ' A' x t = 0 ∧ magneticField A' x t = ![0, 0, 1] := by
  intro A χ A' φ'
  have hA := symmetricGaugePotential_fields 1
  have hχ : ContDiff ℝ 3 χ := by
    change ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0 * p.1 1)
    fun_prop
  have hg := gaugeTransform_invariance 1 1 (φ := fun _ ↦ 0) contDiff_const hA.1 hχ
  exact ⟨(hg.1 x t).trans (hA.2.2.1 x t), (hg.2.1 x t).trans (hA.2.2.2 x t)⟩

/-- A stationary trajectory at the origin solves the uniform-field Euler–Lagrange equations. -/
example :
    let A := symmetricGaugePotential 1
    let x : ℝ → Fin 3 → ℝ := fun _ ↦ 0
    SatisfiesEulerLagrange (lagrangian 1 1 (fun _ ↦ 0) A) x := by
  intro A x
  have hA := symmetricGaugePotential_fields 1
  rw [eulerLagrange_iff_lorentzForce 1 1 contDiff_const hA.1 contDiff_const]
  intro t
  simp [hA.2.2.1]

/-- Unit-frequency cyclotron orbit `(cos t, -sin t, t)` in `B = ẑ` (`m = e = B₀ = 1`) satisfies
the Euler–Lagrange equations. -/
example :
    let A := symmetricGaugePotential 1
    let x : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.cos t, -Real.sin t, t]
    SatisfiesEulerLagrange (lagrangian 1 1 (fun _ ↦ 0) A) x := by
  intro A x
  have hA := symmetricGaugePotential_fields 1
  have hx : ContDiff ℝ 2 x := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ 2 Real.cos; exact Real.contDiff_cos
    · change ContDiff ℝ 2 (fun t ↦ -Real.sin t); exact Real.contDiff_sin.neg
    · change ContDiff ℝ 2 (fun t : ℝ ↦ t); exact contDiff_id
  have hdx : deriv x = fun t ↦ ![-Real.sin t, -Real.cos t, 1] := by
    funext t
    have h : HasDerivAt x ![-Real.sin t, -Real.cos t, 1] t := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hp : HasFDerivAt (fun r i ↦ x r i)
          (ContinuousLinearMap.pi fun i ↦
            ContinuousLinearMap.toSpanSingleton ℝ (![-Real.sin t, -Real.cos t, 1] i)) t := by
        rw [hasFDerivAt_pi]
        intro i
        fin_cases i
        · simpa [x] using (Real.hasDerivAt_cos t).hasFDerivAt
        · simpa [x] using (Real.hasDerivAt_sin t).fun_neg.hasFDerivAt
        · simpa [x] using (hasDerivAt_id' t).hasFDerivAt
      convert hp using 1
      ext i
      simp
    exact h.deriv
  have hddx : deriv (deriv x) = fun t ↦ ![-Real.cos t, Real.sin t, 0] := by
    funext t
    rw [hdx]
    have h : HasDerivAt (fun s ↦ ![-Real.sin s, -Real.cos s, (1 : ℝ)])
        ![-Real.cos t, Real.sin t, 0] t := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hp : HasFDerivAt (fun r i ↦ ![-Real.sin r, -Real.cos r, (1 : ℝ)] i)
          (ContinuousLinearMap.pi fun i ↦
            ContinuousLinearMap.toSpanSingleton ℝ (![-Real.cos t, Real.sin t, 0] i)) t := by
        rw [hasFDerivAt_pi]
        intro i
        fin_cases i
        · simpa using (Real.hasDerivAt_sin t).fun_neg.hasFDerivAt
        · simpa using (Real.hasDerivAt_cos t).fun_neg.hasFDerivAt
        · simpa using (hasDerivAt_const t (1 : ℝ)).hasFDerivAt
      convert hp using 1
      ext i
      simp
    exact h.deriv
  rw [eulerLagrange_iff_lorentzForce 1 1 contDiff_const hA.1 hx]
  intro t
  rw [hddx, hdx, hA.2.2.1, hA.2.2.2]
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Any `C²` solution in `B = ẑ` (`m = e = B₀ = 1`) starting at `(1, 0, 0)` with initial velocity
`(0, -1, 1)` stays on the unit cylinder `x₀² + x₁² = 1` with `x₂(t) = t`. -/
example (x : ℝ → Fin 3 → ℝ) (hx : ContDiff ℝ 2 x)
    (hEL : SatisfiesEulerLagrange (lagrangian 1 1 (fun _ ↦ 0) (symmetricGaugePotential 1)) x)
    (hx0 : x 0 = ![1, 0, 0]) (hv0 : deriv x 0 = ![0, -1, 1]) (t : ℝ) :
    x t 2 = t ∧ (x t 0) ^ 2 + (x t 1) ^ 2 = 1 := by
  have hA := symmetricGaugePotential_fields 1
  have hmech := chargedParticleEM_mechanics one_pos 1 (φ := fun _ ↦ 0) contDiff_const hA.1
  have hcirc := hmech.2.2.2.2.2.2 1 one_ne_zero one_ne_zero (fun _ ↦ rfl) hA.2.1 hA.2.2.2 x hx hEL
  refine ⟨?_, ?_⟩
  · simpa [hx0, hv0] using hcirc.1 t
  · simpa [hx0, hv0] using hcirc.2.2.2.1 t

/-- Physlib bridge test: for any speed of light `c`, `toPhyslibPotential c` recovers the same
electric and magnetic fields and intertwines the nonrelativistic gauge shift with Physlib's
`Electromagnetism.ElectromagneticPotential.gaugeTransform`. -/
example (c : SpeedOfLight) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    let A := symmetricGaugePotential 1
    let χ : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ p.1 0 * p.1 1
    ((toPhyslibPotential c (fun _ ↦ 0) A).electricField c ⟨t⟩ ⟨x⟩) i = 0 ∧
    ((toPhyslibPotential c (fun _ ↦ 0) A).magneticField c ⟨t⟩ ⟨x⟩) i =
      (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) i ∧
    Electromagnetism.ElectromagneticPotential.gaugeTransform
      ((SpaceTime.timeSlice c).symm (fun s q ↦ -toPhyslibScalar χ s q))
      (toPhyslibPotential c (fun _ ↦ 0) A) =
      toPhyslibPotential c (fun p ↦ (0 : ℝ) - timePartial χ p.1 p.2)
        (fun p ↦ A p + spaceGrad χ p.1 p.2) := by
  intro A χ
  have hA := symmetricGaugePotential_fields 1
  have hχ : Differentiable ℝ χ := by
    change Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0 * p.1 1)
    fun_prop
  refine ⟨?_, ?_, toPhyslibPotential_gaugeTransform c (fun _ ↦ 0) A hχ⟩
  · rw [toPhyslibPotential_electricField, hA.2.2.1]; rfl
  · rw [toPhyslibPotential_magneticField, hA.2.2.2]

end DomainsTest.Physics.Mechanics.ChargedParticleEM
