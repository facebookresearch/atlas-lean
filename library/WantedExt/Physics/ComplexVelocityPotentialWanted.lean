/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace WantedExt.Physics

open Set Complex

/-- A steady `C¹` incompressible irrotational planar velocity has holomorphic complex velocity
`W = u - i v`. It has a holomorphic primitive on simply connected domains and on every contained
disk, unique up to an additive complex constant on each open connected subdomain. Every primitive
has harmonic real and imaginary parts with the velocity and stream-function derivative identities.
At nonstagnation points, their level-curve tangent directions are orthogonal, and a `C¹` curve
with constant stream function is tangent to the velocity.

For a `C¹` loop parametrized on `[0, 1]`, continuation is represented by a function `F` agreeing
locally along the loop with holomorphic primitives on disks. Such continuations exist, and every
one has increment `Γ + i Q`, where `Γ` is circulation and `Q` is signed flux with the convention
`u dy - v dx`. A nonzero period obstructs a single-valued global primitive. Zero net flux gives
a real period; pointwise impermeability along the loop implies zero net flux. Curves are `C¹`
on their indicated parameter intervals. Loop parameter derivatives are taken within `[0, 1]`,
including one-sided endpoint derivatives. Spatial derivatives are ambient real derivatives in
the directions `1` and `I`. Loop orientation is that of increasing parameter.

Sources: G. K. Batchelor, *An Introduction to Fluid Dynamics*, Cambridge University Press (1967),
Chapter 6, pp. 378–420, https://doi.org/10.1017/CBO9780511800955; L. D. Landau and E. M. Lifshitz,
*Fluid Mechanics*, 2nd edition, Pergamon Press (1987), Section 10, pp. 26–30. -/
public theorem_wanted complex_velocity_potential
    (D : Set ℂ) (hD : IsOpen D) (hConnected : IsConnected D)
    (u v : ℂ → ℝ) (hu : ContDiffOn ℝ 1 u D) (hv : ContDiffOn ℝ 1 v D)
    (hIncompressible : ∀ z ∈ D, fderiv ℝ u z 1 + fderiv ℝ v z I = 0)
    (hIrrotational : ∀ z ∈ D, fderiv ℝ v z 1 - fderiv ℝ u z I = 0) :
    let W : ℂ → ℂ := fun z => (u z : ℂ) - I * (v z : ℂ)
    let V : ℂ → ℂ := fun z => (u z : ℂ) + I * (v z : ℂ)
    let Potential : Set ℂ → (ℂ → ℂ) → Prop := fun S w =>
      ∀ z ∈ S, HasDerivAt w (W z) z
    (∀ z ∈ D, fderiv ℝ W z I = I * fderiv ℝ W z 1) ∧
    DifferentiableOn ℂ W D ∧
    (IsSimplyConnected D → Complex.IsExactOn W D) ∧
    (∀ (c : ℂ) (r : ℝ), 0 < r → Metric.ball c r ⊆ D →
      Complex.IsExactOn W (Metric.ball c r)) ∧
    (∀ (S : Set ℂ), IsOpen S → IsConnected S → S ⊆ D →
      (∀ w₁ w₂ : ℂ → ℂ, Potential S w₁ → Potential S w₂ →
        ∃ C : ℂ, ∀ z ∈ S, w₁ z = w₂ z + C) ∧
      (∀ (w : ℂ → ℂ) (C : ℂ), Potential S w →
        Potential S (fun z => w z + C)) ∧
      ∀ w : ℂ → ℂ, Potential S w →
        let φ : ℂ → ℝ := fun z => (w z).re
        let ψ : ℂ → ℝ := fun z => (w z).im
        DifferentiableOn ℂ w S ∧
        InnerProductSpace.HarmonicOnNhd φ S ∧
        InnerProductSpace.HarmonicOnNhd ψ S ∧
        (∀ z ∈ S,
          fderiv ℝ φ z 1 = u z ∧ fderiv ℝ ψ z I = u z ∧
          fderiv ℝ φ z I = v z ∧ fderiv ℝ ψ z 1 = -v z ∧
          Laplacian.laplacian φ z = 0 ∧ Laplacian.laplacian ψ z = 0) ∧
        (∀ z ∈ S, W z ≠ 0 → ∀ a b : ℂ,
          fderiv ℝ φ z a = 0 → fderiv ℝ ψ z b = 0 → inner ℝ a b = 0) ∧
        (∀ (γ : ℝ → ℂ) (a b k : ℝ), a < b → ContDiffOn ℝ 1 γ (Ioo a b) →
          (∀ t ∈ Ioo a b, γ t ∈ S) → (∀ t ∈ Ioo a b, ψ (γ t) = k) →
          ∀ t ∈ Ioo a b, W (γ t) ≠ 0 →
            ∃ speed : ℝ, deriv γ t = speed • V (γ t))) ∧
    (∀ γ : ℝ → ℂ, ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) → γ 0 = γ 1 →
      let γ' : ℝ → ℂ := derivWithin γ (Icc (0 : ℝ) 1)
      let Γ : ℝ := ∫ t in (0 : ℝ)..1,
        u (γ t) * (γ' t).re + v (γ t) * (γ' t).im
      let Q : ℝ := ∫ t in (0 : ℝ)..1,
        u (γ t) * (γ' t).im - v (γ t) * (γ' t).re
      let P : ℂ := ∫ t in (0 : ℝ)..1, W (γ t) * γ' t
      let Continuation : (ℝ → ℂ) → Prop := fun F =>
        ∀ t ∈ Icc (0 : ℝ) 1, ∃ (r : ℝ) (w : ℂ → ℂ),
          0 < r ∧ Metric.ball (γ t) r ⊆ D ∧ Potential (Metric.ball (γ t) r) w ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) 1,
            |s - t| < ε → γ s ∈ Metric.ball (γ t) r ∧ F s = w (γ s)
      (∃ F : ℝ → ℂ, F 0 = 0 ∧ Continuation F) ∧
      (∀ F : ℝ → ℂ, Continuation F → F 1 - F 0 = P) ∧
      P = (Γ : ℂ) + I * (Q : ℂ) ∧
      (P ≠ 0 → ¬Complex.IsExactOn W D) ∧
      (Q = 0 → P = (Γ : ℂ)) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1,
        u (γ t) * (γ' t).im - v (γ t) * (γ' t).re = 0) → Q = 0))

end WantedExt.Physics
