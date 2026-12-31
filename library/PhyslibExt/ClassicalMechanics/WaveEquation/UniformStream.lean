/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Doppler shift in a uniform stream

A change of frame can alter the time derivative of a plane wave’s phase.

## i. Overview

A homogeneous fluid moves at constant velocity `U` relative to the laboratory. A laboratory
event `(x, t)` has fluid coordinates `(x - t • U, t)`. The phase is a scalar at that event.
Writing the fluid phase as `k · x' - Ω₀ t'` fixes the wavevector and frequency conventions.
Here `Ω₀` is the value of the chosen intrinsic dispersion branch at `k`.

## ii. Key results

- `doppler_shift` gives the spatial gradient and the time derivative at fixed laboratory
  position. The component of the flow along the wavevector determines the frequency shift.

## iii. Table of contents

- A. Phase derivatives in laboratory coordinates

## iv. References

- [G. I. Ogilvie, *Astrophysical fluid dynamics* (§3.1.1, (3.1)–(3.3), p. 10)][ogilvie2016afdv1]
- [G. M. Webb et al., *Magnetohydrodynamic waves in non-uniform flows I: a variational approach*
  (§4, (4.17) and the following lines, p. 795)][webb2005mhdwaves]
-/

namespace PhyslibExt.ClassicalMechanics.WaveEquation.UniformStream

open scoped InnerProductSpace

/-! ## A. Phase derivatives in laboratory coordinates -/

/-- In three dimensions let a homogeneous fluid move with constant velocity `U` relative to
the laboratory. Fix a nonzero wavevector `k` and a real intrinsic angular frequency `Ω₀` on
the chosen branch at `k`. The fluid phase is `θ'(y, s) = k · y - Ω₀ s`. Phase invariance
gives the laboratory phase `θ(y, s) = θ'(y - s • U, s)`.

At every laboratory event `(x, t)`, the spatial gradient at fixed time is `k`. The time
derivative at fixed position is `-(Ω₀ + U · k)`, so the signed laboratory angular frequency
is `Ω₀ + U · k`. The derivative statements for this affine phase are derived here.

Source: [G. I. Ogilvie, *Astrophysical fluid dynamics*
(§3.1.1, (3.1)–(3.3), p. 10)][ogilvie2016afdv1].

Source: [G. M. Webb et al., *Magnetohydrodynamic waves in non-uniform flows I: a variational
approach* (§4, (4.17) and the following lines, p. 795)][webb2005mhdwaves]. -/
public theorem doppler_shift (U : EuclideanSpace ℝ (Fin 3))
    (k : {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) (Ω₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let θ' := fun (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) => ⟪k.val, y⟫_ℝ - Ω₀ * s
    let θ := fun (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) => θ' (y - s • U) s
    HasGradientAt (fun y => θ y t) k.val x ∧
      HasDerivAt (fun s => θ x s) (-(Ω₀ + ⟪U, k.val⟫_ℝ)) t := by
  intro θ' θ
  have phase (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
      θ y s = ⟪k.val, y⟫_ℝ - (Ω₀ + ⟪U, k.val⟫_ℝ) * s := by
    dsimp only [θ, θ']
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm U k.val]
    ring
  simp only [phase]
  constructor
  · rw [hasGradientAt_iff_hasFDerivAt]
    exact ((InnerProductSpace.toDual ℝ _ k.val).hasFDerivAt (x := x)).sub_const
      ((Ω₀ + ⟪U, k.val⟫_ℝ) * t)
  · exact (hasDerivAt_const_mul (x := t) (Ω₀ + ⟪U, k.val⟫_ℝ)).const_sub ⟪k.val, x⟫_ℝ

end PhyslibExt.ClassicalMechanics.WaveEquation.UniformStream
