/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Radial flux balances in a thin disk

Mass and angular momentum cross a circle in a planar disk.

## i. Overview

An annulus gains mass when the outward flux decreases with radius. Viscous torque transports
angular momentum in addition to the angular momentum carried by the moving gas.

## ii. Key results

- `EarthScience.IsThinDiskFluxBalance` records the two balances and the inward accretion rate.

## iii. Table of contents

- A. Radial transport

## iv. References

- [P. J. Armitage, *Lecture notes on accretion disk physics*
  (arXiv:2201.07262v1, 2022, §III.A.1–2, pp. 14–15)][armitage2022diskv1].

## A. Radial transport
-/

namespace EarthScience

/-- **Radial flux balances for a thin disk.** A planar, axisymmetric disk in a fixed potential
loses neither mass nor angular momentum through its faces. Radius `R` ranges over an open
interval `I` of positive radii and time `t` over an open interval `J`. The prescribed circular
angular velocity `Ω(R)` is positive and C¹. Surface density `σ > 0`, density-weighted radial
velocity `u` and viscous torque `G` are jointly C¹ in `(R,t)`.

Positive `u` means outward motion. Positive `G` means outward transport of angular momentum.
Write `h(R) = R² Ω(R)` and `F = 2πR σ u`. The local balances are
`2πR ∂ₜσ + ∂ᵣF = 0` and `F h′(R) = -∂ᵣG`. The inward accretion rate is `Mdot = -F`.

Source: [P. J. Armitage, *Lecture notes on accretion disk physics*
(arXiv:2201.07262v1, 2022, §III.A.1, p. 14, (96)–(98), (102)–(104), and
§III.A.2, p. 15, (116))][armitage2022diskv1]. -/
@[expose] public def IsThinDiskFluxBalance (I J : Set ℝ) (Ω : ℝ → ℝ)
    (σ u G Mdot : ℝ × ℝ → ℝ) : Prop :=
  let h (r : ℝ) := r ^ 2 * Ω r
  let F (r t : ℝ) := 2 * Real.pi * r * σ (r, t) * u (r, t)
  IsOpen I ∧ I.OrdConnected ∧ IsOpen J ∧ J.OrdConnected ∧ I ⊆ Set.Ioi 0 ∧
    ContDiffOn ℝ 1 Ω I ∧ (∀ r ∈ I, 0 < Ω r) ∧
    ContDiffOn ℝ 1 σ (I ×ˢ J) ∧ ContDiffOn ℝ 1 u (I ×ˢ J) ∧ ContDiffOn ℝ 1 G (I ×ˢ J) ∧
    ∀ R ∈ I, ∀ t ∈ J, 0 < σ (R, t) ∧
      2 * Real.pi * R * deriv (fun s => σ (R, s)) t + deriv (fun r => F r t) R = 0 ∧
      F R t * deriv h R = -deriv (fun r => G (r, t)) R ∧
      Mdot (R, t) = -F R t

end EarthScience
