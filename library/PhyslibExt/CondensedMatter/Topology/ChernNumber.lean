/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhyslibExt.CondensedMatter.BandTheory.BerryCurvature

/-!
# First Chern number of a two-dimensional Bloch band

The first Chern number of an isolated simple band over the Brillouin torus: the integral of the
Berry curvature over the torus, divided by `2π`.

## i. Overview

For a band with rank-one orthogonal eigenprojection `P (k)` over the Brillouin plane `ℝ²`,
periodic under the lattice `Λ*` spanned over `ℤ` by a basis `b = (b₀, b₁)` of the plane, the
Berry curvature `Ω` of `P` is a `Λ*`-periodic function. Its integral over the Brillouin torus
`ℝ² / Λ*` is taken here over the fundamental parallelepiped `{c₀ b₀ + c₁ b₁ : 0 ≤ cᵢ < 1}` of `b`.
The first Chern number is `C = (1/2π) ∫ Ω`. That it is an integer for an isolated simple band is
not proved in this module.

The sign is the one of the Atlas page: `C = +(1/2π) ∫ Ω`.

## ii. Key results

- `CondensedMatter.Topology.chernNumber` : `C = (1/2π) ∫_{ℝ²/Λ*} Ω` of a family of projections.

## iii. Table of contents

- A. The Chern number

## iv. References

* [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Chapter 2,
  §2.2.4)][asboth2016topological]. That text defines the Chern number with the opposite sign,
  `Q = -(1/2π) ∫ Ω`, Eqs. (2.38) and (2.41).
-/

@[expose] public section

open MeasureTheory

namespace CondensedMatter.Topology

open CondensedMatter.BandTheory

local notation "BrillouinPlane" => EuclideanSpace ℝ (Fin 2)

/-! ## A. The Chern number -/

/-- The **first Chern number** `C = (1/2π) ∫_{ℝ²/Λ*} Ω (k) d²k` of a smooth `Λ*`-periodic family `P`
of orthogonal projections over the Brillouin plane, where `Ω = berryCurvature P` and the lattice
`Λ*` is the `ℤ`-span of the basis `b` of the plane. For a family that isn't periodic the formula is
only the integral over the cell, divided by `2π`. The integral over the torus `ℝ² / Λ*` is taken
over the fundamental parallelepiped `{c₀ b₀ + c₁ b₁ : 0 ≤ cᵢ < 1}` of `b` with respect to Lebesgue
measure.

The sign convention is `C = +(1/2π) ∫ Ω`; the cited text has the opposite sign.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.4, (2.38), (2.41))][asboth2016topological]. The sign differs from that source. -/
noncomputable def chernNumber {N : ℕ} (b : Module.Basis (Fin 2) ℝ BrillouinPlane)
    (P : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ k in ZSpan.fundamentalDomain b, berryCurvature P k

end CondensedMatter.Topology
