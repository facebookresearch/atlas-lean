/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Gâteaux derivatives on open sets

We use a single linear map to specify the derivatives along all lines through a point.
-/

@[expose] public section

/-- **Gâteaux derivative on an open subset of a Banach space.** Let `U` be open in a real
Banach space `X`, let `Y` be a real Banach space and let `x ∈ U`. The function `f : U → Y`
has Gâteaux derivative `D` at `x` if, for every `h : X`, the two-sided norm limit of
`t⁻¹ • (f (x + t • h) - f x)` as the real scalar `t` tends to zero is `D h`.
Gâteaux differentiability means that such a linear map exists; it need not be assumed continuous.

The zero extension lets us evaluate `f` on the ambient space without changing it near `x`.
Completeness specifies the Banach space setting but is not needed to express the limits.

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis*
(§13.3, Definition 13.9, (13.15), p. 389) (not read; unverified)][hunter2001applied] (not read; unverified). -/
def HasGateauxDerivAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [_hX : CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [_hY : CompleteSpace Y]
    {U : TopologicalSpace.Opens X} (f : U → Y) (D : X →ₗ[ℝ] Y) (x : U) : Prop :=
  ∀ h : X, HasLineDerivAt ℝ (Function.extend Subtype.val f 0) (D h) x.val h
