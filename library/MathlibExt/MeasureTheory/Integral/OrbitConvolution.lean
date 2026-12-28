/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Group.Integral

/-!
# The order of convolution on a pointed group orbit

A kernel invariant under simultaneous translation of both arguments acts by convolution
with its origin profile on the right. Invariance of a *left* factor instead forces a symmetry
of the output. Neither identity requires a choice of representatives of the orbit.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- For a group acting on a type `X`, a measure `μ` on the group, a base point `o`, and two
real functions `f` and `h` on `X`, the orbit convolution at `x` is the integral of
`f(g • o) h(g⁻¹ • x)`. The Bochner integral is zero when its integrand is not integrable.
Sources: P. Chossat, *The hyperbolic model for edge and texture detection in the primary
visual cortex* (2020), Definition 2, doi:10.1186/s13408-020-0079-y (disc case). -/
noncomputable def orbitConvolution {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace G]
    (μ : Measure G) (o : X) (f h : X → ℝ) (x : X) : ℝ :=
  ∫ g : G, f (g • o) * h (g⁻¹ • x) ∂μ

/-- For a group acting on `X`, a group measure `μ`, base point `o`, and kernel `w` invariant
under simultaneous action on both arguments, integrating `w(x,g • o) f(g • o)` gives the
orbit convolution of `f` with `w(·,o)`, in this order. No symmetry of `f` is needed.
Sources: derived here from P. Chossat (2020), Definition 2 and the invariance in the proof of
Proposition 2, doi:10.1186/s13408-020-0079-y. -/
theorem integral_invariantKernel_eq_orbitConvolution {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] (μ : Measure G) (o : X) (w : X → X → ℝ)
    (hw : ∀ (g : G) (x y : X), w (g • x) (g • y) = w x y) (f : X → ℝ) (x : X) :
    (∫ g : G, w x (g • o) * f (g • o) ∂μ) = orbitConvolution μ o f (w · o) x := by
  unfold orbitConvolution
  apply integral_congr_ae
  filter_upwards with g
  rw [← hw g (g⁻¹ • x) o, smul_inv_smul, mul_comm]

/-- For a measurable group with measurable multiplication acting on `X`, a left-invariant
measure `μ`, and an element `k` preserving the first factor `h` at every point of `X`, the
orbit convolution with any second factor `f` is invariant under `k`.
Sources: derived here from P. Chossat (2020), Definition 2, doi:10.1186/s13408-020-0079-y,
by left invariance of the measure. -/
theorem orbitConvolution_smul_of_left_invariant {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (o : X) (h f : X → ℝ) (k : G) (hk : ∀ y, h (k • y) = h y) (x : X) :
    orbitConvolution μ o h f (k • x) = orbitConvolution μ o h f x := by
  unfold orbitConvolution
  rw [← integral_mul_left_eq_self (μ := μ) (fun g : G ↦ h (g • o) * f (g⁻¹ • k • x)) k]
  simp only [mul_smul, mul_inv_rev, inv_smul_smul, hk]

end MeasureTheory
