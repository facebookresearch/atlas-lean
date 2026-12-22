/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.DiscreteGaussianWanted
public import CSLibExt.Crypto.Lattice.SmoothingParameter
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace Cslib.Crypto.SmoothingParameter

set_option autoImplicit false

open InnerProductSpace MeasureTheory Module
open scoped ENNReal

/-- **Folded Gaussian density.** For a lattice `L` and width `s`, the periodised sum at `y`:
`∑_{v ∈ L} (s ^ finrank ℝ E)⁻¹ * gaussianFunction s 0 (y + v)`, where the Gaussian is the
repo's `gaussianFunction`. -/
noncomputable def foldedDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (y : E) : ℝ :=
  ∑' v : L, ((s ^ (Module.finrank ℝ E))⁻¹ *
    Cslib.Crypto.DiscreteGaussian.gaussianFunction (E := E) s 0 (y + (v : E)))

/-- **Uniform density.** For an integer submodule `L`, the reciprocal `1 / covolume(L)`,
where `covolume` is Mathlib's `ZLattice.covolume` with respect to Lebesgue measure
`volume`. For a full-rank lattice this is the constant density of the uniform distribution
on a fundamental domain of `L`. -/
noncomputable def uniformDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) : ℝ :=
  (ZLattice.covolume L MeasureTheory.volume)⁻¹

/-- **Statistical distance from uniform.** Half the `L¹` distance over the cell
`ZSpan.fundamentalDomain b` between `foldedDensity L s` and `uniformDensity L`:
`(1/2) ∫_{y ∈ F} |foldedDensity L s y - uniformDensity L|`. -/
noncomputable def statisticalDistance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in ZSpan.fundamentalDomain b,
    |foldedDensity L s y - uniformDensity L| ∂MeasureTheory.volume

/-- **Gaussian smoothing above the smoothing parameter.** Let `L` be a full-rank lattice that
is the integer span of the basis `b`, let `ε > 0`, and let `s > 0` with
`s ≥ η_ε(L) = smoothingParameter L ε`. Then the Gaussian of width `s` centred at zero, reduced
modulo `L`, is within statistical distance `ε / 2` of uniform: `statisticalDistance L b s ≤ ε / 2`,
where `statisticalDistance` is `(1/2)∫` over `ZSpan.fundamentalDomain b` of the absolute
difference between `foldedDensity L s` and `uniformDensity L`.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on
Gaussian Measures", SIAM Journal on Computing 37(1), 2007, Lemma 4.1. -/
public theorem_wanted smoothingParameter_uniformity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) (ε : ℝ) (hε : 0 < ε)
    (s : ℝ) (hs : 0 < s) (hle : smoothingParameter L ε ≤ s) :
    statisticalDistance L b s ≤ ε / 2

end Cslib.Crypto.SmoothingParameter
