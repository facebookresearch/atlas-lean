/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Lattice.SmoothingParameterUniformity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Gaussian smoothing above the smoothing parameter -/

namespace CSLibExtTest.Crypto.Lattice.SmoothingParameterUniformity

open Cslib.Crypto.SmoothingParameter MeasureTheory

/-- The standard basis of the Euclidean plane. -/
noncomputable abbrev planeBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The integer lattice `ℤ²` of the Euclidean plane, spanned by the standard basis. -/
noncomputable abbrev integerLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range planeBasis)

/-- The integer lattice `ℤ²` has covolume `1`, so its uniform density is `1`. -/
theorem uniformDensity_integerLattice : uniformDensity integerLattice = 1 := by
  rw [uniformDensity, ZLattice.covolume_eq_measure_fundamentalDomain integerLattice volume
    (ZSpan.isAddFundamentalDomain planeBasis volume), measureReal_def,
    measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped planeBasis volume),
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]
  simp

/-- The folded density is periodic modulo the lattice. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (y : E) (v : L) :
    foldedDensity L s (y + v) = foldedDensity L s y := by
  unfold foldedDensity
  rw [← (Equiv.addLeft v).tsum_eq (fun w : L ↦ (s ^ Module.finrank ℝ E)⁻¹ *
    Cslib.Crypto.DiscreteGaussian.gaussianFunction (E := E) s 0 (y + (w : E)))]
  simp only [Equiv.coe_addLeft, Submodule.coe_add, add_assoc]

/-- On the integer lattice `ℤ²`, for `ε > 0` and `s > 0` with `η_ε(ℤ²) ≤ s`, the Gaussian of
width `s` folded onto the unit square is within `ε / 2` of the constant density `1`. -/
example (ε : ℝ) (hε : 0 < ε) (s : ℝ) (hs : 0 < s)
    (hle : smoothingParameter integerLattice ε ≤ s) :
    (1 / 2 : ℝ) * ∫ y in ZSpan.fundamentalDomain planeBasis,
      |foldedDensity integerLattice s y - 1| ≤ ε / 2 := by
  have h := smoothingParameter_uniformity integerLattice planeBasis rfl ε hε s hs hle
  rwa [statisticalDistance, uniformDensity_integerLattice] at h

end CSLibExtTest.Crypto.Lattice.SmoothingParameterUniformity
