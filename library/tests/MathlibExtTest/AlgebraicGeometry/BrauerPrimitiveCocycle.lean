/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.BrauerPrimitiveCocycle

/-!
# Tests for the primitive two-cocycle
-/

open AlgebraicGeometry.BrauerCoefficients AlgebraicGeometry.BrauerLocalInvariant
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (E : IntermediateField K (SeparableClosure K))
  [FiniteDimensional K E] [IsGalois K E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [ValuativeExtension K E] (F : FrobeniusLayer K E) (π : Kˣ)

example (g h : Field.absoluteGaloisGroup K) (hπ : π ≠ 1) :
    inhomogeneousValue K (source_primitive_cocycle K E F π).val g h ≠ 0 ↔
      Module.finrank K E ≤ frobeniusExponent K E F g + frobeniusExponent K E F h := by
  rw [(source_primitive_cocycle K E F π).property, primitiveValue]
  split
  · rename_i hc
    refine iff_of_true (fun hu => hπ ?_) hc
    apply Units.ext
    apply (algebraMap K (SeparableClosure K)).injective
    rw [Units.val_one, map_one]
    exact congrArg (fun u : SepUnits K => u.toMul.val) hu
  · simp_all

example (I : NormalizedLocalInvariant K) (hπ : valuation K (π : K) = uniformizer K) :
    I.val (cocycleClass K (source_primitive_cocycle K E F π).val) =
      ((1 / (Module.finrank K E : ℚ) : ℚ) : InvariantTarget) :=
  I.property E F π hπ _ (source_primitive_cocycle K E F π).property
