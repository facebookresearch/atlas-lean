/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GoldmanAutFreeGroupErgodicAMR109Problem0190

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Group.Circle

namespace MathlibExtTest.GroupTheory.GoldmanAutFreeGroupErgodicAMR109Problem0190

open MathlibExt.GroupTheory.GoldmanAutFreeGroupErgodicAMR109Problem0190Wanted
open MeasureTheory

/-- A positive-measure invariant set of circle triples has null complement. -/
example (μ : Measure Circle) [μ.IsHaarMeasure] (A : Set (Fin 3 → Circle)) (hA : MeasurableSet A)
    (hinv : ∀ φ : MulAut (FreeGroup (Fin 3)), autAction φ ⁻¹' A = A)
    (hpos : 0 < Measure.pi (fun _ => μ) A) : Measure.pi (fun _ => μ) Aᶜ = 0 :=
  (goldmanErgodicity_holds 3 le_rfl (EuclideanSpace ℝ (Fin 1)) Circle μ A hA hinv).resolve_left
    hpos.ne'

/-- Positive measure of the complement forces an invariant set of circle tuples to be null. -/
example {n : ℕ} (hn : 3 ≤ n) (μ : Measure Circle) [μ.IsHaarMeasure] (A : Set (Fin n → Circle))
    (hA : MeasurableSet A) (hinv : ∀ φ : MulAut (FreeGroup (Fin n)), autAction φ ⁻¹' A = A)
    (hpos : 0 < Measure.pi (fun _ => μ) Aᶜ) : Measure.pi (fun _ => μ) A = 0 :=
  (goldmanErgodicity_holds n hn (EuclideanSpace ℝ (Fin 1)) Circle μ A hA hinv).resolve_right
    hpos.ne'

end MathlibExtTest.GroupTheory.GoldmanAutFreeGroupErgodicAMR109Problem0190
