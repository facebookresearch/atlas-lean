/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeHolomorphicSmoothInclusion
import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModulesHolomorphicCoefficientSheafCondition

/-! # Tests for the inclusion of holomorphic functions into smooth functions -/

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels
open scoped Manifold ContDiff

-- The map on each open is injective, including on the empty open.
example {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M] (U : Opens M) :
    Function.Injective ((native_holomorphic_smooth_inclusion (n := n) (M := M)).map.hom.app
      (op U)) := by
  let S := native_holomorphic_smooth_inclusion (n := n) (M := M)
  intro f g h
  apply Subtype.ext
  funext x
  rw [← S.normalized U f x, ← S.normalized U g x, h]

-- On the complex line the coordinate function retains its value after smooth restriction.
attribute [local instance] holomorphic_coefficient_sheaf_condition in
example (U V : Opens (Coordinates 1)) (h : V ≤ U) :
    ∃ f : HolomorphicScalars (n := 1) U, ∀ x : V,
      (show C^∞⟮𝓘(ℝ, Coordinates 1), V; 𝓘(ℝ, ℂ), ℂ⟯ from
        (smoothStructureRing (n := 1) (M := Coordinates 1)).obj.map (homOfLE h).op
          ((native_holomorphic_smooth_inclusion (n := 1) (M := Coordinates 1)).map.hom.app
            (op U) f)) x = x.val 0 := by
  let p : Coordinates 1 →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hp : IsHolomorphic (Coordinates 1) (Coordinates 1) (fun y : U ↦ p y.val) := by
    intro a
    apply p.contDiff.contDiffOn.congr
    intro z hz
    rw [chartFunction, dite_eq_left hz]
    rfl
  let f : HolomorphicScalars (n := 1) U := ⟨fun y ↦ p y.val, hp⟩
  exact ⟨f, fun x ↦ (native_holomorphic_smooth_inclusion (n := 1)).normalized U f
    ⟨x.val, h x.property⟩⟩
