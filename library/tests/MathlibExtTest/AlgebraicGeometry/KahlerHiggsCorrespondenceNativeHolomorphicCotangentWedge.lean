/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeHolomorphicCotangentWedge

/-! # Tests for the holomorphic cotangent wedge -/

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

-- A tensor square maps to the zero section, including on the empty open.
example (U : Opens M) (α : holomorphicFormModule (n := n) U 1) :
    ((native_holomorphic_cotangent_wedge (n := n) (M := M)).map.val.app (op U)).hom
      (holomorphicTensorSection (holomorphicOmega 1) (holomorphicOmega 1) U α α) = 0 := by
  apply Subtype.ext
  funext x
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  refine ((native_holomorphic_cotangent_wedge (n := n) (M := M)).normalized
    U α α x (v 0) (v 1)).trans ?_
  rw [mul_comm, sub_self]
  rfl

-- The order of the two covectors fixes the sign even when one matrix entry is arbitrary.
example (U : Opens M) (α β : holomorphicFormModule (n := n) U 1) (x : U) (u v : Coordinates n)
    (hu : α.val x ![u] = 0) (hv : α.val x ![v] = 1) (ku : β.val x ![u] = 1) :
    (((native_holomorphic_cotangent_wedge (n := n) (M := M)).map.val.app (op U)).hom
      (holomorphicTensorSection (holomorphicOmega 1) (holomorphicOmega 1) U α β)).val x
        ![u, v] = -1 := by
  rw [native_holomorphic_cotangent_wedge.normalized, hu, hv, ku, one_mul, zero_mul, zero_sub]
