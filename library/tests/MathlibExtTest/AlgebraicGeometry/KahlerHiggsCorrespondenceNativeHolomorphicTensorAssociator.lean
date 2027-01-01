/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeHolomorphicTensorAssociator

/-! # Tests for the associator of holomorphic sheaf tensors -/

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicSheafHiggsModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

-- The inverse reassociates pure sections in the opposite direction, on any open set.
example (E F G : HolomorphicModules (n := n) (M := M)) (U : Opens M)
    (e : E.val.obj (op U)) (f : F.val.obj (op U)) (g : G.val.obj (op U)) :
    ((native_holomorphic_tensor_associator.iso E F G).inv.val.app (op U)).hom
      (holomorphicTensorSection E (holomorphicTensor F G) U e
        (holomorphicTensorSection F G U f g)) =
      holomorphicTensorSection (holomorphicTensor E F) G U
        (holomorphicTensorSection E F U e f) g := by
  rw [← native_holomorphic_tensor_associator.normalized E F G U e f g]
  exact congrArg (fun k ↦ (k.val.app (op U)).hom
    (holomorphicTensorSection (holomorphicTensor E F) G U (holomorphicTensorSection E F U e f) g))
    (native_holomorphic_tensor_associator.iso E F G).hom_inv_id
