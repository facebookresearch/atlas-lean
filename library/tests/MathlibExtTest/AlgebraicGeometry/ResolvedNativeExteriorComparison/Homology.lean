/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Homology

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {X Y : Cochains k}

example (a : X ⟶ Y) (b : Y ⟶ X) (h : Homotopy (a ≫ b) (𝟙 X))
    (h' : b ≫ a = 𝟙 Y) : QuasiIso a := by
  apply quasiIso_of_splittings a b (𝟙 Y) (𝟙 Y) (𝟙 Y) a (by infer_instance) h (by simp)
  · exact Homotopy.ofEq (by simp [h'])
  · simp [h']
