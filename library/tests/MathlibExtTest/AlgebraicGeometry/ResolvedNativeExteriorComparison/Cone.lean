/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Cone

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {X Y : Cochains k} (f : X ⟶ Y)

example [IsIso f] : QuasiIso f :=
  ConeExact.quasiIso fun i j t _ _ => ConeExact.of_isIso f i j t

example (h : ConeExact f (-1) 0 1) :
      Function.Injective (HomologicalComplex.homologyMap f 1) ∧
        Function.Surjective (HomologicalComplex.homologyMap f 0) :=
  ⟨h.injective rfl, h.surjective (by decide) rfl⟩
