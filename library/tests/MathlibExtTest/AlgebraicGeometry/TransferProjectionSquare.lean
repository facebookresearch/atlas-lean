/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.TransferProjectionSquare

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
variable {k : Type} [Field k] {U X Y : SmoothScheme k} (g : Generator U X) (h : Generator X Y)

example : IsFinite (pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (composition_isPullback g h).flip
    h.presentation.finite

example : Finite (irreducibleComponents (compositionScheme g h)) := by
  have := composition_isNoetherian g h
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
