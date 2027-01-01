/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.TransferImageSupports

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
variable {k : Type} [Field k] {U X Y : SmoothScheme k} (g : Generator U X) (h : Generator X Y)

example (P : CompositionProjection g h) (z : irreducibleComponents (compositionScheme g h)) :
    ∃ d : Generator U Y, P.map z.2.1.genericPoint ∈ d.support ∧
      IsFinite (d.presentation.inclusion ≫ pullback.fst U.scheme.hom Y.scheme.hom) := by
  obtain ⟨d, hd⟩ := exists_composition_image g h P z
  refine ⟨d, ?_, d.presentation.finite⟩
  change P.map z.2.1.genericPoint ∈ (d.support : Set (productScheme U Y))
  rw [hd]
  exact subset_closure rfl
