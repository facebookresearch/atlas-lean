/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.TransferComponentDominance

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
variable {k : Type} [Field k] {U X Y : SmoothScheme k} (g : Generator U X) (h : Generator X Y)

example (z : irreducibleComponents (compositionScheme g h))
    (x : g.presentation.scheme) :
    (pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _) z.2.1.genericPoint ⤳
      x := by
  rw [composition_genericPoint]
  exact genericPoint_specializes x
