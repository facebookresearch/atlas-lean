/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.InducedIso

open CategoryTheory SSet
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open scoped Simplicial

-- A parameter path compares the values on every object of the homotopy category.
example {X Y : SSet} {f g : X ⟶ Y} (h : functorClass f = functorClass g) (x : X _⦋0⦌) :
    Nonempty (SSet.HomotopyCategory.mk (f.app _ x) ≅ SSet.HomotopyCategory.mk (g.app _ x)) :=
  (iso_of_functorClass_eq h).map fun i => i.app (SSet.HomotopyCategory.mk x)
