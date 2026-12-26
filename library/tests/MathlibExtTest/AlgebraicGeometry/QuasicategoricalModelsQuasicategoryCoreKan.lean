/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.QuasicategoricalModelsQuasicategoryCoreKan

open CategoryTheory SSet
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted
open scoped Simplicial

-- Both outer horns extend, including in the core of a functor quasicategory.
example (X : SSet) [Quasicategory X] (n : ℕ)
    (f : (Λ[n + 2, 0] : SSet) ⟶ core X) :
    ∃ g : Δ[n + 2] ⟶ core X, f = Λ[n + 2, 0].ι ≫ g := by
  let := quasicategory_core_kan X
  exact KanComplex.hornFilling f

example (X Y : SSet) [Quasicategory Y]
    (f : (Λ[3, 3] : SSet) ⟶ core ((ihom X).obj Y)) :
    ∃ g : Δ[3] ⟶ core ((ihom X).obj Y), f = Λ[3, 3].ι ≫ g := by
  let := quasicategory_core_kan ((ihom X).obj Y)
  exact KanComplex.hornFilling f

-- One-dimensional outer horn (degenerate-edge case).
example (X : SSet) [Quasicategory X] (f : (Λ[1, 0] : SSet) ⟶ core X) :
    ∃ g : Δ[1] ⟶ core X, f = Λ[1, 0].ι ≫ g := by
  let := quasicategory_core_kan X
  exact KanComplex.hornFilling f
