/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteTransferOpenTarget

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

-- Two choices of bounds on the same intersection give the same alternating sum.
example {A Z W : Scheme.{0}} {i : Z ⟶ A} {j : W ⟶ A} {t : intersectionScheme i j}
    (d d' : LocalTorBounds i j t) : d.euler = d'.euler :=
  d.euler_eq_of_open d' (𝟙 A) (𝟙 Z) (𝟙 W) (by simp) (by simp) rfl rfl

-- The empty sum needs no assumptions about the image of any generator.
example {k : Type} [Field k] (D : CompositionSystem k) (G : GraphSystem k)
    [CorrespondenceLaws D G] {U V X Y : SmoothScheme k} (f : V ⟶ U) (j : X ⟶ Y)
    [IsOpenImmersion j.left] :
    ∃ b : Cycles V X, composeCycles D (graphCycle G f) (0 : Cycles U Y) =
      composeCycles D b (graphCycle G j) := by
  simpa only [Finset.sum_empty] using restrict_sum_factors_open D G (∅ : Finset Empty)
    (fun _ ↦ 1) f j Empty.elim (by simp)
