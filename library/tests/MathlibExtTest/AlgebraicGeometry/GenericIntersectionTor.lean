/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GenericIntersectionTor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

example {A Z W : Scheme.{0}} {k : Type} [Field k] (s : A ⟶ Spec (.of k)) [Smooth s]
    (i : Z ⟶ A) (j : W ⟶ A) [IsClosedImmersion i] [IsClosedImmersion j]
    (z : irreducibleComponents (intersectionScheme i j)) :
    (∀ n, Module.length (intersectionRing i j z.2.1.genericPoint)
      (intersectionTor i j z.2.1.genericPoint n) ≠ ⊤) ∧
    ∃ b, ∀ n ≥ b, IsZero (intersectionTor i j z.2.1.genericPoint n) := by
  obtain ⟨D⟩ := nonempty_localTorBounds s i j z
  exact ⟨D.finite, D.bound, D.vanishes⟩
