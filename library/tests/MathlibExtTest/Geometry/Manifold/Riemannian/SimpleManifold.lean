/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.Riemannian.SimpleManifold

/-! # Tests for simple Riemannian manifolds -/

open Bundle
open scoped Manifold ContDiff

variable (m : ℕ) (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (Nat.succ m)) M]
  [IsManifold (𝓡∂ (Nat.succ m)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (Nat.succ m)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (Nat.succ m)) ∞
    (EuclideanSpace ℝ (Fin (Nat.succ m))) (fun x : M ↦ TangentSpace (𝓡∂ (Nat.succ m)) x)]

-- The general conditions are stated without compactness, connectedness, separation or
-- countability of `M`, and without a boundary point.
example : Prop := Manifold.IsSimpleRiemannianManifold m M

section Simple

variable (hm : 2 ≤ Nat.succ m) [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [Nonempty ((𝓡∂ (Nat.succ m)).boundary M)]

-- In the setting of the definition, simplicity is the proposition of the general conditions.
example : (Manifold.SimpleRiemannianManifold m hm M).val =
    Manifold.IsSimpleRiemannianManifold m M :=
  rfl

-- The defining equivalence unfolds: a simple manifold has no conjugate points along geodesics
-- defined on all of `ℝ`.
example (h : (Manifold.SimpleRiemannianManifold m hm M).val) :
    Manifold.HasNoConjugatePoints (𝓡∂ (Nat.succ m)) M :=
  ((Manifold.SimpleRiemannianManifold m hm M).property.mp h).2.1

end Simple
