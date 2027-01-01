/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CurveFrameBoundary

open AlgebraicGeometry MathlibExt.AlgebraicGeometry.CurveFrameBoundary

universe u

-- Distinct boundary charts meet only on the common frame domain.
example {X : Scheme.{u}} (D : Cover X) (x y : ↥((D.U : Set X)ᶜ)) (h : x ≠ y) :
    D.V x ⊓ D.V y ≤ D.U := by
  intro z hz
  by_contra hn
  exact h (Subtype.ext ((D.isolate x z hz.1 hn).symm.trans (D.isolate y z hz.2 hn)))

-- The equation is invertible everywhere on the chart except at its marked point.
example {X : Scheme.{u}} (D : Cover X) (x : ↥((D.U : Set X)ᶜ)) (y : X) (hy : y ∈ D.V x) :
    IsUnit (X.presheaf.germ (D.V x) y hy (D.s x)) ↔ y ≠ x.val := by
  rw [← X.mem_basicOpen, D.basic]
  exact ⟨fun h e ↦ x.property (e ▸ h.2), fun h ↦
    ⟨hy, Classical.byContradiction fun hn ↦ h (D.isolate x y hy hn)⟩⟩
