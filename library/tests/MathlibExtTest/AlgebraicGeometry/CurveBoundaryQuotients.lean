/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CurveBoundaryQuotients

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveFrameBoundary
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus

universe u

-- No points omitted means that a supported quotient has no sections.
example {X : Scheme.{u}} {D : Cover X} [IsEmpty D.Point] {K L : X.Modules}
    {i : K ⟶ L} {t : ∀ x, Γ(X, D.V x)} {v : ∀ x, Γ(L, D.V x)}
    (m : Modification D i t v) (a : Γ(cokernel i, ⊤)) : a = 0 := by
  apply (bijective_boundary D (cokernel i) (fun _ h ↦ m.vanish h)).injective
  exact funext fun x ↦ isEmptyElim x

-- The Euler differences agree even with unrelated source sheaves.
example {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (D : Cover X) {K L K' L' : X.Modules}
    {i : K ⟶ L} {i' : K' ⟶ L'} {v : ∀ x, Γ(L, D.V x)} {v' : ∀ x, Γ(L', D.V x)}
    (m : Modification D i D.s v) (m' : Modification D i' D.s v')
    [Module.Finite k (cohomology f L 0)] [Module.Finite k (cohomology f L 1)]
    [Module.Finite k (cohomology f L' 0)] [Module.Finite k (cohomology f L' 1)] :
    finrankEuler01 f L - finrankEuler01 f K = finrankEuler01 f L' - finrankEuler01 f K' := by
  obtain ⟨d, h⟩ := exists_euler_change f D D.s (fun _ ↦ ⟨1, by simp⟩)
  rw [h m inferInstance inferInstance, h m' inferInstance inferInstance]
  omega
