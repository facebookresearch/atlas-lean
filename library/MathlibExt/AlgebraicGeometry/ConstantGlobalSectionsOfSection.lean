/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProperGlobalSections
public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-!
# Constant global functions from a rational point

An integral scheme that is universally closed (for example proper) over a field `k` and has a
`k`-rational point has only constant global regular functions, in the sense of
`MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.HasConstantGlobalSections`. This is
`AlgebraicGeometry.isIso_appTop_of_isIntegral_of_universallyClosed`, and complements the instance
`HasConstantGlobalSections.of_isIntegral` over an algebraically closed field.

## Main results

* `MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.HasConstantGlobalSections.of_section`
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-- **Constant global functions from a rational point.** An integral scheme `X` with a universally
closed (for example proper) morphism `f : X ⟶ Spec k` to the spectrum of a field and a
`k`-rational point, a section `s` of `f`, has only constant global regular functions: the map
`k → Γ(X, 𝒪_X)` is bijective. -/
theorem HasConstantGlobalSections.of_section {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [UniversallyClosed f]
    (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) : HasConstantGlobalSections f :=
  ⟨(ConcreteCategory.isIso_iff_bijective _).mp
    (isIso_appTop_of_isIntegral_of_universallyClosed f s hs)⟩

end MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
