/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.VerticalComponentStalk

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelLineMetrics NonarchimedeanChernModels DivisorialModels

open SchemeComponentIntersectionModels

-- The parameter is a generator on the ambient model stalk.
example {K : Type} [NormedField K] {X : Over (Spec (.of K))}
    {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {d : ℕ} {L : Fin d → X.left.Modules}
    (M : ModelTuple K X h d L) (V : ValuationResidue K h) (v : DiscreteValuation K)
    (normal : ∀ y : M.scheme, IsDomain (M.scheme.presheaf.stalk y) ∧
      IsIntegrallyClosed (M.scheme.presheaf.stalk y))
    {C : Component (specialFibre M V).left} (T : ReducedComponent (specialFibre M V).left C) :
    let y := specialProjection M V (T.inclusion T.genericPoint)
    ∃ t : M.scheme.presheaf.stalk y, t ≠ 0 ∧ IsLocalRing.maximalIdeal _ = Ideal.span {t} := by
  let y := specialProjection M V (T.inclusion T.genericPoint)
  have := (normal y).1
  have : IsDiscreteValuationRing (M.scheme.presheaf.stalk y) := vertical_dvr M V v normal T
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (M.scheme.presheaf.stalk y)
  exact ⟨t, ht.ne_zero, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht⟩
