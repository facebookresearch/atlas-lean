/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CompletedModelCentre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelLineMetrics NonarchimedeanChernModels DivisorialModels

open ValuedLineFibres

example {K : Type} [NormedField K] {X : Over (Spec (.of K))}
    {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {d : ℕ} {L : Fin d → X.left.Modules}
    (M : ModelTuple K X h d L) (p : NonArchPoint K X) (v : DiscreteValuation K)
    (y : M.scheme) (f : M.scheme.presheaf.stalk y →+* X.left.residueField p.val.schemePoint)
    (hf : Spec.map (CommRingCat.ofHom f) ≫ M.scheme.fromSpecStalk y =
      X.left.fromSpecResidueField p.val.schemePoint ≫ M.genericMap)
    (hb : ∀ a, p.val.absoluteValue (f a) ≤ 1)
    (t : M.scheme.presheaf.stalk y)
    (ht : IsLocalRing.maximalIdeal (M.scheme.presheaf.stalk y) = Ideal.span {t})
    (hs : p.val.absoluteValue (f t) < 1) :
    ∃ (c : ModelCentre M p) (z : Spec (.of (residueIntegers K X p))),
      c.map z = y ∧ integralScalar K X h p (baseParameter h v) ∈ z.asIdeal := by
  obtain ⟨c, z, hz, rfl⟩ := completed_centre M p y f hf hb t ht hs
  exact ⟨c, z, rfl, (hz _).mpr ((completedScalar_norm K X p.val v.uniformizer).trans_lt v.small)⟩
