/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.VerticalStalkQuotient

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelLineMetrics NonarchimedeanChernModels DivisorialModels

example {K : Type} [NormedField K] {X : Over (Spec (.of K))}
    {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {d : ℕ} {L : Fin d → X.left.Modules}
    (M : ModelTuple K X h d L) (V : ValuationResidue K h) (v : DiscreteValuation K)
    (z : (specialFibre M V).left) (a : M.scheme.presheaf.stalk (specialProjection M V z)) :
    (specialProjection M V).stalkMap z a = 0 ↔
      baseToStalk M.structureMap (specialProjection M V z) (baseParameter h v) ∣ a := by
  change a ∈ RingHom.ker ((specialProjection M V).stalkMap z).hom ↔ _
  rw [special_kernel M V v, Ideal.mem_span_singleton]
