/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.MotivicPowerBundlePullback
import Batteries.Tactic.Lint

/-! # Tests for the pullback of the associated power bundle -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicFinitePermutationModels MotivicPowerQuotientModels MotivicPowerDescentModels
open WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

section

variable {k H : Type} [Field k] [Group H] [Fintype H]
  [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
  (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
  (X : SmoothScheme k) (A : StandardSchemes P) (i : ℕ)
  (V : VectorQuotient P U r A i) (hV : V.IsNormalized P U r)

local notation "W" => powerBundlePullback k H P U n r X A i V hV

-- The smooth total space is the product with the original total, not a new presentation.
example : (W).bundle.smoothTotal = P.obj X V.bundle.smoothTotal := rfl

-- Compatible test-scheme points have exactly one simultaneous lift.
example {T : Scheme.{0}} (v : T ⟶ V.bundle.smoothTotal.scheme.left)
    (b : T ⟶ (P.obj X U.base).scheme.left)
    (h : v ≫ V.bundle.projection.left = b ≫ (P.geometry X U.base).snd.left) :
    ∃! t : T ⟶ (W).bundle.smoothTotal.scheme.left,
      t ≫ ((W).map P U r A i V).left = v ∧ t ≫ (W).bundle.projection.left = b := by
  let c := (W).cartesian
  exact ⟨c.lift v b h, ⟨c.lift_fst v b h, c.lift_snd v b h⟩,
    fun t ht => c.hom_ext (ht.1.trans (c.lift_fst v b h).symm)
      (ht.2.trans (c.lift_snd v b h).symm)⟩

end

#print axioms WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted.powerBundlePullback
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.MotivicPowerBundlePullback
