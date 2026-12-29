/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ReductionIdeal

/-!
# The zero composite ideal

For successive closed immersions, test the map of ideals when the
composite induces an injective stalk map.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

example {X S Y : Scheme} (r : X ⟶ S) (j : S ⟶ Y)
    [IsClosedImmersion r] [IsClosedImmersion j] (x : X)
    (h : Function.Injective ((r ≫ j).stalkMap x).hom) :
    IsIso ((stalk ((r ≫ j) x)).map (reduceIdeal r j)) := by
  have hj : Function.Injective (j.stalkMap (r x)).hom := by
    rw [Scheme.Hom.stalkMap_comp] at h
    exact fun _ _ e => h (congrArg (r.stalkMap x) e)
  have he := (RingHom.injective_iff_ker_eq_bot _).mp h
  have hs : RingHom.ker (j.stalkMap (r x)).hom =
      RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2 := by
    erw [(RingHom.injective_iff_ker_eq_bot _).mp hj, he, sq, Ideal.bot_mul]
    rfl
  obtain ⟨hsu, hk⟩ := reduceIdeal_quotient r j x hs
  rw [he, Submodule.bot_smul] at hk
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨LinearMap.ker_eq_bot.mp hk, hsu⟩
