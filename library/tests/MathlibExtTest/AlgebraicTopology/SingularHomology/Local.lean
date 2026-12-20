/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Local

/-! # Local homology: identity and neighborhood inclusions -/

open AlgebraicTopology CategoryTheory Set Topology

universe u

example (X : TopCat.{u}) (x : X) : puncturedPairMap (𝟙 X) x (fun _ h => h) = 𝟙 _ := by
  ext <;> rfl

-- The actual inclusion of an open neighborhood induces the isomorphism, even in degree zero.
example (G : AddCommGrpCat.{u}) (X : TopCat.{u}) [T1Space X] {U : Set X} (hU : IsOpen U)
    (x : U) : IsIso ((relativeSingularHomologyFunctor _ G 0).map
      (puncturedPairMap (TopCat.subspaceIncl U) x fun _ => Subtype.val_injective.ne)) :=
  isIso_localSingularHomologyMap_of_isOpenEmbedding G 0 (TopCat.subspaceIncl U)
    hU.isOpenEmbedding_subtypeVal x (isClosed_singleton (x := (x : X)))

-- The comparison can be used between different ambient spaces, in either direction.
noncomputable example (G : AddCommGrpCat.{u}) (n : ℕ) {X Y : TopCat.{u}}
    [T1Space X] [T1Space Y] {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x : U) : localSingularHomology G n Y (e x) ≅ localSingularHomology G n X x :=
  (localSingularHomologyNeighborhoodIso G n hU hV e x isClosed_singleton isClosed_singleton).symm
