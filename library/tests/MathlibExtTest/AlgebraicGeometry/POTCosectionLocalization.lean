/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.POTCosectionLocalization

open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.POTCosections
open MathlibExt.AlgebraicGeometry.POTVirtualPullback
open WantedExt.AlgebraicGeometry.POTCosectionLocalizationWanted

variable {B : Type} [CommRing B] [Algebra ℂ B] (P : Algebra.Extension.{0} ℂ B)
    (F : ConePresentation P)
    (hp : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (ho : IsObstructionTheory F) (s : Cosection F)

include hp ho

-- Support means membership in the radical, not necessarily the cone ideal itself.
example : bundleEquation F s ∈ (coneIdeal F).radical := by
  obtain ⟨n, hn⟩ := cosection_cone_reduction P F hp ho s
  exact ⟨n, RingHom.mem_ker.mpr ((map_pow (atlasHom F).toRingHom _ _).trans hn)⟩

-- The matrix coordinates of a point over a reduced algebra annihilate the cycle vector.
example {C : Type} [CommRing C] [Algebra B C] [IsReduced C] (a : AtlasPoint F C) :
    coordinates F C a s.vector = 0 :=
  IsReduced.eq_zero _ ((cosection_cone_reduction P F hp ho s).map a.map.toRingHom)
