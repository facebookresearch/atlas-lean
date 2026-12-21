/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AffinePOTVirtualClassConeTranslationStability

/-!
# Tests for cone translation stability

The coordinate image contains the translation orbit of each atlas point.
-/

open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted

variable {B C : Type} [CommRing B] [Algebra ℂ B] [IsNoetherianRing B]
  [CommRing C] [Algebra B C] {P : Algebra.Extension.{0} ℂ B} {F : ConePresentation P}
  (hP : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
  (hF : IsObstructionTheory F)

-- A translation that changes a coordinate gives a distinct point in the same groupoid.
example (a : AtlasPoint F C) (t : (Fin F.zeroRank → B) →ₗ[B] C)
    (x : Fin F.negativeRank → B) (hx : t (F.differential x) ≠ 0) :
    ∃ b : AtlasPoint F C, coordinates F C b x ≠ coordinates F C a x ∧
      ∃ f : AtlasHom F C a b, f.translation = t := by
  obtain ⟨b, hb⟩ := cone_translation_stability P F hP hF C a t
  refine ⟨b, ?_, ⟨⟨t, hb⟩, rfl⟩⟩
  have h := LinearMap.congr_fun hb x
  change coordinates F C b x = coordinates F C a x + t (F.differential x) at h
  rw [h]
  exact fun he => hx (add_left_cancel (he.trans (add_zero _).symm))

-- An inverse translation restores every original coordinate.
example (a : AtlasPoint F C) (t : (Fin F.zeroRank → B) →ₗ[B] C) :
    ∃ b c : AtlasPoint F C, ∃ f : AtlasHom F C a b, ∃ g : AtlasHom F C b c,
      f.translation = t ∧ g.translation = -t ∧ coordinates F C c = coordinates F C a := by
  obtain ⟨b, hb⟩ := cone_translation_stability P F hP hF C a t
  obtain ⟨c, hc⟩ := cone_translation_stability P F hP hF C b (-t)
  refine ⟨b, c, ⟨t, hb⟩, ⟨-t, hc⟩, rfl, rfl, ?_⟩
  rw [hc, hb, LinearMap.neg_comp, add_neg_cancel_right]
