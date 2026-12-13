/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.AxisCircleHomology
import Mathlib.Tactic

local notation "axes" => CyclicWedgeCover.base (0 : UnitAddCircle)
open AxisPowerTorus AlgebraicTopology CategoryTheory CategoryTheory.Limits
open GridComb (axis)

-- A homomorphism out of positive homology is determined by its restrictions to the two circles.
example (k : ℕ) (hk : 0 < k) (B : AddCommGrpCat.{0}) (f g : singularHomologyℤ k
  (TopCat.of axes) ⟶ B)
    (h : ∀ b, (singularHomologyℤFunctor k).map (TopCat.ofHom (axis b)) ≫ f =
      (singularHomologyℤFunctor k).map (TopCat.ofHom (axis b)) ≫ g) : f = g := by
  let a := (singularHomologyℤFunctor k).map (TopCat.ofHom (axis false))
  let b := (singularHomologyℤFunctor k).map (TopCat.ofHom (axis true))
  have : IsIso (biprod.desc a b) := axes_homology k hk
  apply (cancel_epi (biprod.desc a b)).mp; apply biprod.hom_ext'
  · simpa only [biprod.inl_desc_assoc] using h false
  · simpa only [biprod.inr_desc_assoc] using h true
