/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.HomIntoChains
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.GroupTheory.Divisible

/-! # Tests for the source variance of Hom into singular chains -/

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Opposite

-- With the integers in the source the circle retains its integral first homology.
example : Nonempty (((homIntoSingularChains singularIntegralCoefficients.{0}).obj
    (TopCat.sphere 1)).homology 1 ≅ singularIntegralCoefficients.{0}) :=
  ⟨(homologyFunctor AddCommGrpCat (.down ℕ) 1).mapIso
    (homIntoSingularChainsIntIso.app (TopCat.sphere 1)) ≪≫
      sphereHomologyDiagonalIso singularIntegralCoefficients 1 (by decide)⟩

-- A point distinguishes Hom in the source from ordinary mod-five coefficients: zero versus five
-- elements in degree zero.
example :
    let X := TopCat.of Unit
    let G := AddCommGrpCat.of (ULift.{0} (ZMod 5))
    IsZero (((homIntoSingularChains G).obj X).homology 0) ∧
      Nat.card (((singularHomologyFunctor.{0} AddCommGrpCat.{0} 0).obj G).obj X) = 5 := by
  intro X G
  refine ⟨(isZero_homIntoSingularChains_zmod_rat_homology X 0 5).1, ?_⟩
  let e := asIso ((TopCat.of Unit).singularHomology₀ε G)
  exact (Nat.card_congr e.addCommGroupIsoToAddEquiv.toEquiv).trans (by simp [G])

-- An infinite group of exponent two has zero Hom-into-chains homology even on an infinite space.
example (n : ℕ) :
    IsZero (((homIntoSingularChains (AddCommGrpCat.of (ℕ → ZMod 2))).obj
      (TopCat.of ℕ)).homology n) := by
  apply (homIntoSingularChains_vanish_iff _).mpr _ (TopCat.of ℕ) n
  intro a
  ext v
  have hv : v + v = 0 := funext fun i => by
    change v i + v i = 0
    simpa only [two_nsmul] using (ZModModule.char_nsmul_eq_zero 2 (v i))
  have h := congrArg a hv
  rw [map_add, map_zero] at h
  change a v = 0
  omega

-- A mixed source ℤ × ℚ is detected at a point by the integer projection, even though its
-- rational summand alone gives zero homology on every space.
example :
    let G := AddCommGrpCat.of (ℤ × ℚ)
    ¬ IsZero (((homIntoSingularChains G).obj (TopCat.of PUnit.{1})).homology 0) := by
  intro G h
  let e := homIntoSingularChainsPointZeroIso G
  have hz := h.of_iso e.symm
  let a : G →+ ℤ := AddMonoidHom.fst ℤ ℚ
  have ha : a = 0 := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) a
  have bad : (1 : ℤ) = 0 := DFunLike.congr_fun ha ((1, 0) : ℤ × ℚ)
  exact one_ne_zero bad
