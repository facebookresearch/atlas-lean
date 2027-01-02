/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.IntegralVanish

/-!
# Tests for the vanishing of `ℓ`-adic cohomology above twice the dimension

The theorem applies to a point, whose cohomology vanishes in every positive degree, in
characteristic zero and in positive characteristic different from `ℓ`.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ProEtaleVanishing

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open WantedExt.AlgebraicGeometry.EllAdicCohomologyWanted

universe u

/-- The spectrum of an algebraically closed field is proper and smooth of dimension `0` over
itself, so its cohomology vanishes in positive degrees. -/
theorem subsingleton_point (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k] (hℓ : ℓ ≠ ringChar k)
    (n : ℕ) (hn : 0 < n) : Subsingleton ((Spec (.of k)).EllAdicCohomology ℓ n) := by
  have h1 : IsProper (Over.mk (𝟙 (Spec (.of k)))).hom := inferInstanceAs (IsProper (𝟙 _))
  have h2 : SmoothOfRelativeDimension 0 (Over.mk (𝟙 (Spec (.of k)))).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  exact integralVanish ℓ k (Over.mk (𝟙 (Spec (.of k)))) 0 n hℓ hn

/-- Characteristic zero, where every prime is allowed. -/
example : Subsingleton ((Spec (.of (AlgebraicClosure ℚ))).EllAdicCohomology 2 1) := by
  have h : ringChar (AlgebraicClosure ℚ) = 0 := ringChar.eq_zero
  exact subsingleton_point 2 _ (by rw [h]; decide) 1 one_pos

/-- Positive characteristic different from `ℓ`. -/
example : Subsingleton ((Spec (.of (AlgebraicClosure (ZMod 3)))).EllAdicCohomology 2 1) := by
  have h : ringChar (AlgebraicClosure (ZMod 3)) = 3 := ringChar.eq _ 3
  exact subsingleton_point 2 _ (by rw [h]; decide) 1 one_pos

end MathlibExtTest.AlgebraicGeometry.ProEtaleVanishing
