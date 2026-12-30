/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.TwoForms
import Mathlib.Algebra.MvPolynomial.Division

/-! # The intersection of two coordinate planes has at most one line -/

namespace MathlibExt.Geometry.MotionIncidences

example (S : Finset Line)
    (hs : ∀ L ∈ S, Contains (MvPolynomial.X 0) L ∧ Contains (MvPolynomial.X 1) L) :
    S.card ≤ 1 := by
  have hp : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℝ) := MvPolynomial.prime_X
  exact common_lines (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_X _ _)
    hp.ne_zero (MvPolynomial.X_ne_zero _) (hp.irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [MvPolynomial.X_dvd_X]; decide)) S hs

end MathlibExt.Geometry.MotionIncidences
