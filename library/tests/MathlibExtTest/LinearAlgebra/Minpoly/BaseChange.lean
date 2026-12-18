/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathlibExt.LinearAlgebra.Minpoly.BaseChange

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Minpoly.BaseChange

-- In Axler's real-to-complex case, the coefficient in each degree is the original real number.
example {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : End ℝ V) (i : ℕ) :
    (minpoly ℂ (T.baseChange ℂ)).coeff i = ((minpoly ℝ T).coeff i : ℂ) := by
  rw [T.minpoly_baseChange ℂ, coeff_map]
  rfl

-- In particular, extending scalars does not shorten a shortest monic annihilating relation.
example {K V : Type*} (L : Type*) [Field K] [Field L] [Algebra K L] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T : End K V) :
    (minpoly L (T.baseChange L)).natDegree = (minpoly K T).natDegree := by
  rw [T.minpoly_baseChange L, (minpoly.monic (LinearMap.isIntegral T)).natDegree_map]

end MathlibExtTest.LinearAlgebra.Minpoly.BaseChange
