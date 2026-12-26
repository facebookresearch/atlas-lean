/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HadamardProductCircleBound
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace MathlibExt.Analysis.HadamardProductCircleBoundWanted

private def identityMap : ClassS where
  f := id
  a k := if k = 1 then 1 else 0
  holo := differentiableOn_id
  map_zero := rfl
  deriv_one := hasDerivAt_id _
  inj := Set.injOn_id _
  coeff_zero := by simp
  coeff_one := by simp
  taylor z _ := by
    refine (hasSum_ite_eq (1 : ℕ) z).congr_fun fun k => ?_
    by_cases h : k = 1 <;> simp [h]

example (P : Polynomial ℂ) (hp : P.natDegree ≤ 1) :
    circleMax (Polynomial.C (P.coeff 1) * Polynomial.X) ≤ circleMax P := by
  simpa [hadamardProduct, identityMap, Finset.sum_range_succ] using
    conjecture_holds 1 identityMap P hp

example (S : ClassS) (p : ℂ) : circleMax (0 : Polynomial ℂ) ≤ 0 := by
  simpa [hadamardProduct, S.coeff_zero] using
    conjecture_holds 0 S (Polynomial.C p) (by simp)

example (S : ClassS) (n : ℕ) :
    circleMax (Polynomial.C (S.a n) * Polynomial.X ^ n) ≤
      n * circleMax (Polynomial.X ^ n) := by
  have he : hadamardProduct S.a (Polynomial.X ^ n) n =
      Polynomial.C (S.a n) * Polynomial.X ^ n := by
    rw [hadamardProduct, Finset.sum_eq_single_of_mem n (by simp)]
    · simp
    · intro k _ hk
      simp [Polynomial.coeff_X_pow, hk]
  rw [← he]
  exact conjecture_holds n S _ (by simp)

end MathlibExt.Analysis.HadamardProductCircleBoundWanted
