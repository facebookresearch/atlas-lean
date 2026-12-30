/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.CyclicResultant

/-! # Tests for signed cyclic resultants -/

open Polynomial

namespace CyclicValues

-- At index one the linear polynomial is in the second slot, so the sign depends on p.
example (p : ℂ[X]) (hp : p ≠ 0) : seq p hp 1 = (-1 : ℂ) ^ p.natDegree * p.eval 1 := by
  rw [(rules p p hp hp).1 1]
  change p.resultant (X ^ (1 : ℕ) - 1) p.natDegree 1 = _
  rw [pow_one, ← map_one (C : ℂ →+* ℂ[X]), resultant_X_sub_C_right _ _ _ le_rfl]

-- For a linear first argument the terms are evaluated without any sign change.
private lemma linear (z : ℂ) (m : ℕ+) :
    seq (X - C z) (X_sub_C_ne_zero z) m = z ^ (m : ℕ) - 1 := by
  rw [seq, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl, eval_sub, eval_X_pow, eval_one]

-- Neither a nonreal value nor a vanishing term is excluded.
example :
    let r := seq (X - C Complex.I) (X_sub_C_ne_zero Complex.I)
    r 1 = Complex.I - 1 ∧ r 4 = 0 := by
  intro r
  rw [show r 1 = Complex.I ^ (1 : ℕ) - 1 from linear _ 1,
    show r 4 = Complex.I ^ (4 : ℕ) - 1 from linear _ 4, pow_one, Complex.I_pow_four, sub_self]
  exact ⟨rfl, rfl⟩

-- A root at zero gives the signed value −1, even at an odd index.
example : seq X (X_ne_zero (R := ℂ)) 3 = -1 := by
  simpa using linear 0 3

end CyclicValues
