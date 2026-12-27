/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutivePowerfulTripletsNotCubeSubOneEqPrimeSqMulCubeAndCubeAddOne

/-! # Tests for prime squares times cubes on either side of a cube -/

namespace MathlibExtTest.NumberTheory
namespace ConsecutivePowerfulTripletsNotCubeSubOneEqPrimeSqMulCubeAndCubeAddOne

example (a b : ℤ) :
    ¬ ((30 : ℤ) ^ 3 - 1 = 7 ^ 2 * a ^ 3 ∧ (30 : ℤ) ^ 3 + 1 = 13 ^ 2 * b ^ 3) :=
  MetaMathlibExt.not_cube_sub_one_eq_prime_sq_mul_cube_and_cube_add_one
    (by decide : Nat.Prime 7) (by decide : Nat.Prime 13) 30 a b

example {p : ℕ} (hp : p.Prime) (a : ℤ) : (2 : ℤ) ^ 3 - 1 ≠ (p : ℤ) ^ 2 * a ^ 3 := by
  intro h
  exact MetaMathlibExt.not_cube_sub_one_eq_prime_sq_mul_cube_and_cube_add_one
    hp (by decide : Nat.Prime 3) 2 a 1 ⟨h, by decide⟩

example {q : ℕ} (hq : q.Prime) (b : ℤ) : (-2 : ℤ) ^ 3 + 1 ≠ (q : ℤ) ^ 2 * b ^ 3 := by
  intro h
  exact MetaMathlibExt.not_cube_sub_one_eq_prime_sq_mul_cube_and_cube_add_one
    (by decide : Nat.Prime 3) hq (-2) (-1) b ⟨by decide, h⟩

end ConsecutivePowerfulTripletsNotCubeSubOneEqPrimeSqMulCubeAndCubeAddOne

end MathlibExtTest.NumberTheory
