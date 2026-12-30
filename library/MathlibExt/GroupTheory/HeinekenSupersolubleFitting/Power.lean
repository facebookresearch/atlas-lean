/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Characters

/-!
# The eleventh-power map in coordinates
-/

@[expose] public section

namespace HeinekenWitness

private def moment (k : ℕ) : ℕ → F
  | 0 => 0
  | n + 1 => (n : F) ^ k + moment k n

private def powerCoord (x : P) (n : ℕ) : P :=
  let r := red x.t
  ⟨n * x.b, n * x.d + moment 1 n * r * x.b,
    n * x.e + 2 * moment 1 n * r * x.d + moment 2 n * r ^ 2 * x.b,
    n * x.t + central (3 * moment 1 n * r * x.e + 3 * moment 2 n * r ^ 2 * x.d +
      moment 3 n * r ^ 3 * x.b)⟩

private theorem power_coord (x : P) (n : ℕ) : x ^ n = powerCoord x n := by
  induction n with
  | zero => ext <;> simp [powerCoord, moment] <;> rfl
  | succ n ih =>
    rw [pow_succ', ih]
    change product x (powerCoord x n) = powerCoord x (n + 1)
    have hr : red (powerCoord x n).t = n * red x.t := by simp [powerCoord]
    ext
    · dsimp [product, powerCoord]; push_cast; ring
    · change x.d + red (powerCoord x n).t * x.b + _ = _
      rw [hr]; dsimp [powerCoord, moment]; push_cast; ring
    · change x.e + 2 * red (powerCoord x n).t * x.d + red (powerCoord x n).t ^ 2 * x.b + _ = _
      rw [hr]; dsimp [powerCoord, moment]; push_cast; ring
    · change x.t + (powerCoord x n).t + central (bump (red (powerCoord x n).t) x) = _
      rw [hr]; dsimp [powerCoord, bump, moment]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (n * x.t) x.t, ← add_assoc,
        add_assoc (x.t + n * x.t), ← map_add]
      rw [add_right_inj]
      apply congrArg central
      ring

private theorem long_times_eleven (t : R) : 11 * t = central (red t) := by
  revert t; decide +kernel

/-- The eleventh power of a tuple is the central element indexed by the reduction of its long
coordinate. -/
theorem eleventh_power (x : P) : x ^ 11 = zP (red x.t) := by
  rw [power_coord]
  have h₁ : moment 1 11 = 0 := by decide
  have h₂ : moment 2 11 = 0 := by decide
  have h₃ : moment 3 11 = 0 := by decide
  ext <;> simp [powerCoord, h₁, h₂, h₃, show (11 : F) = 0 by decide, zP, long_times_eleven]

end HeinekenWitness
