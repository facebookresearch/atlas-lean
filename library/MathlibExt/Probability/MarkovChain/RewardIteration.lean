/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# A lower certificate for accumulated rewards
-/

@[expose] public section

namespace ProbabilityTheory

/-- Let `r` be a real reward on a state space, and `K` a monotone continuation operator on
real functions that commutes with multiplication by nonnegative scalars. If `0 ≤ d ≤ 1`,
`w ≤ r + K w`, and `(1 - d) w ≤ r` pointwise, then `n` iterations of `v ↦ r + K v`
from zero dominate `(1 - dⁿ) w` pointwise for every natural `n`, including zero.

Sources: derived here by induction on the number of steps. -/
theorem one_sub_pow_mul_le_reward_iterate {S : Type*} (K : (S → ℝ) → S → ℝ)
    (hmono : Monotone K) (hscale : ∀ (c : ℝ), 0 ≤ c → ∀ v s,
      K (fun j => c * v j) s = c * K v s) (r w : S → ℝ) {d : ℝ}
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (hw : ∀ s, w s ≤ r s + K w s)
    (hr : ∀ s, (1 - d) * w s ≤ r s) (n : ℕ) (s : S) :
    (1 - d ^ n) * w s ≤ (fun (v : S → ℝ) j => r j + K v j)^[n] (fun _ => 0) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have h₀ := pow_nonneg hd₀ n
    have h₁ : 0 ≤ 1 - d ^ n := sub_nonneg.mpr (pow_le_one₀ hd₀ hd₁)
    rw [Function.iterate_succ_apply']
    calc
      (1 - d ^ (n + 1)) * w s =
          (1 - d ^ n) * w s + d ^ n * ((1 - d) * w s) := by ring
      _ ≤ (1 - d ^ n) * (r s + K w s) + d ^ n * r s :=
        add_le_add (mul_le_mul_of_nonneg_left (hw s) h₁) (mul_le_mul_of_nonneg_left (hr s) h₀)
      _ = r s + K (fun j => (1 - d ^ n) * w j) s := by rw [hscale _ h₁]; ring
      _ ≤ _ := add_le_add le_rfl (hmono (fun j => ih j) s)

end ProbabilityTheory
