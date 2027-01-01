/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Flag
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Minimal
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Length

/-!
# Supersolubility of the concrete witness
-/

@[expose] public section

namespace HeinekenWitness

/-- The depth increases by at most one at each of the six steps of the coordinate flag. -/
theorem depth_gap (i : ℕ) (hi : i < 6) : depth (flag (i + 1)) ≤ depth (flag i) + 1 := by
  have h₀ := depth_lt (flag_lt 0 (by decide))
  have h₁ := depth_lt (flag_lt 1 (by decide))
  have h₂ := depth_lt (flag_lt 2 (by decide))
  have h₃ := depth_lt (flag_lt 3 (by decide))
  have h₄ := depth_lt (flag_lt 4 (by decide))
  have h₅ := depth_lt (flag_lt 5 (by decide))
  have hbot : depth (flag 0) = 0 := by simp [flag_zero, depth]
  have htop : depth (flag 6) = 6 := by
    rw [flag_six, depth, Subgroup.card_top, card_H, ArithmeticFunction.cardFactors_mul (by decide)
      (by decide), ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 5),
      ArithmeticFunction.cardFactors_apply_prime_pow (by decide : Nat.Prime 11)]
  interval_cases i <;> simp only [Nat.reduceAdd] at * <;> omega

/-- The coordinate flag of `H` is a normal series with cyclic factors. -/
theorem supersoluble_H : ∃ (k : ℕ) (s : ℕ → Subgroup H), s 0 = ⊥ ∧ s k = ⊤ ∧
    ∀ i < k, s i ≤ s (i + 1) ∧ (s i).Normal ∧
      ∃ x ∈ s (i + 1), s (i + 1) = Subgroup.closure {x} ⊔ s i :=
  ⟨6, flag, flag_zero, flag_six, fun i hi =>
    ⟨flag_le i, flag_normal i, cyclic_step (flag_lt i hi) (depth_gap i hi)⟩⟩

end HeinekenWitness
