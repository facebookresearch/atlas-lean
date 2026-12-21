/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Rat.Defs
import MathlibExt.NumberTheory.Rat.PoonenIntegralitySets

/-!
# Poonen's seventeen-witness definition of the integers in the rationals

Theorem 3.1 of B. Poonen, *Characterizing integers among rational numbers with a
universal-existential formula*, Amer. J. Math. **131** (2009), 675–682.
-/

set_option autoImplicit false

public section

namespace Rat

-- Over ℚ the four nonnegative summands must vanish separately. The third one forces the
-- rational witness n to be one of the 2310 allowed shifts without changing its quantifier.
private theorem poonenBracket_eq_zero_iff (u v n w : ℚ) :
    u ^ 2 + v ^ 2 + (∏ k ∈ Finset.range 2310, (n - (k : ℚ)) ^ 2) + w ^ 2 = 0 ↔
      u = 0 ∧ v = 0 ∧ (∃ k ∈ Finset.range 2310, n = (k : ℚ)) ∧ w = 0 := by
  have hp : 0 ≤ ∏ k ∈ Finset.range 2310, (n - (k : ℚ)) ^ 2 :=
    Finset.prod_nonneg fun k _ => sq_nonneg _
  have huv := add_nonneg (sq_nonneg u) (sq_nonneg v)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg huv hp) (sq_nonneg w),
    add_eq_zero_iff_of_nonneg huv hp, add_eq_zero_iff_of_nonneg (sq_nonneg u) (sq_nonneg v),
    Finset.prod_eq_zero_iff]
  simp only [pow_eq_zero_iff two_ne_zero, sub_eq_zero, and_assoc]

-- The two norm-one equations supply traces in S_{a,b}; their sum, with the bounded shift,
-- is precisely the defining representation of a member of T_{a,b}.
private theorem mem_integralitySet_iff_nine_witnesses (a b t : ℚ) :
    t ∈ integralitySet a b ↔ ∃ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ n : ℚ,
      (x₁ ^ 2 - a * x₂ ^ 2 - b * x₃ ^ 2 + a * b * x₄ ^ 2 - 1) ^ 2 +
        (y₁ ^ 2 - a * y₂ ^ 2 - b * y₃ ^ 2 + a * b * y₄ ^ 2 - 1) ^ 2 +
        (∏ k ∈ Finset.range 2310, (n - (k : ℚ)) ^ 2) + (2 * x₁ + 2 * y₁ + n - t) ^ 2 = 0 := by
  simp only [poonenBracket_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨_, ⟨x₁, x₂, x₃, x₄, hx, rfl⟩, _, ⟨y₁, y₂, y₃, y₄, hy, rfl⟩, k, hk, rfl⟩
    exact ⟨x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄, k, hx, hy, ⟨k, hk, rfl⟩, rfl⟩
  · rintro ⟨x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄, _, hx, hy, ⟨k, hk, rfl⟩, ht⟩
    exact ⟨_, ⟨x₁, x₂, x₃, x₄, hx, rfl⟩, _, ⟨y₁, y₂, y₃, y₄, hy, rfl⟩, k, hk, ht.symm⟩

/-- **Poonen's seventeen-witness definition of `ℤ` in `ℚ`.** A rational `t` is an integer
exactly when, for all rationals `a, b`, the displayed polynomial equation has a rational solution
in `a₁, …, a₄, b₁, …, b₄, x₁, …, x₄, y₁, …, y₄, n`. The two four-square factors account for
nonpositive parameters. For positive parameters the bracket expresses that `t` is a sum of two
traces of norm-one quaternions and a shift in `{0, …, 2309}`.

Source: B. Poonen, [*Characterizing integers among rational numbers with a universal-existential
formula*](https://math.mit.edu/~poonen/papers/ae.pdf), Theorem 3.1, p. 4. -/
theorem mem_range_intCast_iff_forall_two_exists_seventeen_poonen (t : ℚ) :
    t ∈ Set.range ((↑) : ℤ → ℚ) ↔
      ∀ a b : ℚ, ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ n : ℚ,
        (a + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) * (b + b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2) *
          ((x₁ ^ 2 - a * x₂ ^ 2 - b * x₃ ^ 2 + a * b * x₄ ^ 2 - 1) ^ 2 +
            (y₁ ^ 2 - a * y₂ ^ 2 - b * y₃ ^ 2 + a * b * y₄ ^ 2 - 1) ^ 2 +
            (∏ k ∈ Finset.range 2310, (n - (k : ℚ)) ^ 2) + (2 * x₁ + 2 * y₁ + n - t) ^ 2) = 0 := by
  rw [← iInter_integralitySet_eq_range_intCast]
  simp only [Set.mem_iInter]
  constructor
  · intro h a b
    by_cases ha : a ≤ 0
    · obtain ⟨a₁, a₂, a₃, a₄, h₀⟩ := (exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff a).2 ha
      exact ⟨a₁, a₂, a₃, a₄, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, by rw [h₀, zero_mul, zero_mul]⟩
    by_cases hb : b ≤ 0
    · obtain ⟨b₁, b₂, b₃, b₄, h₀⟩ := (exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff b).2 hb
      exact ⟨0, 0, 0, 0, b₁, b₂, b₃, b₄, 0, 0, 0, 0, 0, 0, 0, 0, 0, by rw [h₀, mul_zero, zero_mul]⟩
    obtain ⟨x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄, n, h₀⟩ :=
      (mem_integralitySet_iff_nine_witnesses a b t).1 (h a (lt_of_not_ge ha) b (lt_of_not_ge hb))
    exact ⟨0, 0, 0, 0, 0, 0, 0, 0, x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄, n, by rw [h₀, mul_zero]⟩
  · intro h a ha b hb
    obtain ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄, n, h₀⟩ := h a b
    have hA : 0 < a + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 := by positivity
    have hB : 0 < b + b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2 := by positivity
    exact (mem_integralitySet_iff_nine_witnesses a b t).2
      ⟨x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄, n, (mul_eq_zero.mp h₀).resolve_left (mul_pos hA hB).ne'⟩

end Rat
