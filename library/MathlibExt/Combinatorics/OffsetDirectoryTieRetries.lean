/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-bucket choices with offset-dependent ties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan describes assigning keys to buckets. The two-bucket offset
and tie-retry observations and their inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OffsetDirectoryTieRetries

/-- **Loss in first-bucket preference on advancing the integer offset.** Each cost-gap
level has mass $h_i$ and chooses the first address on a tie with probability $p_i$.
At the minimum offset the left boundary has no mass. At each subsequent offset the
loss combines the first-address part of the previous tie and the second-address part
of the new tie.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan describes assigning keys to directory addresses. This
offset-based competition between two addresses is defined here. -/
def loss (h p : ℕ → ℝ) : ℕ → ℝ
  | 0 => h 0*(1-p 0)
  | i+1 => h i*p i+h (i+1)*(1-p (i+1))

/-- **Tie retries resolve each occupied offset in order.** Suppose the two mass tables
are nonnegative and all tie-choice probabilities are interior. Through every offset
below a given bound, observe both the preference loss and the weighted retry mass
$h_i p_i(1-p_i)$, the first-then-second probability for a normalised mass table
with independent tie choices. These data agree
exactly when the masses agree at every measured level and the tie probabilities agree
at all occupied measured levels. A bias at an empty level need not be specified.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan motivates directory lookup with hashing. The retry
calibration for a two-address cost experiment is proved here. -/
theorem identify (h p H P : ℕ → ℝ) (n : ℕ) (nn : ∀ i, 0 ≤ h i)
    (ip : ∀ i, p i ∈ Set.Ioo 0 1) (iP : ∀ i, P i ∈ Set.Ioo 0 1) :
    (∀ i<n, loss h p i=loss H P i ∧ h i*p i*(1-p i)=H i*P i*(1-P i)) ↔
      ∀ i<n, h i=H i ∧ (0<h i → p i=P i) := by
  have localFit i (y : h i*(1-p i)=H i*(1-P i))
      (z : h i*p i*(1-p i)=H i*P i*(1-P i)) : h i=H i ∧ (0<h i → p i=P i) := by
    by_cases absent : h i=0
    · rw [absent,zero_mul] at y
      have e := (mul_eq_zero.mp y.symm).resolve_right (sub_pos.mpr (iP i).2).ne'
      exact ⟨absent.trans e.symm,by intro bad; linarith⟩
    · have pos := lt_of_le_of_ne (nn i) (Ne.symm absent)
      have eq : p i=P i := by
        apply mul_right_cancel₀ (mul_pos pos (sub_pos.mpr (ip i).2)).ne'
        linear_combination z-P i*y
      rw [eq] at y; exact ⟨mul_right_cancel₀ (sub_pos.mpr (iP i).2).ne' y,fun _ ↦ eq⟩
  have joint i (fit : h i=H i ∧ (0<h i → p i=P i)) : h i*p i=H i*P i := by
    by_cases pos : 0<h i
    · rw [fit.1,fit.2 pos]
    · have z : H i=0 := by linarith [nn i,fit.1]
      rw [fit.1,z,zero_mul,zero_mul]
  constructor
  · intro obs i hi; induction i with
    | zero => exact localFit 0 (obs 0 hi).1 (obs 0 hi).2
    | succ i ih =>
      obtain ⟨x,z⟩ := obs (i+1) hi; dsimp only [loss] at x
      exact localFit _ (add_left_cancel ((joint i (ih (by omega))) ▸ x)) z
  · intro fit i hi; have y := joint i (fit i hi); have hH := (fit i hi).1
    have new : h i*(1-p i)=H i*(1-P i) := by linear_combination hH-y
    constructor
    · cases i with
      | zero => exact new
      | succ i => dsimp only [loss]; rw [joint i (fit i (by omega)),new]
    · by_cases pos : 0<h i
      · rw [hH,(fit i hi).2 pos]
      · have z : H i=0 := by linarith [nn i,hH]
        rw [hH,z]; ring

end MathlibExt.Combinatorics.OffsetDirectoryTieRetries
