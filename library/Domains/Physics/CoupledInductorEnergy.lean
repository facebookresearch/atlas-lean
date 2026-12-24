/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magnetic energy of two coupled circuits bounds their mutual inductance

Two circuits with self-inductances `L₁`, `L₂`, mutual inductance `M` and currents `I₁`, `I₂` store
the energy `U I₁ I₂ = L₁ I₁² / 2 + L₂ I₂² / 2 + M I₁ I₂`. This quadratic form is positive for every
nonzero pair of currents exactly when `L₁ > 0` and `M² < L₁ L₂`, and nonnegative for all currents
exactly when `L₁ ≥ 0`, `L₂ ≥ 0` and `M² ≤ L₁ L₂`; in the positive case the coupling coefficient
`M / √(L₁ L₂)` lies strictly between `-1` and `1`.

## Main results

* `WantedExt.Physics.coupledInductors_energy`: the two characterizations, the completed square for
  `L₁ ≠ 0` and the bound on the coupling coefficient.

## Implementation notes

The necessity of the conditions on `M` comes from the energy along the line `I₂ = 1`, a quadratic
polynomial in `I₁` with discriminant `M² - L₁ L₂` (`discrim_lt_zero`, `discrim_le_zero`). Their
sufficiency comes from the identity `2 L₁ U = (L₁ I₁ + M I₂)² + (L₁ L₂ - M²) I₂²`.
-/

@[expose] public section

namespace WantedExt.Physics

open Real

/-- Let `L₁ L₂ M : ℝ` and `U I₁ I₂ = (1 / 2) * L₁ * I₁ ^ 2 + (1 / 2) * L₂ * I₂ ^ 2 + M * I₁ * I₂`,
the energy of two coupled circuits with self-inductances `L₁, L₂`, mutual inductance `M` and
currents `I₁, I₂`. Then:

1. `U I₁ I₂ > 0` for all `(I₁, I₂) ≠ (0, 0)` if and only if `L₁ > 0` and `L₁ * L₂ > M ^ 2`, and then
   also `L₂ > 0`;
2. for `L₁ ≠ 0`,
   `U I₁ I₂ = (1 / 2) * L₁ * (I₁ + M / L₁ * I₂) ^ 2 + (1 / 2) * (L₂ - M ^ 2 / L₁) * I₂ ^ 2`;
3. in the case of item 1, `|M| < √(L₁ * L₂)`, and `M = k * √(L₁ * L₂)` with `-1 < k < 1`;
4. `U I₁ I₂ ≥ 0` for all currents if and only if `L₁ ≥ 0`, `L₂ ≥ 0` and `L₁ * L₂ ≥ M ^ 2`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 17-6, Eq. (17.30), and Section 17-8, Eqs. (17.37)–(17.43) and
(17.48). -/
public theorem coupledInductors_energy (L₁ L₂ M : ℝ) :
    let U : ℝ → ℝ → ℝ := fun I₁ I₂ => 1 / 2 * L₁ * I₁ ^ 2 + 1 / 2 * L₂ * I₂ ^ 2 + M * I₁ * I₂
    ((∀ I₁ I₂ : ℝ, (I₁, I₂) ≠ (0, 0) → 0 < U I₁ I₂) ↔ 0 < L₁ ∧ M ^ 2 < L₁ * L₂) ∧
    (0 < L₁ ∧ M ^ 2 < L₁ * L₂ → 0 < L₂) ∧
    (L₁ ≠ 0 → ∀ I₁ I₂ : ℝ,
      U I₁ I₂ = 1 / 2 * L₁ * (I₁ + M / L₁ * I₂) ^ 2 + 1 / 2 * (L₂ - M ^ 2 / L₁) * I₂ ^ 2) ∧
    (0 < L₁ ∧ M ^ 2 < L₁ * L₂ →
      |M| < √(L₁ * L₂) ∧ ∃ k : ℝ, -1 < k ∧ k < 1 ∧ M = k * √(L₁ * L₂)) ∧
    ((∀ I₁ I₂ : ℝ, 0 ≤ U I₁ I₂) ↔ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ M ^ 2 ≤ L₁ * L₂) := by
  intro U
  -- Twice `L₁` times the energy, completed to a square.
  have hsq (I₁ I₂ : ℝ) :
      2 * L₁ * U I₁ I₂ = (L₁ * I₁ + M * I₂) ^ 2 + (L₁ * L₂ - M ^ 2) * I₂ ^ 2 := by
    simp only [U]
    ring
  -- Along the line `I₂ = 1`, the energy is a quadratic polynomial in `I₁` whose discriminant is
  -- `M ^ 2 - L₁ * L₂`.
  have hline (x : ℝ) : U x 1 = 1 / 2 * L₁ * (x * x) + M * x + 1 / 2 * L₂ := by
    simp only [U]
    ring
  have hdisc : discrim (1 / 2 * L₁) M (1 / 2 * L₂) = M ^ 2 - L₁ * L₂ := by
    rw [discrim]
    ring
  have hL₂ : 0 < L₁ ∧ M ^ 2 < L₁ * L₂ → 0 < L₂ := fun ⟨h₁, h⟩ =>
    pos_of_mul_pos_right ((sq_nonneg M).trans_lt h) h₁.le
  refine ⟨⟨fun h => ?_, fun ⟨h₁, h⟩ I₁ I₂ hI => ?_⟩, hL₂, fun h₁ I₁ I₂ => ?_, fun ⟨h₁, h⟩ => ?_,
    fun h => ?_, fun ⟨h₁, h₂, h⟩ I₁ I₂ => ?_⟩
  · have h₁ : 0 < L₁ := by
      have h10 := h 1 0 (by simp)
      simp only [U] at h10
      linarith
    refine ⟨h₁, ?_⟩
    have hneg := discrim_lt_zero (by positivity : 1 / 2 * L₁ ≠ 0)
      fun x => hline x ▸ h x 1 (by simp)
    linarith
  · rcases eq_or_ne I₂ 0 with rfl | hI₂
    · have hI₁ : I₁ ≠ 0 := fun h0 => hI (by rw [h0])
      have : 0 < I₁ ^ 2 := by positivity
      simp only [U]
      nlinarith
    · have hpos : 0 < 2 * L₁ * U I₁ I₂ := by
        rw [hsq]
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (sub_pos.mpr h) (by positivity))
      exact pos_of_mul_pos_right hpos (by positivity)
  · simp only [U]
    field_simp
    ring
  · have hs : 0 < √(L₁ * L₂) := Real.sqrt_pos.mpr ((sq_nonneg M).trans_lt h)
    have habs : |M| < √(L₁ * L₂) := by
      rw [Real.lt_sqrt (abs_nonneg M), sq_abs]
      exact h
    refine ⟨habs, M / √(L₁ * L₂), ?_, ?_, (div_mul_cancel₀ M hs.ne').symm⟩
    · rw [lt_div_iff₀ hs]
      linarith [(abs_lt.mp habs).1]
    · rw [div_lt_one hs]
      exact (le_abs_self M).trans_lt habs
  · have h10 := h 1 0
    have h01 := h 0 1
    simp only [U] at h10 h01
    have hnonneg := discrim_le_zero fun x => hline x ▸ h x 1
    refine ⟨by linarith, by linarith, by linarith⟩
  · rcases h₁.eq_or_lt with h0 | h₁
    · subst h0
      have hM : M = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg M])
      simp only [U, hM, mul_zero, zero_mul, zero_add, add_zero]
      positivity
    · have hnonneg : 0 ≤ 2 * L₁ * U I₁ I₂ := by
        rw [hsq]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hnonneg (by positivity)

end WantedExt.Physics
