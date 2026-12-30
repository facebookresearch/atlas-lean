/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.GroupTheory.FreeGroup.Automorphism.RadialBasis

/-!
# Tests for the basis of [F₂, F₂] permuted up to conjugacy by the square of an automorphism

The identity does not satisfy the hypothesis. The automorphism that sends `a` to `a * b` and `b` to
`a` does, since the golden ratio is an eigenvalue of its action on the abelianization.
-/

open FreeGroup (of lift)
open Real
open scoped goldenRatio

namespace MathlibExtTest.GroupTheory.FreeGroup.Automorphism.RadialBasis

private abbrev F := FreeGroup (Fin 2)

-- The identity fixes the class of `a`, which is not trivial in the abelianization.
example : ¬ ∀ m : ℕ, 0 < m → ∀ w, w⁻¹ * ((1 : MulAut F) ^ m) w ∈ commutator F →
    w ∈ commutator F := by
  intro h
  have h1 := h 1 one_pos (of 0) (by simp)
  let χ : F →* Multiplicative ℤ := lift fun _ => .ofAdd 1
  have h2 : χ (of 0) = 1 := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker χ h1)
  rw [FreeGroup.lift_apply_of] at h2
  exact one_ne_zero (ofAdd_eq_one.mp h2)

/- The automorphism that sends `a` to `a * b` and `b` to `a`. -/
private def fib : MulAut F := MonoidHom.toMulEquiv
  (lift ![of 0 * of 1, of 0]) (lift ![of 1, (of 1)⁻¹ * of 0])
  (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
  (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)

/- A linear form that `fib` multiplies by the golden ratio, as a homomorphism to `ℝ`. -/
private noncomputable def χ : F →* Multiplicative ℝ := lift ![.ofAdd φ, .ofAdd 1]

private theorem χ_fib (m : ℕ) (w : F) : (χ ((fib ^ m) w)).toAdd = φ ^ m * (χ w).toAdd := by
  have h (w : F) : (χ (fib w)).toAdd = φ * (χ w).toAdd := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i => fin_cases i <;> simp [χ, fib, ← sq, goldenRatio_sq]
    | inv_of i ih => rw [map_inv fib, map_inv χ, map_inv χ, toAdd_inv, toAdd_inv, ih, mul_neg]
    | mul x y hx hy => rw [map_mul fib, map_mul χ, map_mul χ, toAdd_mul, toAdd_mul, hx, hy, mul_add]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', MulAut.mul_apply, h, ih, pow_succ', mul_assoc]

private theorem fib_aperiodic (m : ℕ) (hm : 0 < m) (w : F)
    (h : w⁻¹ * (fib ^ m) w ∈ commutator F) : w ∈ commutator F := by
  have h1 : (χ w).toAdd = 0 := by
    have h2 := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker χ h)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    have h3 := χ_fib m w
    rw [← h2] at h3
    exact (mul_eq_zero.mp (show (φ ^ m - 1) * (χ w).toAdd = 0 by linarith)).resolve_left
      (sub_pos.mpr (one_lt_pow₀ one_lt_goldenRatio hm.ne')).ne'
  obtain ⟨p, q, hw⟩ : ∃ p q : ℤ, Group.Abelianization.of w =
      Group.Abelianization.of (of 0) ^ p * Group.Abelianization.of (of 1) ^ q := by
    clear h h1
    induction w using FreeGroup.induction_on with
    | one => exact ⟨0, 0, by simp⟩
    | of i => fin_cases i; exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
    | inv_of i ih =>
      obtain ⟨p, q, h⟩ := ih
      exact ⟨-p, -q, by rw [map_inv, h, mul_inv, zpow_neg, zpow_neg]⟩
    | mul x y hx hy =>
      obtain ⟨p, q, h⟩ := hx
      obtain ⟨p', q', h'⟩ := hy
      exact ⟨p + p', q + q', by rw [map_mul, h, h', zpow_add, zpow_add, mul_mul_mul_comm]⟩
  have h4 : p * φ + q = 0 := by
    have h5 := congrArg (fun v => (Group.Abelianization.lift χ v).toAdd) hw
    rw [Group.Abelianization.lift_apply_of, h1] at h5
    simpa [χ] using h5.symm
  have hp : p = 0 := by
    by_contra hp
    exact (goldenRatio_irrational.intCast_mul hp).ne_int (-q) (by push_cast; linarith)
  have hq : q = 0 := by simpa [hp] using h4
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, hw, hp, hq, zpow_zero, zpow_zero,
    mul_one]

-- The commutator subgroup has a free basis that the square of `fib` maps into itself, up to
-- conjugation by one element.
example : ∃ (j : FreeGroup (Group.Abelianization F) →* F) (x : F)
    (τ : Group.Abelianization F → Group.Abelianization F),
    Function.Injective j ∧ j.range = commutator F ∧
      ∀ v, fib (fib (j (of v))) = x * j (of (τ v)) * x⁻¹ := by
  obtain ⟨j, t, x, hj, hr, -, -, h⟩ :=
    FreeGroup.exists_basis_commutator_permuted_by_sq fib fib_aperiodic
  exact ⟨j, j x, _, hj, hr, fun v => by rw [h, map_mul, map_mul, map_inv]; rfl⟩

end MathlibExtTest.GroupTheory.FreeGroup.Automorphism.RadialBasis
