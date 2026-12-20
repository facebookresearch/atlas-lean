/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Singular three-by-three matrices with unit-modulus entries

After multiplying rows and columns by phases, the first row and first column are constant
one. The determinant and its conjugate then constrain the four remaining entries.
-/

public section

open scoped ComplexConjugate

namespace Matrix

private lemma normalized_cases {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (h : (a - 1) * (d - 1) = (b - 1) * (c - 1)) :
    (a = 1 ∧ b = 1) ∨ (c = 1 ∧ d = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ d = 1) ∨
      (a = c ∧ b = d) ∨ (a = b ∧ c = d) := by
  by_cases hzero : (a - 1) * (d - 1) = 0
  · have hzero' := h.symm.trans hzero
    simp only [mul_eq_zero, sub_eq_zero] at hzero hzero'
    rcases hzero with h₁ | h₁ <;> rcases hzero' with h₂ | h₂ <;> tauto
  have nz {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by intro e; simp [e] at hz
  have star_sub {z : ℂ} (hz : ‖z‖ = 1) : conj (z - 1) = -(z - 1) / z := by
    apply (eq_div_iff (nz hz)).mpr
    rw [map_sub, map_one, sub_mul, mul_comm (conj z) z, Complex.mul_conj', hz]
    norm_num
  have ec := congrArg (starRingEnd ℂ) h
  simp only [map_mul, star_sub ha, star_sub hb, star_sub hc, star_sub hd, div_mul_div_comm,
    neg_mul_neg] at ec
  have ep := (div_eq_div_iff (mul_ne_zero (nz ha) (nz hd)) (mul_ne_zero (nz hb) (nz hc))).mp ec
  rw [← h] at ep
  have prod := (mul_left_cancel₀ hzero ep).symm
  have sum : a + d = b + c := by linear_combination prod - h
  have sq : (a - b) * (a - c) = 0 := by linear_combination a * sum - prod
  rcases mul_eq_zero.mp sq with h₁ | h₁
  · have e := sub_eq_zero.mp h₁
    have hcd : c = d := by linear_combination e - sum
    tauto
  · have e := sub_eq_zero.mp h₁
    have hbd : b = d := by linear_combination e - sum
    tauto

private lemma normalized_repeats (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.det = 0)
    (hunit : ∀ i j, ‖T i j‖ = 1) (hr : ∀ j, T 0 j = 1) (hc : ∀ i, T i 0 = 1) :
    (∃ i j : Fin 3, i ≠ j ∧ ∀ k, T i k = T j k) ∨
      ∃ i j : Fin 3, i ≠ j ∧ ∀ k, T k i = T k j := by
  rw [det_fin_three] at hT
  simp only [hr, hc, one_mul, mul_one] at hT
  have he : (T 1 1 - 1) * (T 2 2 - 1) = (T 1 2 - 1) * (T 2 1 - 1) := by linear_combination hT
  rcases normalized_cases (hunit 1 1) (hunit 1 2) (hunit 2 1) (hunit 2 2) he with
    ⟨a, b⟩ | ⟨c, d⟩ | ⟨a, c⟩ | ⟨b, d⟩ | ⟨a, b⟩ | ⟨a, c⟩
  · left; refine ⟨1, 0, by decide, ?_⟩; intro k; fin_cases k <;> simp [hr, hc, a, b]
  · left; refine ⟨2, 0, by decide, ?_⟩; intro k; fin_cases k <;> simp [hr, hc, c, d]
  · right; refine ⟨1, 0, by decide, ?_⟩; intro k; fin_cases k <;> simp [hr, hc, a, c]
  · right; refine ⟨2, 0, by decide, ?_⟩; intro k; fin_cases k <;> simp [hr, hc, b, d]
  · left; refine ⟨1, 2, by decide, ?_⟩; intro k; fin_cases k <;> simp [hc, a, b]
  · right; refine ⟨1, 2, by decide, ?_⟩; intro k; fin_cases k <;> simp [hr, a, c]

/-- **Singular three-by-three matrices with unit-modulus entries.**
A complex $3\times3$ matrix all of whose entries have modulus one has determinant zero
if and only if two distinct rows are proportional or two distinct columns are proportional.
In either case the proportionality factor can be taken to have modulus one.

Source: F. Szöllősi, *Complex Hadamard matrices of order 6: a four-parameter family*,
Journal of the London Mathematical Society 85 (2012), 616–632, §2, proof of Lemma 2.14,
pp. 8–9 of arXiv:1008.0632v1 (https://arxiv.org/pdf/1008.0632v1), for the dephased vanishing
minor of an order-six complex Hadamard matrix. The standalone equivalence is derived here. -/
theorem det_fin_three_eq_zero_iff_proportional_of_norm_one (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hm : ∀ i j, ‖M i j‖ = 1) :
    M.det = 0 ↔ (∃ i j : Fin 3, i ≠ j ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ k, M i k = z * M j k) ∨
      ∃ i j : Fin 3, i ≠ j ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ k, M k i = z * M k j := by
  constructor
  · intro h
    let r (i : Fin 3) := M 0 0 / M i 0
    let c (j : Fin 3) := (M 0 j)⁻¹
    let T := diagonal r * M * diagonal c
    have t (i j : Fin 3) : T i j = r i * M i j * c j := by simp [T, mul_diagonal, diagonal_mul]
    have nz (i j : Fin 3) : M i j ≠ 0 := by intro e; have hh := hm i j; simp [e] at hh
    have nr (i) : ‖r i‖ = 1 := by simp [r, hm]
    have nc (j) : ‖c j‖ = 1 := by simp [c, hm]
    have detT : T.det = 0 := by simp [T, det_mul, h]
    obtain ⟨i, j, hij, he⟩ | ⟨i, j, hij, he⟩ := normalized_repeats T detT
      (by intro i j; simp [t, nr, nc, hm])
      (by intro j; rw [t]; simp [r, c, nz]) (by intro i; rw [t]; simp [r, c, nz])
    · left; refine ⟨i, j, hij, r j / r i, by simp [nr], ?_⟩
      intro k
      have h₁ := he k; rw [t, t] at h₁
      have h₂ := mul_right_cancel₀ (inv_ne_zero (nz 0 k)) h₁
      have h₃ : r i ≠ 0 := div_ne_zero (nz 0 0) (nz i 0)
      field_simp [h₃]; linear_combination h₂
    · right; refine ⟨i, j, hij, c j / c i, by simp [nc], ?_⟩
      intro k
      have h₁ := he k; rw [t, t, mul_assoc, mul_assoc] at h₁
      have h₂ := mul_left_cancel₀ (div_ne_zero (nz 0 0) (nz k 0)) h₁
      have h₃ : c i ≠ 0 := inv_ne_zero (nz 0 i)
      field_simp [h₃]; linear_combination h₂
  · rintro (⟨i, j, hij, z, _, he⟩ | ⟨i, j, hij, z, _, he⟩)
    · have hr : M i = z • M j := funext he
      rw [← updateRow_eq_self M i, hr, det_updateRow_smul, det_updateRow_eq_zero hij.symm, mul_zero]
    · have hc : (fun k ↦ M k i) = z • (fun k ↦ M k j) := funext he
      rw [← updateCol_eq_self M i, hc, det_updateCol_smul, det_updateCol_eq_zero hij.symm, mul_zero]

end Matrix
