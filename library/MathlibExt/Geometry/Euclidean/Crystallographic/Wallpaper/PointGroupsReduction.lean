/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Generators

/-!
# Reduced binary quadratic forms and their integral automorphisms

This file contains the integer-matrix part of the classification of the finite subgroups of
`GL₂(ℤ)`. A symmetric integer matrix `F = !![a, b; b, c]` is *reduced*
(`MathlibExt.Geometry.Wallpaper.IsReducedForm`) when `0 < a`, `0 ≤ -2 b ≤ a` and `a ≤ c`.

* `exists_isReducedForm`: every positive definite integer `2 × 2` matrix `F` has a reduced
  congruent matrix `Mᵀ F M` with `M ∈ GL₂(ℤ)` (Lagrange–Gauss reduction).
* `mem_elements_of_isReducedForm`: an element of `GL₂(ℤ)` preserving a reduced form lies in the
  explicit hexagonal holohedry `PointGroupClass.d6.elements` when `2 b = -a`, and in the square
  holohedry `PointGroupClass.d4.elements` otherwise.
-/

@[expose] public section

open Matrix

namespace MathlibExt.Geometry.Wallpaper

/-- The congruence `Mᵀ F M` of a symmetric `2 × 2` matrix, entry by entry. -/
private theorem transpose_mul_mul_fin_two (a b c p q r s : ℤ) :
    (!![p, r; q, s])ᵀ * !![a, b; b, c] * !![p, r; q, s] =
      !![a * p * p + 2 * b * p * q + c * q * q, a * p * r + b * (p * s + q * r) + c * q * s;
        a * p * r + b * (p * s + q * r) + c * q * s, a * r * r + 2 * b * r * s + c * s * s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The shear `!![1, k; 0, 1]` as an element of `GL₂(ℤ)`. -/
private def shearGL (k : ℤ) : GL (Fin 2) ℤ :=
  ⟨!![1, k; 0, 1], !![1, -k; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- Congruence by an element of `GL₂(ℤ)` preserves positive definiteness. -/
private theorem posDef_transpose_mul_mul_units {F : Matrix (Fin 2) (Fin 2) ℤ} (hF : F.PosDef)
    (M : GL (Fin 2) ℤ) : ((M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * F * M).PosDef := by
  have hinj : Function.Injective (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec := fun x y h => by
    have := congrArg (((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] using this
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF.conjTranspose_mul_mul_same hinj

/-- **Reduced integer binary quadratic form.** An integer $2 \times 2$ matrix $F$ is reduced if it
is symmetric, $F = \begin{pmatrix} a & b \\ b & c \end{pmatrix}$, with $0 < a$, $0 \le -2b \le a$
and $a \le c$; in particular $b \le 0$. -/
def IsReducedForm (F : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  F 1 0 = F 0 1 ∧ 0 < F 0 0 ∧ 0 ≤ -2 * F 0 1 ∧ -2 * F 0 1 ≤ F 0 0 ∧ F 0 0 ≤ F 1 1

/-- Congruence by a product is congruence by each factor in turn. -/
private theorem transpose_mul_mul_units_mul (M N : GL (Fin 2) ℤ) (F : Matrix (Fin 2) (Fin 2) ℤ) :
    ((M * N : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * F *
        ((M * N : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (N : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * ((M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * F * M) * N := by
  simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]

/-- Lagrange–Gauss reduction, by strong induction on the top-left entry: a shear brings the
off-diagonal entry `b` into `-a < 2 b ≤ a`; if the new bottom-right entry is smaller than `a`, a
swap lowers the top-left entry, and otherwise a sign change makes `b ≤ 0`. -/
private theorem exists_isReducedForm_aux (n : ℕ) :
    ∀ F : Matrix (Fin 2) (Fin 2) ℤ, F.PosDef → (F 0 0).toNat = n →
      ∃ M : GL (Fin 2) ℤ, IsReducedForm ((M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * F * M) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hF hn
  have ha : 0 < F 0 0 := hF.diag_pos
  have hFe : F = !![F 0 0, F 0 1; F 0 1, F 1 1] := by
    have h := hF.1.apply 0 1
    simp only [star_trivial] at h
    conv_lhs => rw [eta_fin_two F, h]
  set a := F 0 0
  set b := F 0 1
  set c := F 1 1
  set k : ℤ := if 2 * (b % a) ≤ a then -(b / a) else -(b / a) - 1 with hk_def
  have hk : -a < 2 * (b + k * a) ∧ 2 * (b + k * a) ≤ a := by
    have h1 := Int.emod_def b a
    have h2 := Int.emod_nonneg b ha.ne'
    have h3 := Int.emod_lt_of_pos b ha
    split_ifs at hk_def with h <;> rw [hk_def] <;> constructor <;> linarith
  have hF1 : (shearGL k : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * F * shearGL k =
      !![a, b + k * a; b + k * a, a * k * k + 2 * b * k + c] := by
    rw [hFe]
    simp only [shearGL]
    rw [transpose_mul_mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hP1 := posDef_transpose_mul_mul_units hF (shearGL k)
  rw [hF1] at hP1
  by_cases hc : a * k * k + 2 * b * k + c < a
  · set F2 := (GL2.sw : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
      !![a, b + k * a; b + k * a, a * k * k + 2 * b * k + c] * GL2.sw with hF2
    have hF2' : F2 = !![a * k * k + 2 * b * k + c, b + k * a; b + k * a, a] := by
      rw [hF2]
      simp only [GL2.val_sw]
      rw [transpose_mul_mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hP2 : F2.PosDef := posDef_transpose_mul_mul_units hP1 GL2.sw
    have hpos : 0 < F2 0 0 := hP2.diag_pos
    rw [hF2'] at hpos
    simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one] at hpos
    obtain ⟨M2, hM2⟩ := ih (F2 0 0).toNat (by
      rw [hF2']
      simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one]
      omega) F2 hP2 rfl
    refine ⟨shearGL k * GL2.sw * M2, ?_⟩
    rw [transpose_mul_mul_units_mul, transpose_mul_mul_units_mul, hF1]
    exact hM2
  · replace hc := not_lt.mp hc
    by_cases hb : b + k * a ≤ 0
    · refine ⟨shearGL k, ?_⟩
      rw [hF1]
      refine ⟨rfl, ?_⟩
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      omega
    · refine ⟨shearGL k * GL2.mx, ?_⟩
      rw [transpose_mul_mul_units_mul, hF1]
      simp only [GL2.val_mx]
      rw [transpose_mul_mul_fin_two]
      refine ⟨rfl, ?_⟩
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      omega

/-- **Lagrange–Gauss reduction of positive definite binary quadratic forms.** Let $F$ be a positive
definite integer $2 \times 2$ matrix: $F$ is symmetric and $x^{\top} F x > 0$ for every nonzero
$x \in \mathbb{Z}^2$. Then $M^{\top} F M$ is reduced for some $M \in \mathrm{GL}_2(\mathbb{Z})$,
where a symmetric integer matrix $\begin{pmatrix} a & b \\ b & c \end{pmatrix}$ is reduced if
$0 < a$, $0 \le -2b \le a$ and $a \le c$. -/
theorem exists_isReducedForm (F : Matrix (Fin 2) (Fin 2) ℤ) (hF : F.PosDef) :
    ∃ M : GL (Fin 2) ℤ, IsReducedForm ((M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * F * M) :=
  exists_isReducedForm_aux _ F hF rfl

/-- The columns `(p, q)` and `(r, s)` of a unimodular integer matrix preserving a reduced form
`!![a, b; b, c]` have entries in `{-1, 0, 1}`. -/
private theorem entries_bound_of_reduced {a b c p q r s : ℤ} (ha : 0 < a) (hb1 : 0 ≤ -2 * b)
    (hb2 : -2 * b ≤ a) (hac : a ≤ c) (hdet : p * s - r * q = 1 ∨ p * s - r * q = -1)
    (E1 : a * p * p + 2 * b * p * q + c * q * q = a)
    (E3 : a * r * r + 2 * b * r * s + c * s * s = c) :
    (-1 ≤ p ∧ p ≤ 1) ∧ (-1 ≤ q ∧ q ≤ 1) ∧ (-1 ≤ r ∧ r ≤ 1) ∧ (-1 ≤ s ∧ s ≤ 1) := by
  have hpq : p * p + q * q ≤ 2 := by
    have h1 : 0 ≤ (a + 2 * b) * (p * p + q * q) :=
      mul_nonneg (by omega) (add_nonneg (mul_self_nonneg p) (mul_self_nonneg q))
    have h2 : 0 ≤ (-2 * b) * ((p - q) * (p - q)) := mul_nonneg hb1 (mul_self_nonneg _)
    have h3 : 0 ≤ (c - a) * (q * q) := mul_nonneg (by omega) (mul_self_nonneg _)
    nlinarith
  have hs : s * s ≤ 1 := by
    have h1 : 0 ≤ (a * c - 4 * b * b) * (s * s) :=
      mul_nonneg (by nlinarith) (mul_self_nonneg _)
    have h2 := mul_self_nonneg (a * r + b * s)
    have hc : 0 < a * c := by nlinarith
    nlinarith
  have hp : -1 ≤ p ∧ p ≤ 1 := by constructor <;> nlinarith
  have hq : -1 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith
  have hs' : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith
  refine ⟨hp, hq, ?_, hs'⟩
  rcases (show s = -1 ∨ s = 0 ∨ s = 1 by omega) with rfl | rfl | rfl
  · have : r * (a * r - 2 * b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · constructor <;> nlinarith
  · rcases (show q = -1 ∨ q = 0 ∨ q = 1 by omega) with rfl | rfl | rfl <;> omega
  · have : r * (a * r + 2 * b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · constructor <;> nlinarith

/-- A unimodular integer matrix preserving a reduced form `!![a, b; b, c]` lies in the hexagonal
holohedry when `2 b = -a` and in the square holohedry otherwise. The proof runs through the `81`
matrices with entries in `{-1, 0, 1}`. -/
private theorem mem_elements_of_reduced {a b c p q r s : ℤ} (ha : 0 < a) (hb1 : 0 ≤ -2 * b)
    (hb2 : -2 * b ≤ a) (hac : a ≤ c) (hdet : p * s - r * q = 1 ∨ p * s - r * q = -1)
    (E1 : a * p * p + 2 * b * p * q + c * q * q = a)
    (E2 : a * p * r + b * (p * s + q * r) + c * q * s = b)
    (E3 : a * r * r + 2 * b * r * s + c * s * s = c) :
    (2 * b = -a → !![p, r; q, s] ∈ PointGroupClass.d6.elements) ∧
      (2 * b ≠ -a → !![p, r; q, s] ∈ PointGroupClass.d4.elements) := by
  obtain ⟨hp, hq, hr, hs⟩ := entries_bound_of_reduced ha hb1 hb2 hac hdet E1 E3
  rcases (show p = -1 ∨ p = 0 ∨ p = 1 by omega) with rfl | rfl | rfl <;>
  rcases (show q = -1 ∨ q = 0 ∨ q = 1 by omega) with rfl | rfl | rfl <;>
  rcases (show r = -1 ∨ r = 0 ∨ r = 1 by omega) with rfl | rfl | rfl <;>
  rcases (show s = -1 ∨ s = 0 ∨ s = 1 by omega) with rfl | rfl | rfl <;>
  constructor <;> intro hb <;> first | decide | (exfalso; omega)

/-- **Integral automorphisms of a reduced binary quadratic form.** Let
$F = \begin{pmatrix} a & b \\ b & c \end{pmatrix}$ be a symmetric integer matrix that is reduced:
$0 < a$, $0 \le -2b \le a$ and $a \le c$. Let $A \in \mathrm{GL}_2(\mathbb{Z})$ satisfy
$A^{\top} F A = F$. If $2b = -a$, then $A$ lies in the hexagonal group $D_6$ of order 12 generated
by $\begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$ and
$\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. If $2b \ne -a$, then $A$ lies in the square group
$D_4$ of the eight matrices $\pm 1$, $\pm \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$,
$\pm \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ and
$\pm \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
theorem mem_elements_of_isReducedForm {F : Matrix (Fin 2) (Fin 2) ℤ} (hF : IsReducedForm F)
    (A : GL (Fin 2) ℤ) (hA : (A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * F * A = F) :
    (2 * F 0 1 = -F 0 0 → (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ PointGroupClass.d6.elements) ∧
      (2 * F 0 1 ≠ -F 0 0 → (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ PointGroupClass.d4.elements) := by
  obtain ⟨hs, ha, hb1, hb2, hac⟩ := hF
  have hFe : F = !![F 0 0, F 0 1; F 0 1, F 1 1] := by conv_lhs => rw [eta_fin_two F, hs]
  have hAe := eta_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)
  have hdet := det_eq_one_or_eq_neg_one A
  rw [hAe, det_fin_two_of] at hdet
  rw [hFe, hAe, transpose_mul_mul_fin_two] at hA
  have E1 := congrFun₂ hA 0 0
  have E2 := congrFun₂ hA 0 1
  have E3 := congrFun₂ hA 1 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one] at E1 E2 E3
  rw [hAe]
  exact mem_elements_of_reduced ha hb1 hb2 hac hdet E1 E2 E3

end MathlibExt.Geometry.Wallpaper
