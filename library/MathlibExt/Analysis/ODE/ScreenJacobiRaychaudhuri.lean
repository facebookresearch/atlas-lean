/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Raychaudhuri inequality for a `2 × 2` matrix Jacobi equation

Let `J : ℝ → Matrix (Fin 2) (Fin 2) ℝ` solve the matrix Jacobi equation `J'' = -R J`, where
`R t` is a symmetric matrix. This is the Jacobi equation of a null geodesic congruence in a
four-dimensional spacetime, written in a parallelly propagated frame of the two-dimensional
screen, `R t` being the screen block of the optical tidal matrix. The equation is stated
entrywise: `J'` is the velocity of `J` and `-(R t * J t)` is the velocity of `J'`.

* The Wronskian `J'ᵀ J - Jᵀ J'` is constant on every order-connected set
  (`ScreenJacobi.wronskian_eq_of_mem`), so it vanishes along the solution as soon as it
  vanishes at one time.
* Where the Wronskian vanishes and `J` is invertible, the expansion tensor `B = J' J⁻¹` is
  symmetric (`Matrix.transpose_mul_inv_eq_of_wronskian`).
* Where `J` is invertible, the expansion `θ = trace (J' J⁻¹)` satisfies the Raychaudhuri
  equation `θ' = -trace R - trace (B * B)` (`ScreenJacobi.hasDerivAt_expansion`).
* If moreover the Wronskian vanishes and `trace R ≥ 0`, then `θ' ≤ -θ² / 2`
  (`ScreenJacobi.raychaudhuri_le`): the symmetric `2 × 2` matrix `B` has
  `trace (B * B) ≥ (trace B)² / 2`, and the Ricci term has a sign.
* `ScreenJacobi.raychaudhuri_le_of_mem` combines these on an order-connected set of times on
  which the Jacobi equation holds, from a vanishing Wronskian at one time.

These are the equations behind the focusing argument of Penrose's 1965 singularity theorem.
The inequality is what a scalar lifespan estimate for `u' ≤ -u² / 2` needs: started at
`θ(t₀) < 0`, it forces `det J` to vanish within time `2 / |θ(t₀)|`.

## Reference

* E. Witten, *Light Rays, Singularities, and All That*, §§5.4–5.6,
  <https://arxiv.org/abs/1901.03928>.
-/

@[expose] public section

open Set Matrix

namespace Matrix

/-- The transpose of `A * B⁻¹` for an invertible `B` with `Aᵀ * B = Bᵀ * A`, that is with
vanishing Wronskian `Aᵀ B - Bᵀ A`, is `A * B⁻¹` itself. -/
theorem transpose_mul_inv_eq_of_wronskian {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hB : B.det ≠ 0) (hW : Aᵀ * B = Bᵀ * A) :
    (A * B⁻¹)ᵀ = A * B⁻¹ := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hut : IsUnit Bᵀ.det := by rwa [det_transpose]
  calc (A * B⁻¹)ᵀ = (B⁻¹)ᵀ * Aᵀ := transpose_mul _ _
    _ = (B⁻¹)ᵀ * (Aᵀ * B) * B⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (B⁻¹)ᵀ * (Bᵀ * A) * B⁻¹ := by rw [hW]
    _ = A * B⁻¹ := by
        rw [← Matrix.mul_assoc, transpose_nonsing_inv, nonsing_inv_mul _ hut, Matrix.one_mul]

/-- A symmetric real `2 × 2` matrix `B` satisfies `(trace B)² / 2 ≤ trace (B * B)`. -/
theorem trace_sq_div_two_le_trace_mul_self {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : Bᵀ = B) :
    B.trace ^ 2 / 2 ≤ (B * B).trace := by
  have h01 : B 1 0 = B 0 1 := by simpa using congrFun (congrFun hB 0) 1
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h01]
  nlinarith [sq_nonneg (B 0 0 - B 1 1), sq_nonneg (B 0 1)]

end Matrix

namespace ScreenJacobi

variable {J J' R : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}

/-- The trace of `A * B⁻¹` for real `2 × 2` matrices, with the inverse written through the
adjugate (the formula also holds when `det B = 0`, both sides being `0`). -/
private theorem trace_mul_inv_fin_two (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B⁻¹).trace =
      (A 0 0 * B 1 1 - A 0 1 * B 1 0 - A 1 0 * B 0 1 + A 1 1 * B 0 0) / B.det := by
  rw [inv_def, Ring.inverse_eq_inv', adjugate_fin_two, det_fin_two]
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

/-- The determinant of `J`, entrywise. -/
private theorem det_eq (r : ℝ) :
    (J r).det = J r 0 0 * J r 1 1 - J r 0 1 * J r 1 0 := det_fin_two _

/-- The `2 × 2` case of Jacobi's formula, from entrywise derivatives. -/
private theorem hasDerivAt_det (hJ : ∀ i j, HasDerivAt (fun r ↦ J r i j) (J' t i j) t) :
    HasDerivAt (fun r ↦ (J r).det)
      (J' t 0 0 * J t 1 1 - J' t 0 1 * J t 1 0 - J' t 1 0 * J t 0 1 + J' t 1 1 * J t 0 0) t := by
  have h := ((hJ 0 0).fun_mul (hJ 1 1)).fun_sub ((hJ 0 1).fun_mul (hJ 1 0))
  simp only [← det_eq] at h
  convert h using 1
  ring

/-- **Wronskian.** On an order-connected set of times on which `J` solves the Jacobi equation
`J'' = -R J` with `R` symmetric, the Wronskian `J'ᵀ J - Jᵀ J'` takes the same value at any
two times. -/
theorem wronskian_eq_of_mem {s : Set ℝ} (hs : s.OrdConnected)
    (hJ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ J r i j) (J' t i j) t)
    (hJ' : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ J' r i j) (-(R t * J t) i j) t)
    (hR : ∀ t ∈ s, (R t)ᵀ = R t) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    (J' t₁)ᵀ * J t₁ - (J t₁)ᵀ * J' t₁ = (J' t₀)ᵀ * J t₀ - (J t₀)ᵀ * J' t₀ := by
  -- Each entry of the Wronskian has derivative zero on `s`.
  have hd : ∀ i j, ∀ t ∈ s, HasDerivAt
      (fun r ↦ ((J' r)ᵀ * J r - (J r)ᵀ * J' r) i j) 0 t := by
    intro i j t ht
    have h01 : R t 1 0 = R t 0 1 := by simpa using congrFun (congrFun (hR t ht) 0) 1
    have h := (((hJ' t ht 0 i).fun_mul (hJ t ht 0 j)).fun_add
      ((hJ' t ht 1 i).fun_mul (hJ t ht 1 j))).fun_sub
      (((hJ t ht 0 i).fun_mul (hJ' t ht 0 j)).fun_add ((hJ t ht 1 i).fun_mul (hJ' t ht 1 j)))
    have hfun : (fun r ↦ ((J' r)ᵀ * J r - (J r)ᵀ * J' r) i j) = fun r ↦
        J' r 0 i * J r 0 j + J' r 1 i * J r 1 j - (J r 0 i * J' r 0 j + J r 1 i * J' r 1 j) := by
      funext r
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfun]
    convert h using 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01]
    ring
  -- An entry with zero derivative is constant on the segment between two times.
  have hconst : ∀ i j, ∀ a ∈ s, ∀ b ∈ s, a ≤ b →
      ((J' b)ᵀ * J b - (J b)ᵀ * J' b) i j = ((J' a)ᵀ * J a - (J a)ᵀ * J' a) i j := by
    intro i j a ha b hb hab
    have hsub : Icc a b ⊆ s := hs.out ha hb
    refine constant_of_has_deriv_right_zero
      (f := fun r ↦ ((J' r)ᵀ * J r - (J r)ᵀ * J' r) i j)
      (fun x hx ↦ (hd i j x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd i j x (hsub (Ico_subset_Icc_self hx))).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  ext i j
  rcases le_total t₀ t₁ with h | h
  · exact hconst i j t₀ h₀ t₁ h₁ h
  · exact (hconst i j t₁ h₁ t₀ h₀ h).symm

/-- **Raychaudhuri equation.** At a time `t` where `J` solves the Jacobi equation `J'' = -R J`
and is invertible, the expansion `θ = trace (J' J⁻¹)` has derivative
`-trace R - trace (B * B)`, where `B = J' J⁻¹`. -/
theorem hasDerivAt_expansion
    (hJ : ∀ i j, HasDerivAt (fun r ↦ J r i j) (J' t i j) t)
    (hJ' : ∀ i j, HasDerivAt (fun r ↦ J' r i j) (-(R t * J t) i j) t) (hdet : (J t).det ≠ 0) :
    HasDerivAt (fun r ↦ (J' r * (J r)⁻¹).trace)
      (-(R t).trace - (J' t * (J t)⁻¹ * (J' t * (J t)⁻¹)).trace) t := by
  have hfun : (fun r ↦ (J' r * (J r)⁻¹).trace) = fun r ↦
      (J' r 0 0 * J r 1 1 - J' r 0 1 * J r 1 0 - J' r 1 0 * J r 0 1 + J' r 1 1 * J r 0 0) /
        (J r).det := by
    funext r
    exact trace_mul_inv_fin_two _ _
  have hN := (((((hJ' 0 0).fun_mul (hJ 1 1)).fun_sub ((hJ' 0 1).fun_mul (hJ 1 0))).fun_sub
    ((hJ' 1 0).fun_mul (hJ 0 1))).fun_add ((hJ' 1 1).fun_mul (hJ 0 0)))
  have h := hN.fun_div (hasDerivAt_det hJ) hdet
  rw [hfun]
  convert h using 1
  have hd : J t 0 0 * J t 1 1 - J t 0 1 * J t 1 0 ≠ 0 := by rwa [← det_eq]
  rw [inv_def, Ring.inverse_eq_inv', adjugate_fin_two, det_eq]
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  field_simp
  ring

/-- **Raychaudhuri inequality.** Let `J` and `R` be real `2 × 2` matrix-valued functions.
Suppose that `J'' = -R J` holds entrywise at `t`, that `J t` is invertible, that the Wronskian
`J'ᵀ J - Jᵀ J'` vanishes at `t`, and that `trace (R t) ≥ 0`. Then the expansion
`θ = trace (J' J⁻¹)` has a derivative at `t` satisfying `θ' ≤ -θ² / 2`. -/
theorem raychaudhuri_le
    (hJ : ∀ i j, HasDerivAt (fun r ↦ J r i j) (J' t i j) t)
    (hJ' : ∀ i j, HasDerivAt (fun r ↦ J' r i j) (-(R t * J t) i j) t) (hdet : (J t).det ≠ 0)
    (hW : (J' t)ᵀ * J t - (J t)ᵀ * J' t = 0) (hR : 0 ≤ (R t).trace) :
    HasDerivAt (fun r ↦ (J' r * (J r)⁻¹).trace)
        (-(R t).trace - (J' t * (J t)⁻¹ * (J' t * (J t)⁻¹)).trace) t ∧
      -(R t).trace - (J' t * (J t)⁻¹ * (J' t * (J t)⁻¹)).trace ≤
        -((J' t * (J t)⁻¹).trace ^ 2) / 2 := by
  refine ⟨hasDerivAt_expansion hJ hJ' hdet, ?_⟩
  have hsym := transpose_mul_inv_eq_of_wronskian hdet (sub_eq_zero.mp hW)
  have := trace_sq_div_two_le_trace_mul_self hsym
  linarith

/-- **Raychaudhuri inequality along a solution.** Let `J` and `R` be real `2 × 2` matrix-valued
functions. Suppose `J'' = -R J` holds entrywise on an order-connected set `s` of times, with
`R` symmetric and `trace R ≥ 0` throughout `s`. If the Wronskian `J'ᵀ J - Jᵀ J'` vanishes at
one time in `s`, then at every time in `s` where `J` is invertible, the expansion
`θ = trace (J' J⁻¹)` has a derivative satisfying `θ' ≤ -θ² / 2`. -/
theorem raychaudhuri_le_of_mem {s : Set ℝ} (hs : s.OrdConnected)
    (hJ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ J r i j) (J' t i j) t)
    (hJ' : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ J' r i j) (-(R t * J t) i j) t)
    (hRs : ∀ t ∈ s, (R t)ᵀ = R t) (hR : ∀ t ∈ s, 0 ≤ (R t).trace) {t₀ : ℝ} (h₀ : t₀ ∈ s)
    (hW : (J' t₀)ᵀ * J t₀ = (J t₀)ᵀ * J' t₀) {t : ℝ} (ht : t ∈ s) (hdet : (J t).det ≠ 0) :
    HasDerivAt (fun r ↦ (J' r * (J r)⁻¹).trace)
        (-(R t).trace - (J' t * (J t)⁻¹ * (J' t * (J t)⁻¹)).trace) t ∧
      -(R t).trace - (J' t * (J t)⁻¹ * (J' t * (J t)⁻¹)).trace ≤
        -((J' t * (J t)⁻¹).trace ^ 2) / 2 := by
  have hWt := wronskian_eq_of_mem hs hJ hJ' hRs h₀ ht
  rw [sub_eq_zero.mpr hW] at hWt
  exact raychaudhuri_le (hJ t ht) (hJ' t ht) hdet hWt (hR t ht)

end ScreenJacobi
