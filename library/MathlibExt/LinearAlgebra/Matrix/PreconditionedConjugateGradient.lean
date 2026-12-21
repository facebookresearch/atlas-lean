/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Cholesky
import Mathlib.Analysis.Matrix.PosDef

/-! # The split system and the energy-error estimate for preconditioned conjugate gradients -/

@[expose] public section

open Matrix Polynomial

namespace MathlibExt.LinearAlgebra.Matrix.ConjugateGradient

private theorem dot_mulVec_left {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    (R *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Rᵀ *ᵥ w) := by rw [dotProduct_transpose_mulVec, dotProduct_comm]

/-- **Convergence of preconditioned conjugate gradients.** Let $A$ and $M$ be real symmetric
positive definite matrices of order $n\ge 1$. Given $b,x_0\in\mathbb R^n$, start with
$r_0=b-Ax_0$ and $p_0=M^{-1}r_0$. At a state $(x,r,p)$ set $z=M^{-1}r$,
$\alpha=(r^{\mathsf T}z)/(p^{\mathsf T}Ap)$, $r'=r-\alpha Ap$, $z'=M^{-1}r'$ and
$\beta=(r'^{\mathsf T}z')/(r^{\mathsf T}z)$. The next state is
$(x+\alpha p,r',z'+\beta p)$, with division by zero taken as zero.

Write $M=LL^{\mathsf T}$ with $L$ lower triangular and positive on its diagonal, and set
$B=L^{-1}AL^{-\mathsf T}$. For every $j$, $L^{\mathsf T}x_j$ equals the $j$-th ordinary
conjugate gradient iterate for $Bu=L^{-1}b$ starting from $L^{\mathsf T}x_0$.
All eigenvalues of $M^{-1}A$ are real and positive. Let $\kappa$ be the largest divided by the
smallest, $x^\star=A^{-1}b$, and $\|v\|_A=\sqrt{v^{\mathsf T}Av}$. Then
$\|x_j-x^\star\|_A\le 2((\sqrt\kappa-1)/(\sqrt\kappa+1))^j\|x_0-x^\star\|_A$ for every $j$.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §9.2.1,
(9.4) and Algorithms 9.1–9.2, pp. 276–278
(https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf#page=296), for the recurrence and
change of variables up to termination.

Source: R. Barrett et al., *Templates for the Solution of Linear Systems*, 2nd ed., SIAM, 1994,
§2.3.1, Fig. 2.5 and (2.12), pp. 13–14 (https://www.netlib.org/templates/templates.pdf#page=23),
for the energy-error bound. -/
theorem preconditioned_conjugate_gradient {n : ℕ} (hn : 0 < n)
    {A M : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hM : M.PosDef) (b x₀ : Fin n → ℝ) :
    let R := ((Matrix.cholesky_factorization M).1 hM).choose
    let C := R⁻¹ᵀ
    let B := C * A * R⁻¹
    let r₀ := b - A *ᵥ x₀
    let advance (t : State n) : State n :=
      let ρ := t.r ⬝ᵥ (M⁻¹ *ᵥ t.r)
      let α := ρ / (t.d ⬝ᵥ (A *ᵥ t.d))
      let r' := t.r - α • (A *ᵥ t.d)
      let z' := M⁻¹ *ᵥ r'
      ⟨t.x + α • t.d, r', z' + ((r' ⬝ᵥ z') / ρ) • t.d⟩
    let s := fun j : ℕ => advance^[j] ⟨x₀, r₀, M⁻¹ *ᵥ r₀⟩
    (∀ j, R *ᵥ (s j).x = (iterate B (C *ᵥ b) (R *ᵥ x₀) j).x) ∧
      ∃ ev : Fin n → ℝ, (M⁻¹ * A).charpoly = ∏ i, (X - Polynomial.C (ev i)) ∧ (∀ i, 0 < ev i) ∧
        let κ := (⨆ i, ev i) / ⨅ i, ev i
        ∀ j, energyNorm A ((s j).x - A⁻¹ *ᵥ b) ≤
          2 * ((√κ - 1) / (√κ + 1)) ^ j * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  intro R C B r₀ advance s
  have hR : R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = M :=
    ((Matrix.cholesky_factorization M).1 hM).choose_spec.1
  have hu : IsUnit R.det :=
    isUnit_iff_ne_zero.mpr (hR.1.det_ne_zero_iff.mpr fun i => (hR.2.1 i).ne')
  have hDR : R⁻¹ * R = 1 := nonsing_inv_mul R hu
  have hRD : R * R⁻¹ = 1 := mul_nonsing_inv R hu
  have hRC : Rᵀ * C = 1 := by
    rw [show Rᵀ * C = (R⁻¹ * R)ᵀ from (transpose_mul ..).symm, hDR, transpose_one]
  have hMInv : M⁻¹ = R⁻¹ * C := by
    rw [← hR.2.2, Matrix.mul_inv_rev, ← transpose_nonsing_inv]
  have hB : B.PosDef := by
    have hunit := isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det R).mpr hu)
    simpa only [B, C, conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hunit)
  have hBR (v : Fin n → ℝ) : B *ᵥ (R *ᵥ v) = C *ᵥ (A *ᵥ v) := by
    rw [mulVec_mulVec, show B * R = C * A by rw [show B = C * A * R⁻¹ from rfl,
      Matrix.mul_assoc, hDR, mul_one], mulVec_mulVec]
  have hCR (v w : Fin n → ℝ) : (R *ᵥ v) ⬝ᵥ (C *ᵥ w) = v ⬝ᵥ w := by
    rw [dot_mulVec_left, mulVec_mulVec, hRC, one_mulVec]
  have hform (v : Fin n → ℝ) : (R *ᵥ v) ⬝ᵥ (B *ᵥ (R *ᵥ v)) = v ⬝ᵥ (A *ᵥ v) := by rw [hBR, hCR]
  have hz (v : Fin n → ℝ) : R *ᵥ (M⁻¹ *ᵥ v) = C *ᵥ v := by
    rw [mulVec_mulVec, hMInv, ← Matrix.mul_assoc, hRD, one_mul]
  have hρ (v : Fin n → ℝ) : (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = v ⬝ᵥ (M⁻¹ *ᵥ v) := by
    rw [dot_mulVec_left, mulVec_mulVec, hMInv, show Cᵀ = R⁻¹ from transpose_transpose _]
  let F (t : State n) : State n := ⟨R *ᵥ t.x, C *ᵥ t.r, R *ᵥ t.d⟩
  have hstep : Function.Semiconj F advance (step B) := by
    intro t
    let α := (t.r ⬝ᵥ (M⁻¹ *ᵥ t.r)) / (t.d ⬝ᵥ (A *ᵥ t.d))
    let r' := t.r - α • (A *ᵥ t.d)
    have hr : C *ᵥ r' = C *ᵥ t.r - α • (B *ᵥ (R *ᵥ t.d)) := by
      rw [hBR, show r' = t.r - α • (A *ᵥ t.d) from rfl, mulVec_sub, mulVec_smul]
    dsimp only [F, advance, step]
    rw [hρ, hform, ← hr, hρ]
    simp only [mulVec_add, mulVec_smul, hz, r', α]
  have hinit : F ⟨x₀, r₀, M⁻¹ *ᵥ r₀⟩ = init B (C *ᵥ b) (R *ᵥ x₀) := by
    dsimp only [F, init]; rw [hz, hBR, show r₀ = b - A *ᵥ x₀ from rfl, mulVec_sub]
  have hx (j : ℕ) : R *ᵥ (s j).x = (iterate B (C *ᵥ b) (R *ᵥ x₀) j).x := by
    have h := (hstep.iterate_right j) ⟨x₀, r₀, M⁻¹ *ᵥ r₀⟩
    rw [hinit] at h
    exact congrArg State.x h
  refine ⟨hx, hB.isHermitian.eigenvalues, ?_, fun i => hB.eigenvalues_pos i, ?_⟩
  · rw [hMInv, Matrix.mul_assoc, charpoly_mul_comm R⁻¹ (C * A)]
    exact hB.isHermitian.charpoly_eq
  · let xs := A⁻¹ *ᵥ b
    have hsol : B *ᵥ (R *ᵥ xs) = C *ᵥ b := by
      rw [hBR, show xs = A⁻¹ *ᵥ b from rfl, mulVec_mulVec b A A⁻¹,
        mul_nonsing_inv A ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
    have henergy (v : Fin n → ℝ) : energyNorm B (R *ᵥ v) = energyNorm A v :=
      congrArg Real.sqrt (hform v)
    intro κ j
    have h := energyNorm_iterate_sub_le_condNum hn hB hsol (R *ᵥ x₀) j
    rw [← hx, ← mulVec_sub, henergy, ← mulVec_sub, henergy] at h
    exact h

end MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
