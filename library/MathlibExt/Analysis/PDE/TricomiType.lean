/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Change of type across the Tricomi line

The principal part of the Tricomi equation `u_xx + x u_yy = 0` has, at the point `(x, y)`, the
coefficient matrix `diag(1, x)`. Testing the type pointwise by the signs of its eigenvalues, the
equation is elliptic in the half-plane `x > 0` and hyperbolic in the half-plane `x < 0`; on the
line `x = 0` the principal form has rank one, with exactly one zero eigenvalue.

## Main results

* `MathlibExt.Analysis.PDE.TricomiType.tricomi_change_of_type`: the classification.

## Implementation notes

The plane is `Fin 2 → ℝ`, with coordinates `p 0 = x` and `p 1 = y`, and partial derivatives are
`MetaMathlibExt.partialDeriv`. The eigenvalues of the symmetric matrix `diag(1, x)` have product
`x`, its determinant, and sum `1 + x`, its trace; their signs follow from these two numbers. The
quadratic form of the matrix on a covector `(ξ, η)` is `ξ² + x η²`.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.TricomiType

open Matrix MetaMathlibExt MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence

/-- **Change of type across the Tricomi line.** Consider the Tricomi equation

$$u_{xx} + x\,u_{yy} = 0$$

for a scalar field $u$ on the real $(x, y)$ plane. At the point $(x, y)$ its principal part
$u_{xx} + x\,u_{yy}$ is $\sum_{i, j} A_{ij}\,\partial_i \partial_j u$ with the symmetric
coefficient matrix

$$A(x, y) = \begin{pmatrix} 1 & 0 \\ 0 & x \end{pmatrix},$$

frozen at that point. Call the principal form at a point elliptic if the two eigenvalues of
$A(x, y)$ have the same nonzero sign, hyperbolic if they have opposite signs, and parabolically
degenerate if exactly one of them is zero. Then the principal form is elliptic in the half-plane
$x > 0$, where its quadratic form $\xi^2 + x\eta^2$ is positive at every nonzero covector
$(\xi, \eta)$, and hyperbolic in the half-plane $x < 0$, where its quadratic form takes both
signs. On the line $x = 0$ it is parabolically degenerate: $A(0, y)$ has rank one, the coefficient
of $u_{yy}$ vanishes while that of $u_{xx}$ is $1$, and the quadratic form vanishes exactly on the
line $\xi = 0$.

Source: [V. Ivrii, *Partial Differential Equations* (§1.3.2, (1.3.19), p. 13)
(not read; unverified)][ivrii2021pde]. -/
theorem tricomi_change_of_type :
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun p => !![1, 0; 0, p 0]
    (∀ (u : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ),
      partialDeriv (partialDeriv u 0) 0 p + p 0 * partialDeriv (partialDeriv u 1) 1 p =
        ∑ i, ∑ j, A p i j * partialDeriv (partialDeriv u j) i p) ∧
      (∀ p, (A p).IsHermitian) ∧
      (∀ p (hA : (A p).IsHermitian), 0 < p 0 →
        ((0 < hA.eigenvalues 0 ∧ 0 < hA.eigenvalues 1) ∨
          (hA.eigenvalues 0 < 0 ∧ hA.eigenvalues 1 < 0)) ∧
        ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < quadForm (A p) v) ∧
      (∀ p (hA : (A p).IsHermitian), p 0 < 0 →
        hA.eigenvalues 0 * hA.eigenvalues 1 < 0 ∧
        (∃ v : Fin 2 → ℝ, 0 < quadForm (A p) v) ∧ ∃ w : Fin 2 → ℝ, quadForm (A p) w < 0) ∧
      ∀ p (hA : (A p).IsHermitian), p 0 = 0 →
        (A p).rank = 1 ∧ A p 1 1 = 0 ∧ A p 0 0 = 1 ∧
        ((hA.eigenvalues 0 = 0 ∧ hA.eigenvalues 1 ≠ 0) ∨
          (hA.eigenvalues 0 ≠ 0 ∧ hA.eigenvalues 1 = 0)) ∧
        ∀ v : Fin 2 → ℝ, quadForm (A p) v = 0 ↔ v 0 = 0 := by
  intro A
  -- the quadratic form, the determinant and the trace of `A p`
  have hq : ∀ p v, quadForm (A p) v = v 0 ^ 2 + p 0 * v 1 ^ 2 := fun p v => by
    simp [A, quadForm, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hdet : ∀ p (hA : (A p).IsHermitian), hA.eigenvalues 0 * hA.eigenvalues 1 = p 0 :=
    fun p hA => by
      have h := hA.det_eq_prod_eigenvalues
      rw [Fin.prod_univ_two] at h
      have hd : (A p).det = p 0 := by simp [A, det_fin_two]
      rw [hd] at h
      exact_mod_cast h.symm
  have htr : ∀ p (hA : (A p).IsHermitian), hA.eigenvalues 0 + hA.eigenvalues 1 = 1 + p 0 :=
    fun p hA => by
      have h := hA.trace_eq_sum_eigenvalues
      rw [Fin.sum_univ_two] at h
      have ht : (A p).trace = 1 + p 0 := by simp [A, trace, Fin.sum_univ_two]
      rw [ht] at h
      exact_mod_cast h.symm
  refine ⟨fun u p => ?_, fun p => ?_, fun p hA hp => ?_, fun p hA hp => ?_, fun p hA hp => ?_⟩
  · simp [A, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · have h := hdet p hA
    refine ⟨?_, fun v hv => ?_⟩
    · rcases lt_trichotomy (hA.eigenvalues 0) 0 with h0 | h0 | h0
      · right
        exact ⟨h0, by nlinarith⟩
      · rw [h0, zero_mul] at h
        exact absurd h hp.ne
      · left
        exact ⟨h0, by nlinarith⟩
    · rw [hq]
      have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hv (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
      rcases hv' with h0 | h1
      · have := pow_pos (abs_pos.2 h0) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (v 1)]
      · have := pow_pos (abs_pos.2 h1) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (v 0)]
  · refine ⟨by rw [hdet p hA]; exact hp, ⟨![1, 0], ?_⟩, ⟨![0, 1], ?_⟩⟩
    · rw [hq]
      simp
    · rw [hq]
      simpa using hp
  · have hdiag : A p = diagonal ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, hp]
    refine ⟨?_, by simp [A, hp], by simp [A], ?_, fun v => ?_⟩
    · rw [hdiag, rank_diagonal, Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ => ?_⟩
      fin_cases i
      · rfl
      · simp at hi
    · have h1 := hdet p hA
      have h2 := htr p hA
      rw [hp] at h1 h2
      rcases mul_eq_zero.1 h1 with h0 | h0
      · left
        refine ⟨h0, fun h => ?_⟩
        rw [h0, h] at h2
        norm_num at h2
      · right
        refine ⟨fun h => ?_, h0⟩
        rw [h0, h] at h2
        norm_num at h2
    · rw [hq, hp, zero_mul, add_zero]
      exact pow_eq_zero_iff two_ne_zero

end MathlibExt.Analysis.PDE.TricomiType
