/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RiccatiRecursionConvergence
import Mathlib.Algebra.Order.Star.Real

/-!
# The comparison theorem for the discrete Riccati equation

For the Riccati update `𝓡_Q(M) = Q + Aᵀ M A - Aᵀ M B (R + Bᵀ M B)⁻¹ Bᵀ M A` of `main`'s
`CSLibExt.MachineLearning.LinearQuadraticRegulator`, with `R` positive definite and `(C, A)`
detectable, let `P` be a positive semidefinite solution of `P = 𝓡_{Cᵀ C}(P)`. In the
quadratic-form order, every positive semidefinite `M` with `𝓡_{Cᵀ C}(M) ⪯ M` lies above `P`, every
positive semidefinite `M` with `M ⪯ 𝓡_{Cᵀ C}(M)` lies below it, and every positive semidefinite
solution of the equation with a larger state cost `Q' ⪰ Cᵀ C` lies above it
(`riccatiMap_comparison`).

## Implementation notes

* The order is that of quadratic forms, `M ⪯ N` when `x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (N *ᵥ x)` for every
  `x`, as in `main`'s monotonicity of the update (`quad_riccatiMap_le_of_le`).
* `(A, B)` is not assumed stabilizable: `main`'s `isConvergent_sub_gain` makes `A - B K(P)`
  convergent, so `-K(P)` stabilizes the pair and `main`'s `riccatiCostToGo_tendsto_stabilizing`
  applies.
* From `𝓡(M) ⪯ M`, monotonicity gives `𝓡^k(M) ⪯ M` for every `k` by induction, and the
  iterates converge to `P`; the subsolution case reverses the inequalities. The state cost enters
  the update additively, so a solution for `Q' ⪰ Cᵀ C` is a supersolution for `Cᵀ C`.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.LinearQuadraticRegulator

open Matrix Filter Topology

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]

/-- **Comparison theorem for the discrete Riccati equation.** Let $A$ be a real square matrix,
$B$ and $C$ real matrices with $B$ having as many rows and $C$ as many columns as $A$, and $R$ a
positive definite matrix with as many rows as $B$ has columns. For a square matrix $Q$ of the size
of $A$ and a positive semidefinite $M$, let
$$\mathcal R_Q(M) = Q + A^\top M A - A^\top M B\,(R + B^\top M B)^{-1} B^\top M A,$$
and let $\mathcal R = \mathcal R_{C^\top C}$. A square real matrix is convergent when its
eigenvalues, complex ones included, have modulus less than $1$. Suppose that $(C, A)$ is
detectable, that is, $A + L C$ is convergent for some $L$, and let $P$ be positive semidefinite
with $\mathcal R(P) = P$. For square matrices $M$ and $N$ of the size of $A$, write
$M \preceq N$ when $x^\top M x \le x^\top N x$ for every real vector $x$. Then:

1. every positive semidefinite $M$ with $\mathcal R(M) \preceq M$ satisfies $P \preceq M$;
2. every positive semidefinite $M$ with $M \preceq \mathcal R(M)$ satisfies $M \preceq P$;
3. if $Q'$ is a square matrix with $C^\top C \preceq Q'$ and $P'$ is positive semidefinite with
   $\mathcal R_{Q'}(P') = P'$, then $P \preceq P'$.

Source: derived here. -/
theorem riccatiMap_comparison [DecidableEq σ] {κ : Type*} [Fintype κ] {A : Matrix σ σ ℝ}
    {B : Matrix σ ι ℝ} {C : Matrix κ σ ℝ} {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (hdet : IsDetectable C A) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hfix : riccatiMap A B (Cᵀ * C) R P = P) :
    (∀ M : Matrix σ σ ℝ, M.PosSemidef →
        (∀ x, x ⬝ᵥ (riccatiMap A B (Cᵀ * C) R M *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) →
        ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) ∧
      (∀ M : Matrix σ σ ℝ, M.PosSemidef →
        (∀ x, x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (riccatiMap A B (Cᵀ * C) R M *ᵥ x)) →
        ∀ x, x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x)) ∧
      ∀ Q' P' : Matrix σ σ ℝ, (∀ x, x ⬝ᵥ ((Cᵀ * C) *ᵥ x) ≤ x ⬝ᵥ (Q' *ᵥ x)) → P'.PosSemidef →
        riccatiMap A B Q' R P' = P' → ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (P' *ᵥ x) := by
  have hQ : (Cᵀ * C).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self C
  have hstab : IsStabilizable A B := ⟨-riccatiGain A B R P, by
    simpa [sub_eq_add_neg, mul_neg] using isConvergent_sub_gain rfl hR hP hfix hdet⟩
  have hlim : ∀ M : Matrix σ σ ℝ, M.PosSemidef → ∀ x,
      Tendsto (fun k => x ⬝ᵥ (riccatiCostToGo A B (Cᵀ * C) R M k *ᵥ x)) atTop
        (𝓝 (x ⬝ᵥ (P *ᵥ x))) := fun M hM x =>
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto P).comp
      (((riccatiCostToGo_tendsto_stabilizing A B C hR).2.1 hstab hdet P hP hfix).1 M hM)
  have h1 : ∀ M : Matrix σ σ ℝ, M.PosSemidef →
      (∀ x, x ⬝ᵥ (riccatiMap A B (Cᵀ * C) R M *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) →
      ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
    intro M hM hsup x
    have hpsd := riccatiCostToGo_posSemidef (A := A) (B := B) hQ hR hM
    have hk : ∀ k y, y ⬝ᵥ (riccatiCostToGo A B (Cᵀ * C) R M k *ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y) := by
      intro k
      induction k with
      | zero => exact fun y => le_rfl
      | succ k ih => exact fun y => (quad_riccatiMap_le_of_le hR (hpsd k) hM ih y).trans (hsup y)
    exact le_of_tendsto' (hlim M hM x) fun k => hk k x
  refine ⟨h1, fun M hM hsub x => ?_, fun Q' P' hQ' hP' hfix' => h1 P' hP' fun x => ?_⟩
  · have hpsd := riccatiCostToGo_posSemidef (A := A) (B := B) hQ hR hM
    have hk : ∀ k y, y ⬝ᵥ (M *ᵥ y) ≤ y ⬝ᵥ (riccatiCostToGo A B (Cᵀ * C) R M k *ᵥ y) := by
      intro k
      induction k with
      | zero => exact fun y => le_rfl
      | succ k ih => exact fun y => (hsub y).trans (quad_riccatiMap_le_of_le hR hM (hpsd k) ih y)
    exact ge_of_tendsto' (hlim M hM x) fun k => hk k x
  · -- The state cost enters additively: `𝓡_{Cᵀ C}(P') = 𝓡_{Q'}(P') - Q' + Cᵀ C`.
    have hsplit : riccatiMap A B (Cᵀ * C) R P' = riccatiMap A B Q' R P' - Q' + Cᵀ * C := by
      simp only [riccatiMap]
      abel
    rw [hsplit, hfix', Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
    linarith [hQ' x]

end CSLibExt.MachineLearning.LinearQuadraticRegulator
