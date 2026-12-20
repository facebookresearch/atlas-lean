/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Prescribed inner products and the inverse Gram matrix

The Gram matrix gives the coordinates of the minimum-norm solution in the span of the constraint
vectors. Every other solution differs from it by a vector orthogonal to that span.

## Main results

* `InnerProductSpace.gram_inv_mulVec_min_norm`: a finite independent family admits an explicit
  unique minimum-norm solution for arbitrary prescribed inner products.
-/

public section

open Matrix

namespace InnerProductSpace

/-- **Minimum-norm solution for prescribed inner products.** Let $(u_i)$ be a finite linearly
independent family in a real or complex inner product space. Given scalars $b_i$, put
$G_{ij}=\langle u_i,u_j\rangle$, $c=G^{-1}b$, and $x=\sum_i c_i u_i$, taking the inner product
linear in its second argument. Then $\langle u_i,x\rangle=b_i$ for every $i$, and every other
solution has strictly larger norm than $x$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6B, Exercise 18, p. 209](https://linear.axler.net/LADR4e.pdf#page=223), for existence when all
prescribed values are one. The formula for arbitrary data and its strict minimality are derived
here. -/
theorem gram_inv_mulVec_min_norm {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] (u : ι → E) (hu : LinearIndependent 𝕜 u)
    (b : ι → 𝕜) :
    let x := ∑ j, ((gram 𝕜 u)⁻¹ *ᵥ b) j • u j
    (∀ i, inner 𝕜 (u i) x = b i) ∧
      ∀ y : E, (∀ i, inner 𝕜 (u i) y = b i) → y ≠ x → ‖x‖ < ‖y‖ := by
  let G := gram 𝕜 u
  let c := G⁻¹ *ᵥ b
  let x := ∑ j, c j • u j
  have hGc : G *ᵥ c = b := by
    rw [show G *ᵥ c = (G * G⁻¹) *ᵥ b from mulVec_mulVec ..,
      mul_nonsing_inv G (det_gram_ne_zero_iff_linearIndependent.mpr hu).isUnit, one_mulVec]
  have hx (i : ι) : inner 𝕜 (u i) x = b i := by
    simpa only [x, inner_sum, inner_smul_right, G, mulVec, dotProduct, gram_apply,
      mul_comm (c _)] using congrFun hGc i
  refine ⟨hx, ?_⟩
  intro y hy hne
  have hperp : inner 𝕜 x (y - x) = 0 := by
    simp only [x, sum_inner, inner_smul_left]
    apply Finset.sum_eq_zero
    intro j _
    change _ * inner 𝕜 (u j) (y - x) = 0
    rw [inner_sub_right, hy, hx, sub_self, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (y - x) hperp
  rw [add_sub_cancel] at hpyth
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [norm_nonneg y, mul_self_pos.mpr hpos.ne']

end InnerProductSpace
