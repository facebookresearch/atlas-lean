/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.InputOutput.CobbDouglasEconomy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Influence in a star network economy

Every sector buys its intermediate inputs from a single distinguished sector, including
that sector itself. We compute the Leontief inverse and the resulting influence vector.
-/

open Matrix Domains.Economics.InputOutput.CobbDouglasEconomy

namespace StarEconomy

/-- In a Cobb–Douglas input–output economy with $n$ sectors and labor share $0 < α < 1$,
suppose every row of the input–output matrix $W$ has a one in column $s$ and zeros elsewhere.
The supplier $s$ plays the role of sector one, so $n \ge 1$ and the case $n = 1$ is included.

Write $M = W^\top$, $I$ for the identity matrix, $\mathbf 1$ for the vector of ones, and $e_s$
for the unit vector at $s$. Then $M^2=M$. The inverse below is derived here using
`Matrix.inv_eq_right_inv`, and $v$ is the influence vector `Economy.influenceVector`:

$$
[I-(1-α)M]^{-1}=I+\frac{1-α}{α}M,\qquad
v=\frac{α}{n}\mathbf 1+(1-α)e_s.
$$

Source: [D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, *The network origins of
aggregate fluctuations* (Example 1 and its continuations, Figure 2, pp. 1980–1981, 1988 and
1990–1991)][acemoglu2012network] (not read; unverified). -/
public theorem star {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Economy ι) (s : ι)
    (h : ∀ i j, E.W i j = if j = s then 1 else 0) :
    E.Wᵀ * E.Wᵀ = E.Wᵀ ∧
    (1 - (1 - E.α) • E.Wᵀ)⁻¹ = 1 + ((1 - E.α) / E.α) • E.Wᵀ ∧
    E.influenceVector = (E.α / Fintype.card ι) • (fun _ ↦ (1 : ℝ)) +
      (1 - E.α) • Pi.single s 1 := by
  have ha := E.α_pos.ne'
  have sq : E.Wᵀ * E.Wᵀ = E.Wᵀ := by
    ext i j
    simp [Matrix.mul_apply, h]
  have inv : (1 - (1 - E.α) • E.Wᵀ)⁻¹ = 1 + ((1 - E.α) / E.α) • E.Wᵀ := by
    have hc : (1 - E.α) / E.α = (1 - E.α) + (1 - E.α) * ((1 - E.α) / E.α) := by
      field_simp
      ring
    apply Matrix.inv_eq_right_inv
    rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, sq, smul_smul,
      ← add_smul, ← hc, add_sub_cancel_right]
  refine ⟨sq, inv, ?_⟩
  rw [Economy.influenceVector, inv, add_mulVec, one_mulVec, Matrix.smul_mulVec]
  funext i
  by_cases hi : i = s
  · subst i
    have : Nonempty ι := ⟨s⟩
    have hn : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp [Matrix.mulVec, dotProduct, h]
    field_simp
  · simp [Matrix.mulVec, dotProduct, h, hi]

end StarEconomy
