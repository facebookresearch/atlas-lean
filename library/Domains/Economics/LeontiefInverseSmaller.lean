/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Domains.Economics.InputOutput.LeontiefNeumann

@[expose] public section

/-!
# Leontief inverse of a smaller input matrix

Let `α` and `β` be `n × n` real matrices with `0 ≤ β i j ≤ α i j` for all `i, j`. Let
`θ < 1` and `ε ≥ 0` satisfy, for every row `i`, `∑ j, α i j ≤ θ` and
`∑ j, (α i j - β i j) ≤ ε`. Then `1 - α` and `1 - β` are invertible, and with
`A = (1 - α)⁻¹` and `B = (1 - β)⁻¹`, every row `i` satisfies
`∑ j, B i j ≥ ∑ j, A i j - ε / (1 - θ) ^ 2`
(`MathlibExt.Economics.LeontiefInverseSmallerWanted.leontiefInverseSmaller_rowSum_ge`).

`α` is entrywise nonnegative since `0 ≤ β ≤ α`, and its row sums are below `1` since
they are at most `θ < 1`. Since `β ≤ α` entrywise, the row sums of `β` are also at most
`θ`. Invertibility and entrywise nonnegativity of both inverses then follow from the
Neumann-series lemmas
`MathlibExt.Economics.InputOutput.isUnit_one_sub_of_rowSum_lt_one` and
`MathlibExt.Economics.InputOutput.inv_one_sub_nonneg_of_rowSum_lt_one`. For either
input matrix `M` (that is, `α` or `β`), every row sum of `1 - M` is at least `1 - θ`.
Weighting these row sums by the nonnegative entries of a row of the Leontief inverse
`(1 - M)⁻¹` gives a row sum of `(1 - M)⁻¹ * (1 - M)`, the identity matrix, which is `1`.
So the sum `R` of that row satisfies `R * (1 - θ) ≤ 1`, i.e. `R ≤ 1 / (1 - θ)`. The difference
factors as `A - B = A * (α - β) * B`, and expanding the difference row sums and bounding
the inner sums by `ε` and the outer inverse row sums by `1 / (1 - θ)` gives the
`ε / (1 - θ) ^ 2` error term.

## Main results

* `MathlibExt.Economics.LeontiefInverseSmallerWanted.leontiefInverseSmaller_rowSum_ge`

## References

* D. Acemoglu and P. D. Azar, "Endogenous production networks", Econometrica 88(1):33–82,
  2020, https://doi.org/10.3982/ECTA15899, Appendix A, Lemma A2 and its proof, within the
  proof of Theorem 6, pp. 74–75.
-/

namespace MathlibExt.Economics.LeontiefInverseSmallerWanted

open Matrix

/-- A row of the identity matrix sums to `1`. -/
private theorem sum_one_apply_eq_one (n : ℕ) (i : Fin n) :
    ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
  simp [Matrix.one_apply]

/-- For real `n × n` matrices `X`, `Y` and a row index `i : Fin n`, row `i` of `X * Y`
sums to the row sums of `Y`, weighted by the entries of row `i` of `X`. This is
`Matrix.mulVec_mulVec` applied to the all-ones vector. -/
private theorem rowSum_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, (X * Y) i j = ∑ l, X i l * ∑ j, Y l j := by
  simpa only [Matrix.mulVec_apply_eq_sum, mul_one] using
    (congrFun (Matrix.mulVec_mulVec (fun _ : Fin n => (1 : ℝ)) X Y) i).symm

/-- Row sums of the Leontief inverse are bounded by `1 / (1 - θ)`. Assume that every row sum of
the real `n × n` matrix `M` is at most `θ`, that `θ < 1`, that `1 - M` is invertible, and that
`(1 - M)⁻¹` is entrywise nonnegative. Then every row sum of `(1 - M)⁻¹` is at most `1 / (1 - θ)`:
row `i` of the identity matrix `(1 - M)⁻¹ * (1 - M)` sums to `1`, and each row sum of `1 - M`
is at least `1 - θ`. -/
private theorem rowSum_inv_one_sub_le (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (hrow : ∀ i, ∑ j, M i j ≤ θ) (hθ : θ < 1)
    (hU : IsUnit (1 - M)) (hN : ∀ i j, 0 ≤ (1 - M)⁻¹ i j) (i : Fin n) :
    ∑ j, (1 - M)⁻¹ i j ≤ 1 / (1 - θ) := by
  have hsum := rowSum_mul (1 - M)⁻¹ (1 - M) i
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
    sum_one_apply_eq_one] at hsum
  have hrow' : ∀ l, 1 - θ ≤ ∑ j, (1 - M) l j := fun l => by
    simpa only [Matrix.sub_apply, Finset.sum_sub_distrib, sum_one_apply_eq_one] using
      sub_le_sub_left (hrow l) 1
  rw [le_div_iff₀ (sub_pos.mpr hθ), Finset.sum_mul]
  exact (Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (hrow' l) (hN i l)).trans_eq hsum.symm

/-- **Leontief inverse of a smaller input matrix.** Let `α` and `β` be `n × n` real matrices
with `0 ≤ β i j ≤ α i j` for all `i, j`. Let `θ < 1` and `ε ≥ 0` satisfy, for every row `i`,
`∑ j, α i j ≤ θ` and `∑ j, (α i j - β i j) ≤ ε`. Then `1 - α` and `1 - β` are invertible,
and with `A = (1 - α)⁻¹` and `B = (1 - β)⁻¹`, every row `i` satisfies
`∑ j, B i j ≥ ∑ j, A i j - ε / (1 - θ) ^ 2`.

The bounds are on row sums. In the cited application, row `i` indexes the producing industry and
column `j` its input supplier; `α i j` is the corresponding input elasticity.

Source: D. Acemoglu and P. D. Azar, "Endogenous production networks", Econometrica
88(1):33–82, 2020, https://doi.org/10.3982/ECTA15899, Appendix A, Lemma A2 and its proof,
within the proof of Theorem 6, pp. 74–75. -/
public theorem leontiefInverseSmaller_rowSum_ge
    (n : ℕ) (α β : Matrix (Fin n) (Fin n) ℝ) (θ ε : ℝ)
    (hβ0 : ∀ i j, 0 ≤ β i j)
    (hle : ∀ i j, β i j ≤ α i j)
    (hθ : θ < 1)
    (hα : ∀ i, ∑ j, α i j ≤ θ)
    (hε : 0 ≤ ε)
    (hdiff : ∀ i, ∑ j, (α i j - β i j) ≤ ε) :
    IsUnit (1 - α) ∧ IsUnit (1 - β) ∧
      ∀ i, ∑ j, (1 - β)⁻¹ i j ≥ ∑ j, (1 - α)⁻¹ i j - ε / (1 - θ) ^ 2
    := by
  have hα0 : ∀ i j, 0 ≤ α i j := fun i j => le_trans (hβ0 i j) (hle i j)
  have hαlt : ∀ i, ∑ j, α i j < 1 := fun i => lt_of_le_of_lt (hα i) hθ
  have hβsum : ∀ i, ∑ j, β i j ≤ θ := fun i =>
    le_trans (Finset.sum_le_sum fun j _ => hle i j) (hα i)
  have hβlt : ∀ i, ∑ j, β i j < 1 := fun i => lt_of_le_of_lt (hβsum i) hθ
  have hUα : IsUnit (1 - α) :=
    MathlibExt.Economics.InputOutput.isUnit_one_sub_of_rowSum_lt_one hα0 hαlt
  have hUβ : IsUnit (1 - β) :=
    MathlibExt.Economics.InputOutput.isUnit_one_sub_of_rowSum_lt_one hβ0 hβlt
  have hNα : ∀ i j, 0 ≤ (1 - α)⁻¹ i j :=
    MathlibExt.Economics.InputOutput.inv_one_sub_nonneg_of_rowSum_lt_one hα0 hαlt
  have hNβ : ∀ i j, 0 ≤ (1 - β)⁻¹ i j :=
    MathlibExt.Economics.InputOutput.inv_one_sub_nonneg_of_rowSum_lt_one hβ0 hβlt
  have hboundα : ∀ k, ∑ j, (1 - α)⁻¹ k j ≤ 1 / (1 - θ) :=
    fun k => rowSum_inv_one_sub_le n α θ hα hθ hUα hNα k
  have hboundβ : ∀ k, ∑ j, (1 - β)⁻¹ k j ≤ 1 / (1 - θ) :=
    fun k => rowSum_inv_one_sub_le n β θ hβsum hθ hUβ hNβ k
  refine ⟨hUα, hUβ, fun i => ?_⟩
  have hD0 : ∀ k l, 0 ≤ (α - β) k l := fun k l => sub_nonneg.mpr (hle k l)
  have hDsum : ∀ k, ∑ l, (α - β) k l ≤ ε := by
    intro k
    simpa using hdiff k
  have hpos : 0 < 1 - θ := by linarith
  have hSnonneg : 0 ≤ 1 / (1 - θ) := div_nonneg zero_le_one (le_of_lt hpos)
  have hid : (1 - α)⁻¹ - (1 - β)⁻¹ = (1 - α)⁻¹ * (α - β) * (1 - β)⁻¹ := by
    rw [Matrix.inv_sub_inv (iff_of_true hUα hUβ), sub_sub_sub_cancel_left]
  have hLHS : ∑ j, ((1 - α)⁻¹ - (1 - β)⁻¹) i j
      = ∑ j, (1 - α)⁻¹ i j - ∑ j, (1 - β)⁻¹ i j := by
    have hsub : ∀ j ∈ Finset.univ, ((1 - α)⁻¹ - (1 - β)⁻¹) i j
        = (1 - α)⁻¹ i j - (1 - β)⁻¹ i j := fun j _ => rfl
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
  have hinner_nonneg : ∀ l, 0 ≤ ((1 - α)⁻¹ * (α - β)) i l := by
    intro l
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hNα i k) (hD0 k l)
  have hswap : ∑ j, ((1 - α)⁻¹ * (α - β) * (1 - β)⁻¹) i j
      = ∑ l, ((1 - α)⁻¹ * (α - β)) i l * ∑ j, (1 - β)⁻¹ l j :=
    rowSum_mul ((1 - α)⁻¹ * (α - β)) (1 - β)⁻¹ i
  have houter : ∑ l, ((1 - α)⁻¹ * (α - β)) i l * ∑ j, (1 - β)⁻¹ l j
      ≤ ∑ l, ((1 - α)⁻¹ * (α - β)) i l * (1 / (1 - θ)) :=
    Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hboundβ l) (hinner_nonneg l)
  have hrearr : ∑ l, ((1 - α)⁻¹ * (α - β)) i l * (1 / (1 - θ))
      = ∑ k, (1 - α)⁻¹ i k * ((∑ l, (α - β) k l) * (1 / (1 - θ))) := by
    rw [← Finset.sum_mul, rowSum_mul (1 - α)⁻¹ (α - β) i, Finset.sum_mul]
    simp_rw [mul_assoc]
  have hmid : ∑ k, (1 - α)⁻¹ i k * ((∑ l, (α - β) k l) * (1 / (1 - θ)))
      ≤ ∑ k, (1 - α)⁻¹ i k * (ε * (1 / (1 - θ))) := by
    refine Finset.sum_le_sum fun k _ => ?_
    apply mul_le_mul_of_nonneg_left _ (hNα i k)
    exact mul_le_mul_of_nonneg_right (hDsum k) hSnonneg
  have hfact : ∑ k, (1 - α)⁻¹ i k * (ε * (1 / (1 - θ)))
      = (∑ k, (1 - α)⁻¹ i k) * (ε * (1 / (1 - θ))) :=
    (Finset.sum_mul _ _ _).symm
  have hclose : (∑ k, (1 - α)⁻¹ i k) * (ε * (1 / (1 - θ))) ≤ ε / (1 - θ) ^ 2 := by
    have hleS : (∑ k, (1 - α)⁻¹ i k) * (ε * (1 / (1 - θ)))
        ≤ (1 / (1 - θ)) * (ε * (1 / (1 - θ))) :=
      mul_le_mul_of_nonneg_right (hboundα i)
        (mul_nonneg hε hSnonneg)
    have heq : (1 / (1 - θ)) * (ε * (1 / (1 - θ))) = ε / (1 - θ) ^ 2 := by
      have hne : (1 - θ) ≠ 0 := ne_of_gt hpos
      field_simp
    rw [heq] at hleS
    exact hleS
  have hRHS : ∑ j, ((1 - α)⁻¹ * (α - β) * (1 - β)⁻¹) i j ≤ ε / (1 - θ) ^ 2 := by
    calc ∑ j, ((1 - α)⁻¹ * (α - β) * (1 - β)⁻¹) i j
        = ∑ l, ((1 - α)⁻¹ * (α - β)) i l * ∑ j, (1 - β)⁻¹ l j := hswap
      _ ≤ ∑ l, ((1 - α)⁻¹ * (α - β)) i l * (1 / (1 - θ)) := houter
      _ = ∑ k, (1 - α)⁻¹ i k * ((∑ l, (α - β) k l) * (1 / (1 - θ))) := hrearr
      _ ≤ ∑ k, (1 - α)⁻¹ i k * (ε * (1 / (1 - θ))) := hmid
      _ = (∑ k, (1 - α)⁻¹ i k) * (ε * (1 / (1 - θ))) := hfact
      _ ≤ ε / (1 - θ) ^ 2 := hclose
  have hmain : ∑ j, (1 - α)⁻¹ i j - ∑ j, (1 - β)⁻¹ i j ≤ ε / (1 - θ) ^ 2 := by
    rw [← hLHS, hid]
    exact hRHS
  linarith [hmain]

end MathlibExt.Economics.LeontiefInverseSmallerWanted
