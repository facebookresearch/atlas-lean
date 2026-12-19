/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal row factorization

Every finite real matrix $A$ factors as $A = C H$, where the rows of $H$ form an orthonormal
basis of the row space of $A$. There are exactly $\operatorname{rank}(A)$ such rows, and the rows
of $C$ contain the coordinates of the rows of $A$ in that basis. The zero matrix uses no rows
in $H$.

Applied to a product $\Gamma G$, this chooses $\operatorname{rank}(\Gamma G)$ row directions.
The domain-specific surrogate-variable statement is already formalized separately as
`Domains.Biology.Omics.SurrogateVariableModel.exists_surrogateVariables`.
-/

@[expose] public section

namespace Matrix

variable {m n : Type*} [Finite m] [Fintype n]

/-- **Rank-sized orthonormal row factorization.** Every finite real matrix $A$ of rank $r$ can
be written $A = C H$ with $C$ having $r$ columns and $H$ having $r$ rows. The rows of $H$ have
unit norm and are pairwise orthogonal: $H H^{\mathsf T} = I_r$. The statement includes $r=0$,
when the product has an empty summation index. Pass `rfl` to use the rank of $A$ directly, or a
rank equality to index the factors by a known dimension. -/
theorem exists_orthonormal_row_factorization (A : Matrix m n ℝ) {r : ℕ} (hrank : A.rank = r) :
    ∃ (C : Matrix m (Fin r) ℝ) (H : Matrix (Fin r) n ℝ),
      A = C * H ∧ H * Hᵀ = 1 := by
  subst r
  classical
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  let S : Submodule ℝ (EuclideanSpace ℝ n) :=
    (Submodule.span ℝ (Set.range A.row)).map e.symm.toLinearMap
  have hr : Module.finrank ℝ S = A.rank := by
    rw [A.rank_eq_finrank_span_row]
    exact e.symm.finrank_map_eq _
  let b : OrthonormalBasis (Fin A.rank) ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (finCongr hr)
  let row (i : m) : S := ⟨e.symm (A.row i),
    Submodule.mem_map.mpr ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩⟩
  let H : Matrix (Fin A.rank) n ℝ := fun k j => e (b k).val j
  let C : Matrix m (Fin A.rank) ℝ := fun i k => b.repr (row i) k
  refine ⟨C, H, ?_, ?_⟩
  · ext i j
    let coord : S →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (e.toLinearMap.comp S.subtype)
    have h := congrArg coord (b.sum_repr (row i))
    rw [map_sum] at h
    rw [Matrix.mul_apply]
    simpa only [map_smul, smul_eq_mul, coord, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearEquiv.coe_coe, Submodule.subtype_apply, row, LinearEquiv.apply_symm_apply, Matrix.row,
      C, H] using h.symm
  · ext i j
    have hij := b.inner_eq_ite j i
    change inner ℝ (WithLp.toLp 2 (H j)) (WithLp.toLp 2 (H i)) = _ at hij
    rw [inner_matrix_row_row] at hij
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.one_apply,
      eq_comm] using hij

end Matrix
