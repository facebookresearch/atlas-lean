/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Projection sums of squares in orthogonal directions

In the identity design, each nonzero coefficient vector defines a line. The squared
length of the projection onto that line gives the contribution of the corresponding
linear combination to the sum of squares.
-/

namespace ProbabilityTheory

open scoped RealInnerProductSpace

/-- **Projection sum of squares in orthogonal directions.** For `1 ≤ q ≤ d`, let `U` be the span
of `q` nonzero, pairwise orthogonal vectors `u i` in real Euclidean space of dimension `d`.
For every response `z`, the squared norm of its orthogonal projection onto `U` equals the inner
product of that projection with `z`. Both equal the sum of `⟪u i, z⟫² / ‖u i‖²` over the directions.

The lengths may vary and `U` may be a proper subspace. The bounds `_hq` and `_hqd` record the
model's dimension convention. The projection calculation itself needs neither bound.

Source: [D. Nettleton, *Orthogonal Linear Combinations, Contrasts, and Additional Partitioning
of ANOVA Sums of Squares* (Statistics 510, notes 9, slides 3, 5–6)][nettleton2019orthogonal]
gives the partition for linear combinations, used here with the identity design.
[D. Nettleton, *Some Key Linear Models Results* (Statistics 510, notes 2,
slides 5 and 9)][nettleton2019linear] gives the projection and normal-equation formulas. -/
public theorem sum_sq_orthogonal_directions {q d : ℕ} (_hq : 1 ≤ q) (_hqd : q ≤ d)
    (u : Fin q → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, u i ≠ 0)
    (horth : Pairwise fun i j => ⟪u i, u j⟫ = 0) (z : EuclideanSpace ℝ (Fin d)) :
    let U := Submodule.span ℝ (Set.range u)
    ‖U.starProjection z‖ ^ 2 = ⟪U.starProjection z, z⟫ ∧
      ⟪U.starProjection z, z⟫ = ∑ i, ⟪u i, z⟫ ^ 2 / ‖u i‖ ^ 2 := by
  intro U
  refine ⟨(U.re_inner_starProjection_eq_normSq z).symm, ?_⟩
  have hp : U.starProjection z = ∑ i, (⟪u i, z⟫ / ‖u i‖ ^ 2) • u i := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    · unfold U
      rw [Submodule.span_range_eq_iSup, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro i
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_sum,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu i))), sub_self]
      · intro j _ hji
        rw [real_inner_smul_right, horth hji.symm, mul_zero]
  rw [hp, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, div_mul_eq_mul_div₀, ← sq]

end ProbabilityTheory
