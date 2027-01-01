/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ANOVA.NestedProjector

/-!
# Sums of squares for orthogonal models

When `U` and `V` are orthogonal, the increment from `U` to `U ⊔ V` is exactly `V`.
-/

public section

namespace ProbabilityTheory

/-- For orthogonal subspaces `U` and `V` of `ℝᴺ` (`N : ℕ`), the squared norm of the
orthogonal projection of any response `y` onto their sum is the sum of the squared norms
of its projections onto `U` and `V`. Oehlert assumes `N ≥ 1`; the statement for all `N : ℕ`
is proved here.

Source: [G. W. Oehlert, *A First Course in Design and Analysis of Experiments*
(App. A.4, pp. 571–572, 2010 PDF) (not read; unverified)][oehlert2000experiments]. -/
theorem sum_sq_orthogonal_subspaces {N : ℕ}
    {U V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (h : U ⟂ V) (y : EuclideanSpace ℝ (Fin N)) :
    ‖(U ⊔ V).starProjection y‖ ^ 2 = ‖U.starProjection y‖ ^ 2 + ‖V.starProjection y‖ ^ 2 := by
  have hinc : (U ⊔ V) ⊓ Uᗮ = V := by
    rw [sup_comm, sup_inf_assoc_of_le U h.ge, U.inf_orthogonal_eq_bot, sup_bot_eq]
  rw [sum_sq_split_nested U (U ⊔ V) le_sup_left y,
    ← increment_projection_eq U (U ⊔ V) le_sup_left y]
  simp only [hinc]

end ProbabilityTheory
