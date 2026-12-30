/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-!
# Increments of a symmetric quadratic function

For a symmetric real array `A` on `Fin k`, write `E(v) = vᵀAv/2 - Nᵀv`. At any `v` the increment
in direction `d` has linear part `dᵀ(Av - N)` and quadratic part `dᵀAd/2`. Neither positive
definiteness nor nonnegativity of the vectors is required.
-/

@[expose] public section

namespace Matrix

/-- For a symmetric real array `A` and arbitrary finite vectors `N`, `v`, `d`, the function
`E(v) = vᵀAv/2 - Nᵀv` satisfies `2 * (E(v+d) - E(v)) = dᵀAd + 2dᵀ(Av - N)`. -/
theorem quadratic_increment_of_symmetric {k : ℕ} (A : Fin k → Fin k → ℝ) (N v d : Fin k → ℝ)
    (hA : ∀ i j, A i j = A j i) :
    let E (n : Fin k → ℝ) := (∑ i, ∑ j, n i * A i j * n j) / 2 - ∑ i, N i * n i
    2 * (E (v + d) - E v) = (∑ i, ∑ j, d i * A i j * d j) +
      2 * ∑ i, d i * ((∑ j, A i j * v j) - N i) := by
  have hcross : (∑ i, ∑ j, v i * A i j * d j) = ∑ i, ∑ j, d i * A i j * v j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    ring
  have hentry (i j : Fin k) : (v i + d i) * A i j * (v j + d j) =
      v i * A i j * v j + v i * A i j * d j + d i * A i j * v j + d i * A i j * d j := by ring
  have hlinear : (∑ i, d i * ((∑ j, A i j * v j) - N i)) =
      (∑ i, ∑ j, d i * A i j * v j) - ∑ i, N i * d i := by
    simp only [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.sum_sub_distrib, mul_comm (N _) (d _)]
  dsimp only [Pi.add_apply]
  rw [hlinear]
  simp only [hentry, mul_add, Finset.sum_add_distrib, hcross]
  ring

end Matrix
