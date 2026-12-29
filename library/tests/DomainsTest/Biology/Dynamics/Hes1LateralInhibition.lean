/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.Hes1LateralInhibition

/-! # Checks for the reduced and five-variable Hes1 models -/

namespace Domains.Biology.Dynamics.Hes1LateralInhibition

/-! ### An unstable parameter set: $a = 15/16$, $b = 48$, $k = h = 2$, $v = 1$ -/

-- Here `x₀ = 1/4`, `f x₀ = 1`, `g x₀ = 1/4`, `f' x₀ = -1/2`, `g' x₀ = -3/2` and
-- `f x₀ * g' x₀ - f' x₀ * g x₀ = -11/8`.

-- `1 / 4` solves the scalar fixed-point equation.
example : hes1G 48 2 (1 / 4) * hes1F (15 / 16) 2 (1 / 4) = 1 / 4 := by
  norm_num [hes1F, hes1G]

-- For these parameters the scalar fixed-point equation has the unique nonnegative solution
-- `1 / 4`.
example (x : ℝ) (hx : 0 ≤ x) (hfix : hes1G 48 2 x * hes1F (15 / 16) 2 x = x) : x = 1 / 4 := by
  obtain ⟨x₀, -, -, huniq⟩ :=
    existsUnique_homogeneous_stationary (a := 15 / 16) (b := 48) (k := 2) (h := 2)
      (by norm_num) (by norm_num)
  rw [huniq x hx hfix, ← huniq (1 / 4) (by norm_num) (by norm_num [hes1F, hes1G])]

-- The derivatives at `x₀ = 1/4`.
example : deriv (hes1F (15 / 16) 2) (1 / 4) = -1 / 2 ∧ deriv (hes1G 48 2) (1 / 4) = -3 / 2 := by
  constructor
  · rw [(hasDerivAt_hes1F (by norm_num) (by norm_num)).deriv]
    norm_num
  · rw [(hasDerivAt_hes1G (by norm_num) (by norm_num)).deriv]
    norm_num

private theorem stationary_unstable :
    twoCellField (15 / 16) 48 1 2 2 ![1 / 4, 1 / 4, 1 / 4, 1 / 4] = 0 :=
  (twoCellField_eq_zero_iff one_ne_zero).2 ⟨by norm_num [hes1G], by norm_num [hes1F]⟩

-- At `(1/4, 1/4, 1/4, 1/4)` the Jacobian of the two-cell field has an eigenvalue with positive
-- real part.
example : ∃ μ ∈ spectrum ℂ ((LinearMap.toMatrix' (fderiv ℝ (twoCellField (15 / 16) 48 1 2 2)
    ![1 / 4, 1 / 4, 1 / 4, 1 / 4] : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)).map (algebraMap ℝ ℂ)),
      0 < μ.re := by
  refine (twoCell_unstable_iff (by norm_num) (by norm_num) one_pos (by norm_num)
    stationary_unstable).2 ?_
  rw [(hasDerivAt_hes1F (by norm_num) (by norm_num)).deriv,
    (hasDerivAt_hes1G (by norm_num) (by norm_num)).deriv]
  norm_num [hes1F, hes1G]

/-! ### A parameter set without instability: $a = 1/4$, $b = 12$, $k = h = 2$, $v = 1$ -/

-- Here `x₀ = 1/2`, `f x₀ = 2`, `g x₀ = 1/4`, `f' x₀ = -4`, `g' x₀ = -3/4` and
-- `f x₀ * g' x₀ - f' x₀ * g x₀ = -1/2`.

private theorem stationary_stable :
    twoCellField (1 / 4) 12 1 2 2 ![1 / 2, 1 / 4, 1 / 2, 1 / 4] = 0 :=
  (twoCellField_eq_zero_iff one_ne_zero).2 ⟨by norm_num [hes1G], by norm_num [hes1F]⟩

-- At `(1/2, 1/4, 1/2, 1/4)` the Jacobian of the two-cell field has no eigenvalue with positive
-- real part.
example : ¬ ∃ μ ∈ spectrum ℂ ((LinearMap.toMatrix' (fderiv ℝ (twoCellField (1 / 4) 12 1 2 2)
    ![1 / 2, 1 / 4, 1 / 2, 1 / 4] : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)).map (algebraMap ℝ ℂ)),
      0 < μ.re := by
  rw [twoCell_unstable_iff (by norm_num) (by norm_num) one_pos (by norm_num) stationary_stable,
    (hasDerivAt_hes1F (by norm_num) (by norm_num)).deriv,
    (hasDerivAt_hes1G (by norm_num) (by norm_num)).deriv]
  norm_num [hes1F, hes1G]

/-! ### The five-variable model -/

-- Parameters `α = (1, 2, 1, 1, 1)`, every `μ i = 1`, `K_M = K_n = 1/2`, `k = h = 1` and `M₀ = 1`.
-- For them `a = 1/2` and `b = 2`, the scalar fixed-point equation has the solution `1/2`, and the
-- stationary state is `(D, N, M, P, n) = (1/2, 1, 1/2, 1/2, 1/2)`.

private theorem full_stationary :
    fullCellField ![1, 2, 1, 1, 1] (fun _ => 1) (1 / 2) (1 / 2) 1 1 (1 / 2)
      ![1 / 2, 1, 1 / 2, 1 / 2, 1 / 2] = 0 := by
  funext i
  fin_cases i <;> norm_num [fullCellField]

-- Every nonnegative stationary state of the homogeneous five-variable model at these parameters
-- is `(1/2, 1, 1/2, 1/2, 1/2)`.
example (t : Fin 5 → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hstat : fullCellField ![1, 2, 1, 1, 1] (fun _ => 1) (1 / 2) (1 / 2) 1 1 (t 0) t = 0) :
    t = ![1 / 2, 1, 1 / 2, 1 / 2, 1 / 2] := by
  obtain ⟨s, -, -, huniq⟩ := fullCellField_homogeneous_stationary (α := ![1, 2, 1, 1, 1])
    (μ := fun _ => 1) (KM := 1 / 2) (Kn := 1 / 2) (M₀ := 1) (k := 1) (h := 1)
    (by intro i; fin_cases i <;> norm_num) (fun _ => one_pos) (by norm_num) (by norm_num) one_pos
    (by norm_num)
  rw [huniq t ht hstat, ← huniq _ (by intro i; fin_cases i <;> norm_num) full_stationary]

-- For `a = 1/2`, `b = 2` and `k = h = 1`, `1/2` solves the scalar fixed-point equation.
example : hes1G 2 1 (1 / 2) * hes1F (1 / 2) 1 (1 / 2) = 1 / 2 := by
  norm_num [hes1F, hes1G]

end Domains.Biology.Dynamics.Hes1LateralInhibition
