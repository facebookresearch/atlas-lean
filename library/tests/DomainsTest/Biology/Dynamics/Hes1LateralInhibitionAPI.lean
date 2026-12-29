/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.Hes1LateralInhibition

/-! # Checks of the Hes1 lateral-inhibition module through its public lemmas

These examples import the module without `import all`. They use the five definitions only through
`hes1F_apply`, `hes1G_apply`, `cellField_apply`, `twoCellField_apply` and `fullCellField_apply`,
together with the module's theorems. -/

namespace Domains.Biology.Dynamics.Hes1LateralInhibition

/-! ### The reduced model at $a = 15/16$, $b = 48$, $k = h = 2$, $v = 1$ -/

-- Every nonnegative solution of the scalar fixed-point equation is `1 / 4`.
example (x : ℝ) (hx : 0 ≤ x) (hfix : hes1G 48 2 x * hes1F (15 / 16) 2 x = x) : x = 1 / 4 := by
  obtain ⟨x₀, -, -, huniq⟩ :=
    existsUnique_homogeneous_stationary (a := 15 / 16) (b := 48) (k := 2) (h := 2)
      (by norm_num) (by norm_num)
  have h14 : hes1G 48 2 (1 / 4) * hes1F (15 / 16) 2 (1 / 4) = 1 / 4 := by
    rw [hes1G_apply, hes1F_apply]
    norm_num
  rw [huniq x hx hfix, ← huniq (1 / 4) (by norm_num) h14]

-- `(1/4, 1/4, 1/4, 1/4)` is a zero of the two-cell field, checked componentwise.
private theorem api_zero_of_unstable :
    twoCellField (15 / 16) 48 1 2 2 ![1 / 4, 1 / 4, 1 / 4, 1 / 4] = 0 := by
  simp only [twoCellField_apply, hes1F_apply, hes1G_apply]
  ext i
  fin_cases i <;> norm_num

-- At `(1/4, 1/4, 1/4, 1/4)` the Jacobian of the two-cell field has an eigenvalue with positive
-- real part.
example : ∃ μ ∈ spectrum ℂ ((LinearMap.toMatrix' (fderiv ℝ (twoCellField (15 / 16) 48 1 2 2)
    ![1 / 4, 1 / 4, 1 / 4, 1 / 4] : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)).map (algebraMap ℝ ℂ)),
      0 < μ.re := by
  refine (twoCell_unstable_iff (by norm_num) (by norm_num) one_pos (by norm_num)
    api_zero_of_unstable).2 ?_
  rw [(hasDerivAt_hes1F (by norm_num) (by norm_num)).deriv,
    (hasDerivAt_hes1G (by norm_num) (by norm_num)).deriv, hes1F_apply, hes1G_apply]
  norm_num

/-! ### The reduced model at $a = 1/4$, $b = 12$, $k = h = 2$, $v = 1$ -/

-- `(1/2, 1/4, 1/2, 1/4)` is a zero of the two-cell field, checked through the stationarity
-- conditions `y = g x` and `y * f x = x`.
private theorem api_zero_of_stable :
    twoCellField (1 / 4) 12 1 2 2 ![1 / 2, 1 / 4, 1 / 2, 1 / 4] = 0 := by
  refine (twoCellField_eq_zero_iff one_ne_zero).2 ⟨?_, ?_⟩
  · rw [hes1G_apply]
    norm_num
  · rw [hes1F_apply]
    norm_num

-- At `(1/2, 1/4, 1/2, 1/4)` the Jacobian of the two-cell field has no eigenvalue with positive
-- real part.
example : ¬ ∃ μ ∈ spectrum ℂ ((LinearMap.toMatrix' (fderiv ℝ (twoCellField (1 / 4) 12 1 2 2)
    ![1 / 2, 1 / 4, 1 / 2, 1 / 4] : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)).map (algebraMap ℝ ℂ)),
      0 < μ.re := by
  rw [twoCell_unstable_iff (by norm_num) (by norm_num) one_pos (by norm_num) api_zero_of_stable,
    (hasDerivAt_hes1F (by norm_num) (by norm_num)).deriv,
    (hasDerivAt_hes1G (by norm_num) (by norm_num)).deriv, hes1F_apply, hes1G_apply]
  norm_num

/-! ### One cell of the reduced model -/

-- At `a = b = v = 1`, `k = h = 1`, with incoming signal `1` and state `(0, 1)`, the velocity is
-- `(1, 0)`.
example : cellField 1 1 1 1 1 1 0 1 = (1, 0) := by
  rw [cellField_apply, hes1F_apply, hes1G_apply]
  norm_num

/-! ### The five-variable model -/

-- Parameters `α = (1, 2, 1, 1, 1)`, every `μ i = 1`, `K_M = K_n = 1/2` and `k = h = 1`: the
-- state `(1/2, 1, 1/2, 1/2, 1/2)` with its own Dll1 signal `1/2` is stationary, checked
-- componentwise.
private theorem api_full_zero :
    fullCellField ![1, 2, 1, 1, 1] (fun _ => 1) (1 / 2) (1 / 2) 1 1 (1 / 2)
      ![1 / 2, 1, 1 / 2, 1 / 2, 1 / 2] = 0 := by
  rw [fullCellField_apply]
  ext i
  fin_cases i <;> norm_num

-- For the same parameters and `M₀ = 1`, every nonnegative stationary state of the homogeneous
-- five-variable model is `(1/2, 1, 1/2, 1/2, 1/2)`.
example (t : Fin 5 → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hstat : fullCellField ![1, 2, 1, 1, 1] (fun _ => 1) (1 / 2) (1 / 2) 1 1 (t 0) t = 0) :
    t = ![1 / 2, 1, 1 / 2, 1 / 2, 1 / 2] := by
  obtain ⟨s, -, -, huniq⟩ := fullCellField_homogeneous_stationary (α := ![1, 2, 1, 1, 1])
    (μ := fun _ => 1) (KM := 1 / 2) (Kn := 1 / 2) (M₀ := 1) (k := 1) (h := 1)
    (by intro i; fin_cases i <;> norm_num) (fun _ => one_pos) (by norm_num) (by norm_num) one_pos
    (by norm_num)
  rw [huniq t ht hstat,
    ← huniq ![1 / 2, 1, 1 / 2, 1 / 2, 1 / 2] (by intro i; fin_cases i <;> norm_num) api_full_zero]

end Domains.Biology.Dynamics.Hes1LateralInhibition
