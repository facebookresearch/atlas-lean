/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.HopfBifurcationFinThree
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `MathlibExt.Analysis.ODE.HopfBifurcationFinThree`

The linear family `x' = A(μ) x` with `A(μ)` the matrix with rows `(μ, -1, 0)`, `(1, μ, 0)` and
`(0, 0, -1)` has the eigenvalues `μ ± i` and `-1`. Its characteristic polynomial has
`Ψ₁(μ) = 1 - 2μ`, `Ψ₂(μ) = (1 - μ)²` and `Ψ₃(μ) = 1 + μ²`, so at `μ₀ = 0` the hypotheses of
`hopf_bifurcation_fin_three` hold with `Ψ₁ = Ψ₂ = Ψ₃ = 1` and `(Ψ₁ Ψ₂ - Ψ₃)'(0) = -4`, and the
theorem gives nonconstant periodic solutions near the origin with periods near `2π`.
-/

@[expose] public section

open Filter Topology Matrix MathlibExt.Analysis.ODE.HopfBifurcationFinThree

namespace MathlibExtTest.Analysis.ODE.HopfBifurcationFinThree

/-- **A linear family with a pair of eigenvalues `μ ± i`.** The field `x ↦ A(μ) x`, with rows
`(μ, -1, 0)`, `(1, μ, 0)` and `(0, 0, -1)`.

Source: test value chosen here. -/
noncomputable def field (μ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![μ * x 0 - x 1, x 0 + μ * x 1, -x 2]

/-- **The matrix of the linear family.** The matrix `A(μ)` with rows `(μ, -1, 0)`, `(1, μ, 0)`
and `(0, 0, -1)`.

Source: test value chosen here. -/
noncomputable def mat (μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![μ, -1, 0; 1, μ, 0; 0, 0, -1]

/-- **The linear family is its own linearization.** `field μ` is the linear map of `mat μ`.

Source: test fact, by evaluation. -/
theorem field_eq (μ : ℝ) :
    field μ = LinearMap.toContinuousLinearMap (Matrix.toLin' (mat μ)) := by
  funext x
  ext i
  fin_cases i <;> simp [field, mat, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- **The characteristic polynomial of the linear family.** The characteristic polynomial of
`mat μ` is `λ³ + (1 - 2μ) λ² + (1 - μ)² λ + (1 + μ²)`.

Source: test fact, from `Matrix.charpoly_coeff_fin_three`. -/
theorem charpoly_coeff_mat (μ : ℝ) : (mat μ).charpoly.coeff 2 = 1 - 2 * μ ∧
    (mat μ).charpoly.coeff 1 = (1 - μ) ^ 2 ∧ (mat μ).charpoly.coeff 0 = 1 + μ ^ 2 := by
  obtain ⟨h2, h1, h0⟩ := charpoly_coeff_fin_three (mat μ)
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, trace_fin_three]; simp [mat]; ring
  · rw [h1]; simp [mat]; ring
  · rw [h0, det_fin_three]; simp [mat]; ring

-- The family `x' = A(μ) x` has nonconstant periodic solutions near the origin, with periods near
-- `2π`, at parameters near `0`.
example : ∀ ε > 0, ∃ μ T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |μ| < ε ∧ 0 < T ∧
    |T - 2 * Real.pi| < ε ∧ (∀ t, HasDerivAt γ (field μ (γ t)) t) ∧
    (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) 0 < ε := by
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => field q.1 q.2) Set.univ := by
    refine (contDiff_pi.2 fun i => ?_).contDiffOn
    fin_cases i <;> simp only [field] <;> simp <;> fun_prop
  have hJ : ∀ q ∈ (Set.univ : Set (ℝ × (Fin 3 → ℝ))), HasFDerivAt (field q.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' ((fun μ (_ : Fin 3 → ℝ) => mat μ) q.1 q.2)))
      q.2 := fun q _ => by
    rw [field_eq]; exact ContinuousLinearMap.hasFDerivAt _
  have hJc : ∀ i j, ContDiffOn ℝ 1
      (fun q : ℝ × (Fin 3 → ℝ) => (fun μ (_ : Fin 3 → ℝ) => mat μ) q.1 q.2 i j) Set.univ := by
    intro i j
    refine ContDiff.contDiffOn ?_
    fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop
  have hc := charpoly_coeff_mat 0
  have htrans : HasDerivAt (fun k => (mat k).charpoly.coeff 2 * (mat k).charpoly.coeff 1 -
      (mat k).charpoly.coeff 0) (-4) 0 := by
    have e : (fun k => (mat k).charpoly.coeff 2 * (mat k).charpoly.coeff 1 -
        (mat k).charpoly.coeff 0) = fun k => -2 * k ^ 3 + 4 * k ^ 2 + -4 * k := by
      funext k
      obtain ⟨h2, h1, h0⟩ := charpoly_coeff_mat k
      rw [h2, h1, h0]
      ring
    rw [e]
    have := (((hasDerivAt_pow 3 (0 : ℝ)).const_mul (-2)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4)).add ((hasDerivAt_id (0 : ℝ)).const_mul (-4))
    convert this using 1
    · funext k; simp
    · norm_num
  intro ε hε
  obtain ⟨μ, T, γ, hμ, hT, hTε, hγ, hper, hnc, hd⟩ := hopf_bifurcation_fin_three
    (F := field) (J := fun μ _ => mat μ) (e := fun _ => 0) isOpen_univ hF hJ hJc
    (Set.mem_univ _) (Eventually.of_forall fun k => by simp [field]) continuousAt_const
    (by rw [hc.1]; norm_num) (by rw [hc.2.1]; norm_num)
    (by rw [hc.1, hc.2.1, hc.2.2]; norm_num) (by norm_num : (-4 : ℝ) ≠ 0) htrans ε hε
  refine ⟨μ, T, γ, by simpa using hμ, hT, ?_, hγ, hper, hnc, hd⟩
  rwa [hc.2.1, show ((1 : ℝ) - 0) ^ 2 = 1 by norm_num, Real.sqrt_one, div_one] at hTε

end MathlibExtTest.Analysis.ODE.HopfBifurcationFinThree
