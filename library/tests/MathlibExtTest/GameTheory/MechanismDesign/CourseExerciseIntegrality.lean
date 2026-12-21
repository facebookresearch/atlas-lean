/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesExact
meta import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesExact
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Course exercise 7.3: zero–one data and fractional vertices

Exercise 7.3 of the automated mechanism design course answers the claim "vertices of a polytope
with 0/1 data are integral, so randomization never helps" with three facts:

* (i) the zero–one system `x + y = 1`, `y + z = 1`, `z + x = 1` has exactly one real solution,
  `(1/2, 1/2, 1/2)` (`ex7_3_system_iff`). Its solution set is that single point, which is
  therefore its only extreme point and is not integral; the coefficient matrix has determinant
  `2`, so it is not totally unimodular (`ex7_3_fractional_vertex`);
* (ii) the compiled dominant-strategy incentive rows of the week-7 instance `gapI` contain
  coefficients of magnitude `2` and `3` (`ex7_3_incentive_rows`);
* (iii) the payment-free lottery strictly beats every feasible binary payment-free rule, which is
  `MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap.strict_gap`.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CourseExerciseIntegrality

open Matrix MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics
open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesExact (dsicIR rL rH)

/-! ### (i) A zero–one system whose only solution is fractional -/

/-- Coefficient matrix of the system `x + y = 1`, `y + z = 1`, `z + x = 1`. -/
def triangle : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1; 1, 0, 1]

/-- **Exercise 7.3 (i).** Over `ℝ`, `x + y = 1`, `y + z = 1` and `z + x = 1` hold exactly when
`x = y = z = 1/2`: that point is a solution, and it is the only one. -/
theorem ex7_3_system_iff (x y z : ℝ) :
    x + y = 1 ∧ y + z = 1 ∧ z + x = 1 ↔ x = 1 / 2 ∧ y = 1 / 2 ∧ z = 1 / 2 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **Exercise 7.3 (i), vertices.** Every entry of `triangle` is `0` or `1`. The real solution
set of `triangle *ᵥ v = 1` is the single point `(1/2, 1/2, 1/2)`, so that point is its only
extreme point, and no coordinate of an extreme point is an integer. `triangle` has determinant
`2`, so it is not totally unimodular. -/
theorem ex7_3_fractional_vertex :
    (∀ i j, triangle i j = 0 ∨ triangle i j = 1) ∧
      {v : Fin 3 → ℝ | triangle *ᵥ v = fun _ => 1} = {fun _ => 1 / 2} ∧
      Set.extremePoints ℝ {v : Fin 3 → ℝ | triangle *ᵥ v = fun _ => 1} = {fun _ => 1 / 2} ∧
      (∀ v ∈ Set.extremePoints ℝ {v : Fin 3 → ℝ | triangle *ᵥ v = fun _ => 1},
        ∀ i, ∀ n : ℤ, v i ≠ n) ∧
      triangle.det = 2 ∧ ¬ triangle.IsTotallyUnimodular := by
  have hS : {v : Fin 3 → ℝ | triangle *ᵥ v = fun _ => 1} = {fun _ => 1 / 2} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 : v 0 + v 1 = 1 := by
        simpa [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 0
      have h1 : v 1 + v 2 = 1 := by
        simpa [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 1
      have h2 : v 0 + v 2 = 1 := by
        simpa [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 2
      obtain ⟨e0, e1, e2⟩ := (ex7_3_system_iff (v 0) (v 1) (v 2)).1 ⟨h0, h1, by linarith⟩
      funext i
      fin_cases i
      exacts [e0, e1, e2]
    · rintro rfl
      funext i
      fin_cases i <;> simp [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hdet : triangle.det = 2 := by
    simp [triangle, Matrix.det_fin_three]
    norm_num
  refine ⟨fun i j => ?_, hS, by rw [hS, extremePoints_singleton], ?_, hdet, fun hA => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [triangle]
  · rw [hS, extremePoints_singleton]
    rintro v rfl i n h
    have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    have : 2 * n = 1 := by exact_mod_cast h2
    omega
  · obtain ⟨s, hs⟩ := hA 3 id id Function.injective_id Function.injective_id
    rw [Matrix.submatrix_id_id, hdet] at hs
    cases s <;> norm_num at hs

/-! ### (ii) Coefficients of the week-7 incentive rows -/

/-- The compiled dominant-strategy row in which type `L` reports `H`. -/
abbrev rowLtoH : Row T1 (Fin 3) := .inr (.inr (.inr (.inl ⟨0, rL, 1⟩)))

/-- The compiled dominant-strategy row in which type `H` reports `L`. -/
abbrev rowHtoL : Row T1 (Fin 3) := .inr (.inr (.inr (.inl ⟨0, rH, 0⟩)))

/-- **Exercise 7.3 (ii).** In the compiled program of the week-7 instance `gapI` (outcomes
`A, B, C` are `0, 1, 2`; `u_L = (3, 2, 0)`, `u_H = (3, 1, 0)`), the row `rowLtoH` evaluates
type `L`'s gain from reporting `H`. Its cells are `3, 2, 0` on the allocation columns `(H, A)`,
`(H, B)`, `(H, C)` of the report and `-3, -2, 0` on the truthful columns `(L, ·)`; on the charge
columns it has `-1` at `t_H⁺`, `1` at `t_H⁻`, `1` at `t_L⁺` and `-1` at `t_L⁻`. The row
`rowHtoL` (type `H` reports `L`) has `3, 1, 0` on `(L, ·)`, `-3, -1, 0` on `(H, ·)` and the
opposite charge signs. These cells cover every column, and include coefficients of magnitude
`2` and `3`. -/
theorem ex7_3_incentive_rows :
    (∀ x, (matrix dsicIR gapI *ᵥ x) rowLtoH =
      utility gapI (decodeQ x) (decodeT x) 0 0 rH - utility gapI (decodeQ x) (decodeT x) 0 0 rL) ∧
      (∀ o, matrix dsicIR gapI rowLtoH (.inl (rH, o)) = ![3, 2, 0] o ∧
        matrix dsicIR gapI rowLtoH (.inl (rL, o)) = ![-3, -2, 0] o) ∧
      matrix dsicIR gapI rowLtoH (.inr (.inl (rH, 0))) = -1 ∧
      matrix dsicIR gapI rowLtoH (.inr (.inr (rH, 0))) = 1 ∧
      matrix dsicIR gapI rowLtoH (.inr (.inl (rL, 0))) = 1 ∧
      matrix dsicIR gapI rowLtoH (.inr (.inr (rL, 0))) = -1 ∧
      (∀ x, (matrix dsicIR gapI *ᵥ x) rowHtoL =
        utility gapI (decodeQ x) (decodeT x) 0 1 rL - utility gapI (decodeQ x) (decodeT x) 0 1 rH) ∧
      (∀ o, matrix dsicIR gapI rowHtoL (.inl (rL, o)) = ![3, 1, 0] o ∧
        matrix dsicIR gapI rowHtoL (.inl (rH, o)) = ![-3, -1, 0] o) ∧
      matrix dsicIR gapI rowHtoL (.inr (.inl (rL, 0))) = -1 ∧
      matrix dsicIR gapI rowHtoL (.inr (.inr (rL, 0))) = 1 ∧
      matrix dsicIR gapI rowHtoL (.inr (.inl (rH, 0))) = 1 ∧
      matrix dsicIR gapI rowHtoL (.inr (.inr (rH, 0))) = -1 := by
  have hupd (r : Profile T1) (θ : Fin 2) : Function.update r 0 θ = fun _ => θ :=
    Function.update_eq_const_of_subsingleton 0 θ r
  have hL (x : Col T1 (Fin 3) → ℚ) : (matrix dsicIR gapI *ᵥ x) rowLtoH =
      utility gapI (decodeQ x) (decodeT x) 0 0 rH -
        utility gapI (decodeQ x) (decodeT x) 0 0 rL := by
    rw [matrix_mulVec_apply, rowCoeff_dotProduct_dsic, hupd]
    rfl
  have hH (x : Col T1 (Fin 3) → ℚ) : (matrix dsicIR gapI *ᵥ x) rowHtoL =
      utility gapI (decodeQ x) (decodeT x) 0 1 rL -
        utility gapI (decodeQ x) (decodeT x) 0 1 rH := by
    rw [matrix_mulVec_apply, rowCoeff_dotProduct_dsic, hupd]
    rfl
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_, hH, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end MathlibExtTest.GameTheory.MechanismDesign.CourseExerciseIntegrality
