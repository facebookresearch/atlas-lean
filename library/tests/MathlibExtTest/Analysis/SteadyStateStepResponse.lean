/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SteadyStateStepResponse

@[expose] public section

namespace MathlibExtTest.Analysis.SteadyStateStepResponse

open Filter
open scoped Matrix Topology

/-- Concrete stable state matrix. -/
private def A : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • 1

/-- Concrete input matrix. -/
private def B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]

/-- Concrete output matrix. -/
private def C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

/-- Concrete feedthrough matrix. -/
private def D : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Concrete constant input. -/
private def u : Fin 1 → ℝ := ![2]

/-- Concrete initial state. -/
private def x₀ : Fin 2 → ℝ := ![5, 7]

/-- The scalar matrix `-2 • 1` in dimension two is Hurwitz. -/
private theorem hurwitz_neg_two : A.IsHurwitz :=
  Matrix.isHurwitz_smul_one (show (-2 : ℝ) < 0 by norm_num)

/-- The Hurwitz matrix `-2 • 1` is invertible. -/
example : IsUnit A := by
  obtain ⟨hu, -, -⟩ :=
    ControlTheory.SteadyStateStep.solution_and_dc_gain A B C D hurwitz_neg_two u
  exact hu

/-- The transfer matrix at zero on the concrete instance. -/
example : C * ((0 : ℝ) • 1 - A)⁻¹ * B + D = D - C * A⁻¹ * B := by
  obtain ⟨-, hW, -⟩ :=
    ControlTheory.SteadyStateStep.solution_and_dc_gain A B C D hurwitz_neg_two u
  exact hW

/-- The closed-form trajectory starts at the initial state. -/
example : (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) -
    A⁻¹ *ᵥ (B *ᵥ u)) 0 = x₀ := by
  obtain ⟨-, -, htraj⟩ :=
    ControlTheory.SteadyStateStep.solution_and_dc_gain A B C D hurwitz_neg_two u
  obtain ⟨h0, -, -, -⟩ := htraj x₀
  exact h0

/-- The closed-form trajectory satisfies the constant-input equation. -/
example : ∀ t : ℝ, HasDerivAt
    (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u))
    (A *ᵥ ((fun s : ℝ => NormedSpace.exp (s • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) -
      A⁻¹ *ᵥ (B *ᵥ u)) t) + B *ᵥ u) t := by
  obtain ⟨-, -, htraj⟩ :=
    ControlTheory.SteadyStateStep.solution_and_dc_gain A B C D hurwitz_neg_two u
  obtain ⟨-, hode, -, -⟩ := htraj x₀
  exact hode

/-- The output converges to the dc gain times the input. -/
example : Tendsto (fun t : ℝ => C *ᵥ ((fun s : ℝ => NormedSpace.exp (s • A) *ᵥ
      (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u)) t) + D *ᵥ u) atTop
    (𝓝 ((D - C * A⁻¹ * B) *ᵥ u)) := by
  obtain ⟨-, -, htraj⟩ :=
    ControlTheory.SteadyStateStep.solution_and_dc_gain A B C D hurwitz_neg_two u
  obtain ⟨-, -, -, htend⟩ := htraj x₀
  exact htend

/-- The inverse of the concrete state matrix. -/
private theorem inv_neg_two : A⁻¹ = (-1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply Matrix.inv_eq_left_inv
  change ((-1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((-2 : ℝ) • 1) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    show (-1/2 : ℝ) * -2 = 1 by norm_num, one_smul]

/-- The dc gain times the input evaluates to `![3]`. -/
example : (D - C * A⁻¹ * B) *ᵥ u = ![3] := by
  have hBu : B *ᵥ u = ![2, 4] := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, B, u]
    · simp [Matrix.mulVec, dotProduct, B, u]; norm_num
  have hAu : A⁻¹ *ᵥ (B *ᵥ u) = ![-1, -2] := by
    rw [inv_neg_two, hBu, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    fin_cases i; simp [Pi.smul_apply, smul_eq_mul]; norm_num
  have hCu : C *ᵥ (A⁻¹ *ᵥ (B *ᵥ u)) = ![-3] := by
    rw [hAu]
    ext i
    fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C]; norm_num
  have hDu : D *ᵥ u = ![0] := by
    have h1 : (![0] : Fin 1 → ℝ) = 0 := by
      ext i
      fin_cases i
      simp
    rw [h1]
    show (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u = 0
    exact Matrix.zero_mulVec _
  calc (D - C * A⁻¹ * B) *ᵥ u = D *ᵥ u - (C * A⁻¹ * B) *ᵥ u := Matrix.sub_mulVec _ _ _
    _ = D *ᵥ u - C *ᵥ (A⁻¹ *ᵥ (B *ᵥ u)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = ![3] := by
        rw [hDu, hCu]
        ext i
        fin_cases i; simp

/-- The equilibrium is a fixed point of the flow: the constant trajectory at `-A⁻¹Bu`
equals the closed-form trajectory, by uniqueness. -/
example : (fun _ : ℝ => -(A⁻¹ *ᵥ (B *ᵥ u))) = fun t : ℝ =>
    NormedSpace.exp (t • A) *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ u)) + A⁻¹ *ᵥ (B *ᵥ u)) -
      A⁻¹ *ᵥ (B *ᵥ u) := by
  obtain ⟨-, -, htraj⟩ :=
    ControlTheory.SteadyStateStep.solution_and_dc_gain A B C D hurwitz_neg_two u
  obtain ⟨-, -, huniq, -⟩ := htraj (-(A⁻¹ *ᵥ (B *ᵥ u)))
  refine huniq _ rfl (fun t => ?_)
  show HasDerivAt (fun _ : ℝ => -(A⁻¹ *ᵥ (B *ᵥ u)))
    (A *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ u))) + B *ᵥ u) t
  have hdet : IsUnit A.det := by
    obtain ⟨hu, -, -⟩ :=
      ControlTheory.SteadyStateStep.solution_and_dc_gain A B C D hurwitz_neg_two u
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hder : A *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ u))) + B *ᵥ u = 0 := by
    rw [Matrix.mulVec_neg, show A *ᵥ (A⁻¹ *ᵥ (B *ᵥ u)) = B *ᵥ u from
      by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]]
    exact neg_add_cancel _
  rw [hder]
  exact hasDerivAt_const t _

end MathlibExtTest.Analysis.SteadyStateStepResponse
