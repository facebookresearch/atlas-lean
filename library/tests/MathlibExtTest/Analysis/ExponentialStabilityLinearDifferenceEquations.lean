/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Tests for exponential stability of linear difference equations

These tests cover a real scalar contraction, a complex scalar contraction, a
defective Jordan block, a different separating seminorm, concrete trajectories,
recurrence solutions, prescribed rates, and an unstable real rotation.
Supplementary tests cover empty matrices and the permitted zero exponential rate.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, Appendix C.5, Proposition C.5.1(2) and its proof,
Definition C.5.2, pp. 491–492; Appendix A.3, Lemma A.3.2 describes Jordan powers.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.ExponentialStabilityLinearDifferenceEquations

open Filter
open scoped Topology NNReal Matrix.Norms.Elementwise
open MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations

private noncomputable def realA : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ => 1 / 2)

private noncomputable def realNorm : Seminorm ℝ (Matrix Unit Unit ℝ) :=
  normSeminorm ℝ _

private theorem realNorm_separates (B : Matrix Unit Unit ℝ) (h : realNorm B = 0) :
    B = 0 := norm_eq_zero.mp h

private theorem real_eigen (μ : ℂ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' (realA.map (RCLike.map ℝ ℂ))) μ) :
    μ = 1 / 2 := by
  have h' : Module.End.HasEigenvalue
      (Matrix.toLin' (Matrix.diagonal (fun _ : Unit => (1 / 2 : ℂ)))) μ := by
    simpa [realA, Matrix.diagonal_map, RCLike.map_apply] using h
  obtain ⟨_, hi⟩ := (hasEigenvalue_toLin'_diagonal_iff _).mp h'
  exact hi.symm

private theorem real_schur : ∀ μ : ℂ,
    Module.End.HasEigenvalue (Matrix.toLin' (realA.map (RCLike.map ℝ ℂ))) μ → ‖μ‖ < 1 := by
  intro μ h
  rw [real_eigen μ h]
  norm_num

private theorem real_trajectories (x : Unit → ℝ) :
    Tendsto (fun k : ℕ => (realA ^ k).mulVec x) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa [realA, Matrix.diagonal_pow, Matrix.mulVec_diagonal] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (x i)

example : ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧
    ∀ k : ℕ, realNorm (realA ^ k) ≤ M * r ^ k :=
  (exponential_stability_linear_difference_equations realA realNorm realNorm_separates).1.mp
    real_schur

example : ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧
    ∀ k : ℕ, realNorm (realA ^ k) ≤ M * r ^ k :=
  (exponential_stability_linear_difference_equations realA realNorm realNorm_separates).2.1.mpr
    real_trajectories

example : Tendsto (fun k : ℕ => (realA ^ k).mulVec (fun _ => (3 : ℝ))) atTop (𝓝 0) := by
  have h := exponential_stability_linear_difference_equations realA realNorm realNorm_separates
  exact h.2.1.mp (h.1.mp real_schur) (fun _ => 3)

example (ξ : ℕ → Unit → ℝ) (hξ : ∀ k, ξ (k + 1) = realA.mulVec (ξ k)) :
    Tendsto ξ atTop (𝓝 0) :=
  (exponential_stability_linear_difference_equations realA realNorm realNorm_separates).2.2.1.mp
    real_trajectories ξ hξ

example : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, realNorm (realA ^ k) ≤ M * (3 / 4) ^ k := by
  apply (exponential_stability_linear_difference_equations realA realNorm
    realNorm_separates).2.2.2.2 real_schur (3 / 4) (by norm_num) (by norm_num)
  intro μ h
  rw [real_eigen μ h]
  norm_num

private noncomputable def doubledNorm : Seminorm ℝ (Matrix Unit Unit ℝ) :=
  (2 : ℝ≥0) • realNorm

private theorem doubledNorm_separates (B : Matrix Unit Unit ℝ) (h : doubledNorm B = 0) :
    B = 0 := by
  apply realNorm_separates B
  simpa [doubledNorm, NNReal.smul_def] using h

example : ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧
    ∀ k : ℕ, doubledNorm (realA ^ k) ≤ M * r ^ k := by
  have h := exponential_stability_linear_difference_equations realA realNorm realNorm_separates
  exact (h.2.2.2.1 doubledNorm doubledNorm_separates).mp (h.1.mp real_schur)

private noncomputable def complexA : Matrix Unit Unit ℂ :=
  Matrix.diagonal (fun _ => 1 / 4 + Complex.I / 4)

private noncomputable def complexNorm : Seminorm ℝ (Matrix Unit Unit ℂ) :=
  normSeminorm ℝ _

private theorem complexNorm_separates (B : Matrix Unit Unit ℂ) (h : complexNorm B = 0) :
    B = 0 := norm_eq_zero.mp h

private theorem complex_rate (μ : ℂ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' (complexA.map (RCLike.map ℂ ℂ))) μ) :
    ‖μ‖ < (3 / 4 : ℝ) := by
  have h' : Module.End.HasEigenvalue (Matrix.toLin' complexA) μ := by simpa using h
  obtain ⟨_, hi⟩ := (hasEigenvalue_toLin'_diagonal_iff _).mp h'
  rw [← hi]
  have hb := Complex.norm_le_abs_re_add_abs_im (1 / 4 + Complex.I / 4)
  norm_num at hb
  exact hb.trans_lt (by norm_num)

example : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, complexNorm (complexA ^ k) ≤ M * (3 / 4) ^ k := by
  have hs : ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (complexA.map (RCLike.map ℂ ℂ))) μ → ‖μ‖ < 1 :=
    fun μ h => (complex_rate μ h).trans (by norm_num)
  exact (exponential_stability_linear_difference_equations complexA complexNorm
    complexNorm_separates).2.2.2.2 hs (3 / 4) (by norm_num) (by norm_num) complex_rate

private noncomputable def jordan : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 0, 1 / 2]

private noncomputable def twoNorm : Seminorm ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  normSeminorm ℝ _

private theorem twoNorm_separates (B : Matrix (Fin 2) (Fin 2) ℝ) (h : twoNorm B = 0) :
    B = 0 := norm_eq_zero.mp h

private theorem jordan_eigen (μ : ℂ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' (jordan.map (RCLike.map ℝ ℂ))) μ) :
    μ = 1 / 2 := by
  have hs : μ ∈ spectrum ℂ (jordan.map (RCLike.map ℝ ℂ)) := by
    simpa using h.mem_spectrum
  have hr := (Matrix.mem_spectrum_iff_isRoot_charpoly).mp hs
  have hf : (μ - 1 / 2) * (μ - 1 / 2) = 0 := by
    norm_num [Polynomial.IsRoot, Matrix.charpoly_fin_two, jordan, Matrix.det_fin_two,
      Matrix.trace, RCLike.map_apply] at hr
    calc
      (μ - 1 / 2) * (μ - 1 / 2) = μ ^ 2 - μ + 1 / 4 := by ring
      _ = 0 := hr
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hf)

example : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, twoNorm (jordan ^ k) ≤ M * (3 / 4) ^ k := by
  have hs : ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (jordan.map (RCLike.map ℝ ℂ))) μ → ‖μ‖ < 1 := by
    intro μ h
    rw [jordan_eigen μ h]
    norm_num
  apply (exponential_stability_linear_difference_equations jordan twoNorm
    twoNorm_separates).2.2.2.2 hs (3 / 4) (by norm_num) (by norm_num)
  intro μ h
  rw [jordan_eigen μ h]
  norm_num

private noncomputable def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2; 2, 0]

private theorem rotation_eigen : Module.End.HasEigenvalue
    (Matrix.toLin' (rotation.map (RCLike.map ℝ ℂ))) (2 * Complex.I) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -Complex.I])
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> norm_num [rotation, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, RCLike.map_apply, mul_assoc]
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

example : ¬ ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧
    ∀ k : ℕ, twoNorm (rotation ^ k) ≤ M * r ^ k := by
  intro hb
  have h := (exponential_stability_linear_difference_equations rotation twoNorm
    twoNorm_separates).1.mpr hb (2 * Complex.I) rotation_eigen
  norm_num [norm_mul] at h

private theorem zero_rate_bound (k : ℕ) :
    realNorm ((0 : Matrix Unit Unit ℝ) ^ k) ≤ 1 * (0 : ℝ) ^ k := by
  cases k with
  | zero => simp [realNorm]
  | succ k => simp [realNorm]

example : Tendsto
    (fun k : ℕ => ((0 : Matrix Unit Unit ℝ) ^ k).mulVec (fun _ => (3 : ℝ)))
    atTop (𝓝 0) := by
  have h := exponential_stability_linear_difference_equations
    (0 : Matrix Unit Unit ℝ) realNorm realNorm_separates
  exact h.2.1.mp ⟨1, 0, zero_lt_one, le_refl 0, zero_lt_one, zero_rate_bound⟩ (fun _ => 3)

example (A : Matrix Empty Empty ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ,
      normSeminorm ℝ (Matrix Empty Empty ℝ) (A ^ k) ≤ M * (3 / 4) ^ k := by
  have h := exponential_stability_linear_difference_equations A (normSeminorm ℝ _)
    (fun B hB => norm_eq_zero.mp hB)
  have he (μ : ℂ) (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' (A.map (RCLike.map ℝ ℂ))) μ) : False := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact hv.2 (Subsingleton.elim v 0)
  exact h.2.2.2.2 (fun μ hμ => (he μ hμ).elim) (3 / 4) (by norm_num) (by norm_num)
    (fun μ hμ => (he μ hμ).elim)

end MathlibExtTest.Analysis.ExponentialStabilityLinearDifferenceEquations
