/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Variational.BinaryMeanFieldFreeEnergy

/-!
# Quadratic binary mean-field free energy tests

Closed checks: `H(0) = log 2` and `H(-t) = H(t)`; the one-spin free energy
`F(m) = -H(m₀) - c m₀² / 2 - h₀ m₀`, which pins the factor `1 / 2` and the matrix-vector
product; `F(0) = -d log 2`; the centre of the cube is in the open cube and a vertex is not. The
main theorem on the two-spin coupling `U = !![0, 1/2; 1/2, 0]`, whose operator norm is at most
`1 / 2`: strong convexity with modulus `1 / 2`, a unique critical point in the open cube, and the
Hessian `1 - U` at the centre. A boundary probe: with no coupling, `tanh h` is the minimizer over
the open cube. The definitions are real-valued and not executable.
-/

namespace Cslib.MachineLearning.Variational.BinaryMeanField

open Real Set

/-- A fair `±1` variable has entropy `log 2`. -/
private theorem spinEntropy_zero' : spinEntropy 0 = log 2 := by
  rw [spinEntropy, show (1 + 0 : ℝ) / 2 = 2⁻¹ by norm_num, binEntropy_two_inv]

example (t : ℝ) : spinEntropy (-t) = spinEntropy t := by
  rw [spinEntropy, spinEntropy, ← binEntropy_one_sub]
  congr 1
  ring

/-- The one-spin free energy. -/
example (c : ℝ) (h m : EuclideanSpace ℝ (Fin 1)) :
    freeEnergy !![c] h m = -spinEntropy (m 0) - c * m 0 ^ 2 / 2 - h 0 * m 0 := by
  simp [freeEnergy, PiLp.inner_apply, dotProduct, Matrix.mulVec]
  ring

/-- At the centre of the cube every spin has entropy `log 2`. -/
example (d : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    freeEnergy U h 0 = -(d * log 2) := by
  simp [freeEnergy, spinEntropy_zero']

example : (0 : EuclideanSpace ℝ (Fin 2)) ∈ openCube 2 := fun i => by
  simp

/-- A vertex of the closed cube is not in the open cube. -/
example : (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) ∉ openCube 2 := fun hm => by
  simpa using (hm 0).2

/-- The two-spin coupling `!![0, 1/2; 1/2, 0]`. -/
private noncomputable abbrev U₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]

private theorem isSymm_U₂ : U₂.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem norm_toEuclideanCLM_U₂_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U₂‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U₂ x‖ ^ 2 = (1 / 2 * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq.le

/-- For the two-spin coupling, `F` is `1 / 2`-strongly convex on the open cube and has exactly
one critical point there. -/
example (h : EuclideanSpace ℝ (Fin 2)) :
    StrongConvexOn (openCube 2) (1 / 2) (freeEnergy U₂ h) ∧
      ∃! m, m ∈ openCube 2 ∧ gradient (freeEnergy U₂ h) m = 0 := by
  obtain ⟨-, -, ⟨-, hconv⟩, mstar, hmem, hcrit, -, -⟩ :=
    freeEnergy_gradient_hessian_unique_critical_point U₂ isSymm_U₂
      norm_toEuclideanCLM_U₂_le (by norm_num) h
  refine ⟨by convert hconv using 1; norm_num, mstar, ⟨hmem, (hcrit mstar hmem).2 rfl⟩,
    fun m hm => (hcrit m hm.1).1 hm.2⟩

/-- At the centre of the cube the Hessian of `F` is `1 - U`. -/
example (h : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gradient (freeEnergy U₂ h)) (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - U₂)) 0 := by
  obtain ⟨-, -, ⟨hhess, -⟩, -⟩ :=
    freeEnergy_gradient_hessian_unique_critical_point U₂ isSymm_U₂
      norm_toEuclideanCLM_U₂_le (by norm_num) h
  simpa using (hhess 0 fun i => by simp).1

/-- Boundary probe: with no coupling, `tanh h` minimizes `F` over the open cube. -/
example (d : ℕ) (h : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (freeEnergy 0 h) (openCube d) (WithLp.toLp 2 fun i => tanh (h i)) := by
  obtain ⟨-, -, -, mstar, hmem, -, hfix, hmin⟩ :=
    freeEnergy_gradient_hessian_unique_critical_point (0 : Matrix (Fin d) (Fin d) ℝ)
      Matrix.isSymm_zero (a := 0) (by simp) (by norm_num) h
  have hT : WithLp.toLp 2 (fun i => tanh (h i)) = mstar := by
    refine (hfix _).1 ?_
    ext i
    simp
  rw [hT]
  exact (hmin mstar hmem).2 rfl

/-- Dimension zero, which the source does not consider: on the one-point space `ℝ^0` the free
energy still has exactly one critical point in the open cube. -/
example (h : EuclideanSpace ℝ (Fin 0)) :
    ∃! m, m ∈ openCube 0 ∧ gradient (freeEnergy 0 h) m = 0 := by
  obtain ⟨-, -, -, mstar, hmem, hcrit, -, -⟩ :=
    freeEnergy_gradient_hessian_unique_critical_point (0 : Matrix (Fin 0) (Fin 0) ℝ)
      Matrix.isSymm_zero (a := 0) (by simp) (by norm_num) h
  exact ⟨mstar, ⟨hmem, (hcrit mstar hmem).2 rfl⟩, fun m hm => (hcrit m hm.1).1 hm.2⟩

#print axioms spinEntropy
#print axioms openCube
#print axioms freeEnergy
#print axioms freeEnergy_gradient_hessian_unique_critical_point

end Cslib.MachineLearning.Variational.BinaryMeanField
