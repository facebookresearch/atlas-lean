/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.SeparationPrinciple

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

open Filter Matrix MathlibExt.Analysis.Control
open scoped Topology

namespace MathlibExtTest.Analysis.Control.SeparationPrinciple

/-! ### The double integrator in continuous time -/

/-- The double integrator `ẋ₁ = x₂`, `ẋ₂ = u`. -/
def dblA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The input matrix of the double integrator. -/
def dblB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- The output `y = x₁` of the double integrator. -/
def dblC : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- A state-feedback gain: `A + B F = [[0, 1], [-1, -2]]`. -/
def dblF : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -2]

/-- An observer gain: `A + L C = [[-2, 1], [-1, 0]]`. -/
def dblL : Matrix (Fin 2) (Fin 1) ℝ := !![-2; -1]

/-- A real `2 × 2` matrix with trace `-2` and determinant `1` is Hurwitz: its complex eigenvalues
are the roots of `s² + 2 s + 1 = (s + 1)²`. -/
theorem isHurwitz_of_trace_det {N : Matrix (Fin 2) (Fin 2) ℝ} (ht : N 0 0 + N 1 1 = -2)
    (hd : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1) : N.IsHurwitz := by
  intro μ hμ
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly, det_fin_two] at hμ
  simp only [scalar_apply, Complex.coe_algebraMap, Fin.isValue, Matrix.sub_apply,
    diagonal_apply_eq, map_apply, ne_eq, zero_ne_one, not_false_eq_true, diagonal_apply_ne,
    zero_sub, one_ne_zero, mul_neg, neg_mul, neg_neg] at hμ
  have ht' : (N 0 0 : ℂ) + N 1 1 = -2 := by exact_mod_cast ht
  have hd' : (N 0 0 : ℂ) * N 1 1 - N 0 1 * N 1 0 = 1 := by exact_mod_cast hd
  have hsq : (μ + 1) ^ 2 = 0 := by linear_combination hμ + μ * ht' - hd'
  rw [eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 hsq)]
  norm_num

/-- `A + B F = [[0, 1], [-1, -2]]` is Hurwitz. -/
theorem dbl_isHurwitz_feedback : (dblA + dblB * dblF).IsHurwitz :=
  isHurwitz_of_trace_det (by norm_num [dblA, dblB, dblF, mul_apply])
    (by norm_num [dblA, dblB, dblF, mul_apply])

/-- `A + L C = [[-2, 1], [-1, 0]]` is Hurwitz. -/
theorem dbl_isHurwitz_observer : (dblA + dblL * dblC).IsHurwitz :=
  isHurwitz_of_trace_det (by norm_num [dblA, dblC, dblL, mul_apply])
    (by norm_num [dblA, dblC, dblL, mul_apply])

/-- The double integrator itself is not Hurwitz: `0` is an eigenvalue of `A`. -/
example : ¬ dblA.IsHurwitz := fun h => by
  have h0 := h 0 (by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly, det_fin_two]
    simp [dblA])
  simp at h0

/-- The observer-based closed loop of the double integrator, with these gains, is Hurwitz. -/
example : (fromBlocks dblA (dblB * dblF) (-(dblL * dblC))
    (dblA + dblL * dblC + dblB * dblF)).IsHurwitz := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -, -⟩ := separation_principle dblA dblB dblC dblF dblL
  exact h.2 ⟨dbl_isHurwitz_feedback, dbl_isHurwitz_observer⟩

/-- Every solution of the observer-based closed loop of the double integrator tends to `0`. -/
example (x z : ℝ → Fin 2 → ℝ)
    (hx : ∀ t : ℝ, 0 < t → HasDerivAt x (dblA *ᵥ x t + dblB *ᵥ (dblF *ᵥ z t)) t)
    (hz : ∀ t : ℝ, 0 < t → HasDerivAt z
      ((dblA + dblL * dblC + dblB * dblF) *ᵥ z t - dblL *ᵥ (dblC *ᵥ x t)) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := separation_principle dblA dblB dblC dblF dblL
  exact (h dbl_isHurwitz_feedback dbl_isHurwitz_observer).2 x z hx hz

/-! ### A deadbeat controller in discrete time -/

/-- The unstable scalar plant `x(k + 1) = 2 x(k) + u(k)`. -/
def deadbeatA : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1

/-- The gain `-2`, used both for the state feedback and for the observer. -/
def deadbeatGain : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1

/-- With `B = C = 1` and `F = L = -2`, both `A + B F` and `A + L C` are zero. -/
theorem deadbeat_add_eq_zero :
    deadbeatA + 1 * deadbeatGain = 0 ∧ deadbeatA + deadbeatGain * 1 = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [deadbeatA, deadbeatGain]

/-- The zero matrix is convergent: its only complex eigenvalue is `0`. -/
theorem convergent_zero :
    ∀ s ∈ spectrum ℂ ((0 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)), ‖s‖ < 1 := by
  intro s hs
  rw [Matrix.map_zero _ (map_zero _), spectrum.zero_eq, Set.mem_singleton_iff] at hs
  simp [hs]

/-- Every solution of the observer-based closed loop of `x(k + 1) = 2 x(k) + u(k)`, `y = x`,
with `F = L = -2`, tends to `0`, although the plant is unstable. -/
example (x z : ℕ → Fin 1 → ℝ)
    (hx : ∀ k : ℕ, x (k + 1) = deadbeatA *ᵥ x k + 1 *ᵥ (deadbeatGain *ᵥ z k))
    (hz : ∀ k : ℕ, z (k + 1) =
      (deadbeatA + deadbeatGain * 1 + 1 * deadbeatGain) *ᵥ z k - deadbeatGain *ᵥ (1 *ᵥ x k)) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ :=
    separation_principle deadbeatA 1 1 deadbeatGain deadbeatGain
  obtain ⟨hF, hL⟩ := deadbeat_add_eq_zero
  exact (h (hF ▸ convergent_zero) (hL ▸ convergent_zero)).2 x z hx hz

/-- The plant `x(k + 1) = 2 x(k)` is not convergent: `2` is an eigenvalue. -/
example : ¬ ∀ s ∈ spectrum ℂ (deadbeatA.map (algebraMap ℝ ℂ)), ‖s‖ < 1 := fun h => by
  have h2 := h 2 (by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly, det_unique]
    simp [deadbeatA])
  norm_num at h2

end MathlibExtTest.Analysis.Control.SeparationPrinciple
