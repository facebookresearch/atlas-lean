/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.HilbertConvergence

import Mathlib.Tactic

/-! The convergence criterion for simple sequences of operators. -/

@[expose] public section

namespace MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.HilbertConvergence

open Filter Topology
open MathlibExt.Dynamics.PolynomialAverages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- An alternating sequence has a limit along every ultrafilter.
example (U : Ultrafilter ℕ) : ∃ l, Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) U (𝓝 l) :=
  exists_tendsto_ultrafilter_of_abs_le U (B := 1) fun n => by simp

-- Scalar multiples of an operator that tend to zero: the criterion applies on a pre-Hilbert space.
example (f : H) : CauchySeq fun N : ℕ => ((N + 1 : ℝ)⁻¹ • LinearMap.id : H →ₗ[ℝ] H) f := by
  have h1 : ∀ N : ℕ, |((N : ℝ) + 1)⁻¹| ≤ 1 := fun N => by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  refine cauchySeq_of_formal_adjoint_comp_stable (C := 1)
    (B := fun N g => (N + 1 : ℝ)⁻¹ • g) (fun N g => ?_) (fun N g h => ?_) (fun g U hU ε hε => ?_) f
  · rw [LinearMap.smul_apply, LinearMap.id_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h1 N) (norm_nonneg g)
  · simp [real_inner_smul_left, real_inner_smul_right]
  · refine ⟨0, fun K _ K' _ => ?_⟩
    have hlim : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * (2 * ‖g‖)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖g‖)
      simpa using this
    filter_upwards [hU (hlim.eventually_le_const hε)] with N hN
    refine le_trans ?_ hN
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    have h2 : ∀ J : ℕ, ‖((J : ℝ) + 1)⁻¹ • ((N : ℝ) + 1)⁻¹ • ((N : ℝ) + 1)⁻¹ • g‖ ≤
        ((N : ℝ) + 1)⁻¹ * ‖g‖ := fun J => by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h3 : 0 ≤ |((N : ℝ) + 1)⁻¹| * ‖g‖ := by positivity
      calc _ ≤ 1 * (1 * (|((N : ℝ) + 1)⁻¹| * ‖g‖)) :=
            mul_le_mul (h1 J) (mul_le_mul_of_nonneg_right (h1 N) h3) (by positivity) zero_le_one
        _ = _ := by rw [abs_of_nonneg (by positivity)]; ring
    refine (norm_sub_le _ _).trans ((add_le_add (h2 K) (h2 K')).trans (le_of_eq ?_))
    ring

end MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.HilbertConvergence
