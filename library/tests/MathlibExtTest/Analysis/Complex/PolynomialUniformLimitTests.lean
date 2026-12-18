/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PolynomialUniformLimit
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Tests for globally uniform polynomial limits on the complex plane
-/

set_option autoImplicit false

open Filter Polynomial Topology MathlibExt.Analysis.Complex.PolynomialUniformLimit
open scoped ENNReal

namespace MathlibExtTest.Analysis.Complex.PolynomialUniformLimit

/-- Uniform convergence on `ℂ` in Mathlib's sense gives the hypothesis of the theorem. -/
example (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (h : TendstoUniformly F f atTop) :
    Tendsto (fun n => supNormOn (fun z => F n z - f z) Set.univ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεt, (ENNReal.ofReal_toReal hεt).le⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 h δ hδ0] with n hn
  refine le_trans (iSup_le fun z => ENNReal.ofReal_le_ofReal ?_) hδε
  rw [← dist_eq_norm, dist_comm]
  exact (hn z).le

/-- The hypothesis of the theorem gives uniform convergence on `ℂ` in Mathlib's sense. -/
example (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (h : Tendsto (fun n => supNormOn (fun z => F n z - f z) Set.univ) atTop (𝓝 0)) :
    TendstoUniformly F f atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [(tendsto_order.1 h).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)] with n hn z
  have hle : ENNReal.ofReal ‖F n z - f z‖ ≤ supNormOn (fun z => F n z - f z) Set.univ :=
    le_iSup (fun x : (Set.univ : Set ℂ) => ENNReal.ofReal ‖F n (x : ℂ) - f x‖)
      ⟨z, Set.mem_univ z⟩
  rw [dist_comm, dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (hle.trans_lt hn)

/-- The polynomials `z + 1/(n + 1)`. -/
noncomputable def shiftedX (n : ℕ) : ℂ[X] := X + C (1 / ((n : ℂ) + 1))

/-- The polynomials `z + 1/(n + 1)` converge uniformly on `ℂ` to the identity. -/
theorem tendsto_supNormOn_shiftedX :
    Tendsto (fun n => supNormOn (fun z => (shiftedX n).eval z - z) Set.univ) atTop (𝓝 0) := by
  have h : ∀ n : ℕ, supNormOn (fun z => (shiftedX n).eval z - z) Set.univ =
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hc : ‖1 / ((n : ℂ) + 1)‖ = 1 / ((n : ℝ) + 1) := by
      rw [norm_div, norm_one]
      congr 1
      have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      push_cast
      ring
    simp only [shiftedX, eval_add, eval_X, eval_C, add_sub_cancel_left, supNormOn, hc]
    exact iSup_const
  simp_rw [h]
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat

/-- For the polynomials `z + 1/(n + 1)`, the theorem gives an index from which on any two of
them differ by a constant, and the identity as the limit. -/
example : ∃ N : ℕ, (∀ n ≥ N, ∀ m ≥ N, ∃ c : ℂ, shiftedX n - shiftedX m = C c) ∧
    ∀ z : ℂ, z = (shiftedX N).eval z + (0 - (shiftedX N).eval 0) :=
  exists_sub_eq_C_of_tendsto_supNormOn tendsto_supNormOn_shiftedX

/-- A constant sequence of polynomials converges uniformly to its own values. -/
example (Q : ℂ[X]) : ∃ N : ℕ, (∀ n ≥ N, ∀ m ≥ N, ∃ c : ℂ, Q - Q = C c) ∧
    ∀ z, Q.eval z = Q.eval z + (Q.eval 0 - Q.eval 0) :=
  exists_sub_eq_C_of_tendsto_supNormOn (P := fun _ => Q) (f := fun z => Q.eval z)
    (by simp [supNormOn])

end MathlibExtTest.Analysis.Complex.PolynomialUniformLimit
