/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Sharpness of the relative right-hand-side error bound

The operator and its inverse each attain their norm on a unit vector. The first vector gives
an exact solution and the second gives a direction for perturbing its right-hand side.
-/

@[expose] public section

namespace ContinuousLinearEquiv

open Metric

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 E] [Nontrivial E]

private lemma exists_unit_vector_attaining_norm (f : E →L[𝕜] F) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖f x‖ = ‖f‖ := by
  let _ := FiniteDimensional.proper 𝕜 E
  have hne : (sphere (0 : E) 1).Nonempty :=
    Set.nonempty_coe_sort.mp (NormedSpace.sphere_nonempty_rclike (𝕜 := 𝕜) zero_le_one)
  have hc := (isCompact_sphere (0 : E) 1).image (continuous_norm.comp f.continuous)
  obtain ⟨x, hx, hv⟩ := hc.sSup_mem (hne.image _)
  exact ⟨x, mem_sphere_zero_iff_norm.mp hx, hv.trans f.sSup_sphere_eq_norm⟩

/-- **Attainment of the relative right-hand-side error bound.** Let $A:E\to F$ be a linear
isomorphism of nonzero finite-dimensional real or complex normed spaces. There is a nonzero
right-hand side $b$ such that for every $\varepsilon>0$ some perturbation $d$ satisfies
$\|d\|/\|b\|=\varepsilon$ and
$\|A^{-1}d\|/\|A^{-1}b\|=\|A\|\,\|A^{-1}\|\,\varepsilon$, with operator norms induced by
the given norms on $E$ and $F$.

Source: CS 357 Course Staff, University of Illinois Urbana-Champaign, *Condition Numbers*,
section on sensitivity of linear systems, (1)
(https://cs357.cs.illinois.edu/textbook/notes/condition.html#matrix-perturbation-and-error-bound),
for the matrix upper bound on relative solution error from perturbing the right-hand side.
Attainment at every prescribed positive relative size, with a common right-hand side and
arbitrary norms on the two finite-dimensional spaces, is proved here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §4.3. -/
theorem exists_rhs_attaining_relative_error (A : E ≃L[𝕜] F) :
    ∃ b : F, b ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ d : F,
      ‖d‖ / ‖b‖ = ε ∧ ‖A.symm d‖ / ‖A.symm b‖ =
        (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) * ε := by
  let _ := A.toLinearEquiv.finiteDimensional
  let _ : Nontrivial F := A.toEquiv.symm.nontrivial
  obtain ⟨x, hx, hAx⟩ := exists_unit_vector_attaining_norm A.toContinuousLinearMap
  obtain ⟨u, hu, hAu⟩ := exists_unit_vector_attaining_norm A.symm.toContinuousLinearMap
  change ‖A x‖ = _ at hAx
  change ‖A.symm u‖ = _ at hAu
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hb : A x ≠ 0 := (map_ne_zero_iff A A.injective).mpr hx0
  refine ⟨A x, hb, fun ε hε ↦ ?_⟩
  have hc : ‖((ε * ‖A x‖ : ℝ) : 𝕜)‖ = ε * ‖A x‖ :=
    (RCLike.norm_ofReal _).trans (abs_of_nonneg (mul_nonneg hε.le (norm_nonneg _)))
  refine ⟨((ε * ‖A x‖ : ℝ) : 𝕜) • u, ?_, ?_⟩
  · rw [norm_smul, hc, hu, mul_one, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hb)]
  · rw [map_smul, norm_smul, hc, A.symm_apply_apply, hx, div_one, hAx, hAu]
    ring

end ContinuousLinearEquiv
