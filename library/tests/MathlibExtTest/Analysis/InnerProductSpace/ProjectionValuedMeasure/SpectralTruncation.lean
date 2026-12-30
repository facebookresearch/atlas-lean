/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.ProjectionValuedMeasure.IntegralRepresentation

/-!
# Diagonal measure and endpoint convention for spectral truncations

Check that the variation in the square-integrability condition gives the squared norm of the
projected vector. Also check that including the endpoints preserves the vector limit, even if
the level sets carry mass. These checks use only the bounded integral and scalar measure APIs.

## References

* [C. Remling, *Functional Analysis 2* (Ch. 11, pp. 135–137, definition of the domain and
  proof of Theorem 11.18(b) with a strict cutoff)][remling2021unbounded].
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
open MathlibExt.Analysis.InnerProductSpace MathlibExt.MeasureTheory.Function

variable {X : Type*} {H : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- The coefficient takes the argument of the operator before the test vector.
example (P : ProjectionValuedMeasure X H) (f : BoundedMeasurableFunction X) (x y : H) :
    ⟪x, P.spectralIntegral f y⟫_ℂ =
      MathlibExt.MeasureTheory.VectorMeasure.complexIntegral (P.scalarMeasure y x) f :=
  P.inner_spectralIntegral_apply f y x

private theorem diagonal_variation (P : ProjectionValuedMeasure X H) (y : H)
    {s : Set X} (hs : MeasurableSet s) : (P.scalarMeasure y y).variation s = ‖P s y‖ₑ ^ 2 := by
  let μ := P.scalarMeasure y y
  have hdiag (t : Set X) (ht : MeasurableSet t) : ‖μ t‖ₑ = ‖P t y‖ₑ ^ 2 := by
    have h : μ t = ⟪P t y, P t y⟫_ℂ := by
      have hmul := P.inter t ht t ht
      rw [Set.inter_self] at hmul
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (P.isStarProjection t).isSelfAdjoint.star_eq, ← mul_apply_eq_comp, ← hmul]
      rfl
    rw [h, inner_self_eq_norm_sq_to_K, ← ofReal_norm, norm_pow, RCLike.norm_ofReal,
      abs_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hdiag s hs]
  refine le_antisymm ?_ (μ.eNorm_measure_le_variation _)
  -- Strict inequality on one set would force strict inequality on the whole space.
  by_contra! hlt
  have h := ENNReal.add_lt_add_of_lt_of_le (by finiteness) hlt
    (μ.eNorm_measure_le_variation sᶜ)
  rw [measure_add_measure_compl hs] at h
  have h' := (eNorm_add_le (μ s) (μ sᶜ)).trans_lt h
  rw [← VectorMeasure.of_union disjoint_compl_right hs hs.compl, Set.union_compl_self,
    hdiag _ MeasurableSet.univ, P.univ, one_apply_eq_self] at h'
  exact h'.not_ge (by simpa [eNorm_eq_nnNorm, pow_two] using P.scalarMeasure_variation_univ_le y y)

private theorem tendsto_inclusive_spectral_truncations
    (P : ProjectionValuedMeasure X H) (g : X → ℝ) (hg : Measurable g)
    (u v : ℕ → BoundedMeasurableFunction X)
    (hu : ∀ n t, u n t = if |g t| < n then (g t : ℂ) else 0)
    (hv : ∀ n t, v n t = if |g t| ≤ n then (g t : ℂ) else 0)
    (y z : H) (h : Tendsto (fun n ↦ P.spectralIntegral (u n) y) atTop (𝓝 z)) :
    Tendsto (fun n ↦ P.spectralIntegral (v n) y) atTop (𝓝 z) := by
  -- The new increment is a projection of the increment between consecutive strict cuts.
  have hle (n : ℕ) : ‖P.spectralIntegral (v n) y - P.spectralIntegral (u n) y‖ ≤
      ‖P.spectralIntegral (u (n + 1)) y - P.spectralIntegral (u n) y‖ := by
    let s := {t | |g t| ≤ (n : ℝ)}
    have hs : MeasurableSet s :=
      measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
    let b := BoundedMeasurableFunction.indicator s hs
    have hu' : b * u n = u n := by
      apply BoundedMeasurableFunction.ext
      intro t
      change b t * u n t = u n t
      by_cases ht : |g t| ≤ (n : ℝ)
      · simp [b, s, ht]
      · simp [hu, not_lt.mpr (le_of_not_ge ht)]
    have hv' : b * u (n + 1) = v n := by
      apply BoundedMeasurableFunction.ext
      intro t
      change b t * u (n + 1) t = v n t
      by_cases ht : |g t| ≤ (n : ℝ)
      · have hlt : |g t| < ((n + 1 : ℕ) : ℝ) := ht.trans_lt (by simp)
        simp only [b, BoundedMeasurableFunction.indicator_apply, s, Set.indicator,
          Set.mem_ofPred_eq, hu, hv, ite_eq_left ht, ite_eq_left hlt, one_mul]
      · simp [b, s, hv, ht]
    have hstrict := congrArg P.spectralIntegral hu'
    have hincl := congrArg P.spectralIntegral hv'
    dsimp only [b] at hstrict hincl
    rw [P.spectralIntegral_mul, P.spectralIntegral_indicator] at hstrict hincl
    have heq : P.spectralIntegral (v n) y - P.spectralIntegral (u n) y =
        P s (P.spectralIntegral (u (n + 1)) y - P.spectralIntegral (u n) y) := by
      rw [map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hstrict, hincl]
    rw [heq]
    exact ((P s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (IsStarProjection.norm_le _ (P.isStarProjection s)))
  have hdiff := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at hdiff
  have hzero : Tendsto (fun n ↦ P.spectralIntegral (v n) y - P.spectralIntegral (u n) y)
      atTop (𝓝 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hle (tendsto_zero_iff_norm_tendsto_zero.mp hdiff))
  simpa using hzero.add h
