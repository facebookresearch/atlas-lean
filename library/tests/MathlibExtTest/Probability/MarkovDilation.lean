/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovDilation
public import Mathlib.Probability.Kernel.Basic

/-!
# Markov dilation tests

On the segment `K₁ = [-1, 1]` of `ℝ¹`, the identity kernel is a Markov dilation, so every
probability measure is a dilation of itself. The kernel sending `z` to the measure on the
endpoints `∓1` with weights `(1 ∓ z) / 2` is a Markov dilation, and the measure
`(δ₋₁ + δ₁) / 2` is a dilation of `δ₀` under it. Jensen's inequality shows that every
probability measure dominates the point mass at its barycenter in the convex order. The order is
not symmetric: `δ₀` does not dominate `(δ₋₁ + δ₁) / 2`, as the norm shows.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovDilation

namespace MathlibExtTest.Probability.MarkovDilation

-- The segment `[-1, 1]` of `ℝ¹`.
private noncomputable abbrev K₁ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1

private theorem convex_K₁ : Convex ℝ K₁ := convex_closedBall 0 1

private theorem isCompact_K₁ : IsCompact K₁ := isCompact_closedBall 0 1

private theorem nonempty_K₁ : K₁.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private noncomputable abbrev N : DilationNotions K₁ :=
  dilationNotions K₁ le_rfl convex_K₁ isCompact_K₁ nonempty_K₁

private instance : CompactSpace K₁ := isCompact_iff_compactSpace.mp isCompact_K₁

-- The identity kernel is a Markov dilation.
private theorem isMarkovDilation_id : N.IsMarkovDilation Kernel.id :=
  ⟨inferInstance, fun z => by simp [Kernel.id_apply, integral_dirac]⟩

example : N.IsMarkovDilation Kernel.id :=
  isMarkovDilation_id

-- Every probability measure is a dilation of itself.
example (μ : ProbabilityMeasure K₁) : N.IsDilationOf μ μ := by
  refine ⟨Kernel.id, isMarkovDilation_id, ?_⟩
  have : (⇑(Kernel.id : Kernel K₁ K₁)) = Measure.dirac := funext Kernel.id_apply
  rw [this, Measure.bind_dirac]

-- The coordinate of a point of `ℝ¹`.
private noncomputable def coord (z : K₁) : ℝ :=
  (z : EuclideanSpace ℝ (Fin 1)) 0

private theorem abs_coord_le (z : K₁) : |coord z| ≤ 1 := by
  have h := PiLp.norm_apply_le (z : EuclideanSpace ℝ (Fin 1)) 0
  have hz : ‖(z : EuclideanSpace ℝ (Fin 1))‖ ≤ 1 := by
    simpa using Metric.mem_closedBall.1 z.2
  exact (Real.norm_eq_abs _ ▸ h).trans hz

private theorem measurable_coord : Measurable coord :=
  ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).measurable

-- The endpoints `-1` and `1` of `K₁`.
private noncomputable def negOne : K₁ :=
  ⟨-EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩

private noncomputable def posOne : K₁ :=
  ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩

-- The measure on the endpoints `∓1` with weights `(1 ∓ z) / 2`.
private noncomputable def endpointMeasure (z : K₁) : Measure K₁ :=
  ENNReal.ofReal ((1 - coord z) / 2) • Measure.dirac negOne +
    ENNReal.ofReal ((1 + coord z) / 2) • Measure.dirac posOne

private noncomputable def endpointKernel : Kernel K₁ K₁ where
  toFun := endpointMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    have h1 : Measurable fun z : K₁ => ENNReal.ofReal ((1 - coord z) / 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_coord).div_const _)
    have h2 : Measurable fun z : K₁ => ENNReal.ofReal ((1 + coord z) / 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_coord).div_const _)
    have h3 : Measurable fun z : K₁ => ENNReal.ofReal ((1 - coord z) / 2) * Measure.dirac negOne s +
        ENNReal.ofReal ((1 + coord z) / 2) * Measure.dirac posOne s :=
      (h1.mul_const _).add (h2.mul_const _)
    simpa [endpointMeasure] using h3

private theorem endpointKernel_apply (z : K₁) : endpointKernel z = endpointMeasure z :=
  rfl

private instance : IsMarkovKernel endpointKernel := by
  refine ⟨fun z => ⟨?_⟩⟩
  have h := abs_coord_le z
  rw [abs_le] at h
  rw [endpointKernel_apply]
  simp only [endpointMeasure]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf
  exact ENNReal.ofReal_one

-- The kernel sending `z` to `endpointMeasure z` is a Markov dilation.
private theorem isMarkovDilation_endpointKernel : N.IsMarkovDilation endpointKernel := by
  refine ⟨inferInstance, fun z => ?_⟩
  have h := abs_coord_le z
  rw [abs_le] at h
  rw [endpointKernel_apply, endpointMeasure,
    integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ext i
  fin_cases i
  simp [negOne, posOne, coord]
  ring

example : N.IsMarkovDilation endpointKernel :=
  isMarkovDilation_endpointKernel

-- The origin of `K₁`.
private noncomputable def zero : K₁ :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

-- `(δ₋₁ + δ₁) / 2`, as `endpointMeasure` at the origin.
private noncomputable def halfHalf : ProbabilityMeasure K₁ :=
  ⟨endpointKernel zero, inferInstance⟩

example : (halfHalf : Measure K₁) =
    ENNReal.ofReal (1 / 2) • Measure.dirac negOne +
      ENNReal.ofReal (1 / 2) • Measure.dirac posOne := by
  simp [halfHalf, endpointKernel_apply, endpointMeasure, coord, zero]

private noncomputable def deltaZero : ProbabilityMeasure K₁ :=
  ⟨Measure.dirac zero, inferInstance⟩

-- `(δ₋₁ + δ₁) / 2` is a dilation of `δ₀`.
example : N.IsDilationOf halfHalf deltaZero :=
  ⟨endpointKernel, isMarkovDilation_endpointKernel,
    (Measure.dirac_bind endpointKernel.measurable zero).symm⟩

-- Every probability measure dominates the point mass at its barycenter in the convex order.
example (μ : ProbabilityMeasure K₁) :
    N.ConvexOrderGE μ ⟨Measure.dirac ⟨∫ z, (z : EuclideanSpace ℝ (Fin 1)) ∂(μ : Measure K₁),
      convex_K₁.integral_mem isCompact_K₁.isClosed (ae_of_all _ fun z => z.2)
        (continuous_subtype_val.integrable_of_hasCompactSupport
          (isClosed_tsupport _).isCompact)⟩, inferInstance⟩ := by
  intro φ hφc hφ
  rw [ProbabilityMeasure.coe_mk, integral_dirac]
  exact hφ.map_integral_le hφc isCompact_K₁.isClosed (ae_of_all _ fun z => z.2)
    (continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    ((hφc.comp_continuous continuous_subtype_val fun z => z.2).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact)

-- `δ₀` does not dominate `(δ₋₁ + δ₁) / 2` in the convex order: the norm separates them.
example : ¬N.ConvexOrderGE deltaZero halfHalf := by
  intro h
  have h1 := h (fun x => ‖x‖) continuous_norm.continuousOn (convexOn_norm convex_K₁)
  simp only [deltaZero, halfHalf, ProbabilityMeasure.coe_mk, integral_dirac, endpointKernel_apply,
    endpointMeasure, coord, zero] at h1
  rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac] at h1
  simp [negOne, posOne, PiLp.norm_single] at h1
  norm_num at h1

end MathlibExtTest.Probability.MarkovDilation
