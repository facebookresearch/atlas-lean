/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Time integrals in backward energy identities

For a finite time measure with null singletons, an integrable real
Hilbert space valued field paired with its integral over later times
has nonnegative integral on any final interval. Fubini identifies twice
this quantity with the squared norm of the integral on the interval.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The integral of a field over times strictly later than `t`. -/
@[expose] public def later (μ : Measure ℝ) (f : ℝ → H) (t : ℝ) : H :=
  ∫ s in Ioi t, f s ∂μ

private theorem triangle {f : ℝ → ℝ → ℝ} (hf : Integrable (Function.uncurry f) (μ.prod μ)) :
    Integrable (fun t => ∫ s in Ioi t, f t s ∂μ) μ ∧
    (∫ t, ∫ s in Ioi t, f t s ∂μ ∂μ) = ∫ s, ∫ t in Iio s, f t s ∂μ ∂μ := by
  let g (t s : ℝ) := if t < s then f t s else 0
  have hg : Integrable (Function.uncurry g) (μ.prod μ) := by
    simpa only [indicator, mem_ofPred_eq, Function.uncurry, g] using!
      hf.indicator (measurableSet_lt measurable_fst measurable_snd)
  have h₁ (t : ℝ) : (∫ s in Ioi t, f t s ∂μ) = ∫ s, g t s ∂μ := by
    rw [← integral_indicator measurableSet_Ioi]
    simp only [indicator, mem_Ioi, g]
  have h₂ (s : ℝ) : (∫ t in Iio s, f t s ∂μ) = ∫ t, g t s ∂μ := by
    rw [← integral_indicator measurableSet_Iio]
    simp only [indicator, mem_Iio, g]
  simp only [h₁, h₂]
  exact ⟨hg.integral_prod_left, integral_integral_swap hg⟩

/-- For two integrable scalar functions and a finite time measure, integrating
the first against the later integral of the second gives the integral of the
second against the integral of the first over strictly earlier times. -/
public theorem integral_mul_later {a b : ℝ → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    (∫ t, a t * later μ b t ∂μ) = ∫ s, (∫ t in Iio s, a t ∂μ) * b s ∂μ := by
  simpa only [later, integral_const_mul, integral_mul_const] using
    (triangle (f := fun t s => a t * b s) (ha.mul_prod hb)).2

omit [CompleteSpace H] [IsFiniteMeasure μ] in
private theorem square {f g : ℝ → H} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (Function.uncurry (fun t s => ⟪f t, g s⟫)) (μ.prod μ) :=
  (hf.norm.mul_prod hg.norm).mono'
    (hf.aestronglyMeasurable.comp_fst.inner hg.aestronglyMeasurable.comp_snd)
    (.of_forall fun _ => norm_inner_le_norm _ _)

/-- For a finite time measure, the pairing of an integrable real Hilbert space
valued field with the later integral of another such field is integrable in time. -/
public theorem inner_later_integrable {f g : ℝ → H} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun t => ⟪f t, later μ g t⟫) μ := by
  simpa only [later, integral_inner hg.integrableOn] using (triangle (square hf hg)).1

/-- For an integrable field in a real Hilbert space and a finite time measure
with null singletons, twice the integral of the pairing with the later integral
is the squared norm of the full integral. -/
public theorem integral_inner_later [NullSingletonClass μ] {f : ℝ → H} (hf : Integrable f μ) :
    2 * (∫ t, ⟪f t, later μ f t⟫ ∂μ) = ‖∫ t, f t ∂μ‖ ^ 2 := by
  have h : (∫ t, ⟪f t, later μ f t⟫ ∂μ) =
      ∫ t, ⟪f t, ∫ s in Iic t, f s ∂μ⟫ ∂μ := by
    have hh := (triangle (square hf hf)).2
    simp only [integral_inner hf.integrableOn] at hh
    refine hh.trans (integral_congr_ae (.of_forall fun t => ?_))
    dsimp only
    rw [← integral_inner hf.integrableOn, setIntegral_congr_set Iio_ae_eq_Iic]
    exact integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)
  have hi := (inner_later_integrable hf hf)
  have hj : Integrable (fun t => ⟪f t, ∫ s in Iic t, f s ∂μ⟫) μ := by
    refine ((hf.inner_const (𝕜 := ℝ) (∫ t, f t ∂μ)).sub hi).congr (.of_forall fun t => ?_)
    simp only [Pi.sub_apply, later, ← inner_sub_right]
    rw [← integral_add_compl measurableSet_Iic hf, compl_Iic, add_sub_cancel_right]
  rw [two_mul]
  have he (t : ℝ) : (∫ s in Iic t, f s ∂μ) + later μ f t = ∫ s, f s ∂μ := by
    simpa only [compl_Iic, later] using integral_add_compl (measurableSet_Iic (a := t)) hf
  nth_rw 1 [h]
  rw [← integral_add hj hi]
  simp only [← inner_add_right, he]
  simp_rw [real_inner_comm (∫ t, f t ∂μ) (f _)]
  rw [integral_inner hf, real_inner_self_eq_norm_sq]

/-- For an integrable field in a real Hilbert space and a finite time measure
with null singletons, the integral of the pairing with the later integral over
any final interval is nonnegative. -/
public theorem inner_later_nonneg [NullSingletonClass μ] {f : ℝ → H} (hf : Integrable f μ)
    (a : ℝ) : 0 ≤ ∫ t in Ioi a, ⟪f t, later μ f t⟫ ∂μ := by
  have h := integral_inner_later (hf.integrableOn (s := Ioi a))
  have he : (fun t => ⟪f t, later μ f t⟫) =ᵐ[μ.restrict (Ioi a)]
      fun t => ⟪f t, later (μ.restrict (Ioi a)) f t⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [later, later, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi (le_of_lt ht))]
  rw [integral_congr_ae he]
  nlinarith [sq_nonneg ‖∫ t in Ioi a, f t ∂μ‖]

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
