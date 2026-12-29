/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.Function.EssSupUniformConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for `MathlibExt.MeasureTheory.Function.EssSupUniformConvergence`

The theorem for the constants `1 / (k + 1)` tending to `0`, with Lebesgue outer measure on the
line and the whole line as the set `A`.
-/

public section

open MeasureTheory Filter Set MathlibExt.MeasureTheory
open scoped ENNReal Topology

namespace MathlibExtTest.MeasureTheory.Function.EssSupUniformConvergence

-- For any measure, the essential-supremum distance from the constant `1 / (k + 1)` to `0`
-- tends to `0`.
private theorem tendsto_eLpNorm_const_sub {X : Type*} {m : MeasurableSpace X}
    (ν : Measure X) :
    Tendsto (fun k : ℕ => eLpNorm ((fun (j : ℕ) (_ : X) => 1 / ((j : ℝ) + 1)) k -
      fun _ => (0 : ℝ)) ∞ ν) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => zero_le)
    fun k => ?_
  rw [eLpNorm_exponent_top (aestronglyMeasurable_const.sub aestronglyMeasurable_const)]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp [abs_of_pos hk]

-- Lebesgue outer measure on `ℝ¹`, the whole line, and the constants `1 / (k + 1)`: uniform
-- convergence off a null set.
example : ∃ N : Set (EuclideanSpace ℝ (Fin 1)),
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).toOuterMeasure N = 0 ∧
      TendstoUniformlyOn (fun (k : ℕ) (_ : EuclideanSpace ℝ (Fin 1)) => 1 / ((k : ℝ) + 1))
        (fun _ => 0) atTop (univ \ N) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).toOuterMeasure
  obtain ⟨N, -, hN, hunif, -⟩ := exists_null_tendstoUniformlyOn_diff_of_tendsto_eLpNorm_top μ
    (A := univ) (f := fun (k : ℕ) _ => 1 / ((k : ℝ) + 1)) (g := fun _ => 0)
    (@MeasurableSet.univ _ μ.caratheodory) (fun k => memLp_top_const _) (memLp_top_const _)
    (tendsto_eLpNorm_const_sub _)
  exact ⟨N, hN, hunif⟩

-- The same data: convergence at almost every point of the line.
example : ∀ᵐ x ∂((@OuterMeasure.toMeasure _
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toOuterMeasure.caratheodory
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toOuterMeasure le_rfl).restrict univ),
    Tendsto (fun k : ℕ => (fun (j : ℕ) (_ : EuclideanSpace ℝ (Fin 1)) => 1 / ((j : ℝ) + 1)) k x)
      atTop (𝓝 0) :=
  (exists_null_tendstoUniformlyOn_diff_of_tendsto_eLpNorm_top _ (A := univ)
    (g := fun _ => 0)
    (@MeasurableSet.univ _
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toOuterMeasure.caratheodory)
    (fun _ => memLp_top_const _)
    (memLp_top_const _) (tendsto_eLpNorm_const_sub _)).choose_spec.2.2.2

end MathlibExtTest.MeasureTheory.Function.EssSupUniformConvergence
