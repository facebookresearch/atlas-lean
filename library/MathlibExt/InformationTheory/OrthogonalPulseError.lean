/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Ring.Pow

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

/-- **Exact Gaussian decoding error of an orthogonal pulse.**
Among $k+1$ coordinates, one receives a pulse of real amplitude $a$ and the other $k$ receive
zero. All noises are independent centered Gaussians with common variance $v>0$. The chance
that the pulsed coordinate is largest equals $E[\Phi((a+Z)/\sqrt v)^k]$, where $Z$ has the
same noise law and $\Phi$ is the standard Gaussian distribution function. Strict and weak
comparisons give the same success. The error is at most the expectation of the smaller of one
and $k(1-\Phi((a+Z)/\sqrt v))$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §21.1, (21.4)–(21.6), p. 413, gives the positive-pulse decoding formula with
$M-1$ competitors and an error bound using $M$ times a Gaussian tail. This formalization treats
the largest-coordinate event for any real amplitude, accounts for ties, and proves the bound
using the actual number of competitors.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem orthogonal_pulse_error (k : ℕ) (a : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    let μ := gaussianReal 0 v
    let ν := Measure.pi (fun _ : Fin k => μ)
    let r := fun z : ℝ => cdf (gaussianReal 0 1) ((a + z) / √(v : ℝ))
    let s := (μ.prod ν).real {z | ∀ i, z.2 i ≤ a + z.1}
    s = (∫ z, (r z) ^ k ∂μ) ∧ (μ.prod ν).real {z | ∀ i, z.2 i < a + z.1} = s ∧
      1 - s ≤ ∫ z, min 1 (k * (1 - r z)) ∂μ := by
  intro μ ν r s
  have cdf0 z : μ.real (Iic (a+z))=r z := by
    rw [← cdf_eq_real,cdf_gaussianReal_eq_std _ _ hv.ne']; simp [r]
  have cdf1 z : μ.real (Iio (a+z))=r z := by
    simpa [μ,r] using measureReal_Iio_gaussianReal 0 (a+z) hv.ne'
  have sections (S : Set (ℝ × (Fin k → ℝ))) (hs : MeasurableSet S)
      (mass : ∀ z, ν.real (Prod.mk z ⁻¹' S) = (r z)^k) :
      (μ.prod ν).real S = ∫ z, (r z)^k ∂μ := by
    rw [measureReal_def,Measure.prod_apply hs,
      ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]; exact integral_congr_ae (ae_of_all _ mass)
  have le : s = ∫ z, (r z)^k ∂μ := by
    apply sections {z | ∀ i, z.2 i ≤ a+z.1} (by
      rw [Set.ofPred_forall]; apply MeasurableSet.iInter; intro i
      apply measurableSet_le <;> fun_prop)
    intro z
    have eq : Prod.mk z ⁻¹' {z : ℝ × (Fin k → ℝ) | ∀ i, z.2 i ≤ a+z.1} =
        Set.univ.pi (fun _ => Iic (a+z)) := by ext f; simp; rfl
    rw [eq,measureReal_def,Measure.pi_pi]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.toReal_pow,measureReal_def] using congrArg (fun x : ℝ => x^k) (cdf0 z)
  have lt : (μ.prod ν).real {z | ∀ i, z.2 i < a+z.1} = ∫ z, (r z)^k ∂μ := by
    apply sections {z | ∀ i, z.2 i < a+z.1} (by
      rw [Set.ofPred_forall]; apply MeasurableSet.iInter; intro i
      apply measurableSet_lt <;> fun_prop)
    intro z
    have eq : Prod.mk z ⁻¹' {z : ℝ × (Fin k → ℝ) | ∀ i, z.2 i < a+z.1} =
        Set.univ.pi (fun _ => Iio (a+z)) := by ext f; simp
    rw [eq,measureReal_def,Measure.pi_pi]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.toReal_pow,measureReal_def] using congrArg (fun x : ℝ => x^k) (cdf1 z)
  refine ⟨le,lt.trans le.symm,?_⟩
  have r0 z : 0≤r z := cdf_nonneg ..; have r1 z : r z≤1 := cdf_le_one ..
  have meas : Measurable r :=
    (continuous_cdf_gaussianReal 0 (v := 1) one_ne_zero).measurable.comp (by fun_prop)
  have ip : Integrable (fun z => (r z)^k) μ :=
    Integrable.of_bound (meas.pow_const _).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (r0 _) _)]
      exact pow_le_one₀ (r0 _) (r1 _))
  have cap z : 0 ≤ min 1 (k*(1-r z)) :=
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (r1 z)))
  have ic : Integrable (fun z => min 1 (k*(1-r z))) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (cap z)]; exact min_le_left ..)
  have eq : 1-s = ∫ z, 1-(r z)^k ∂μ := by
    rw [integral_sub (integrable_const _) ip,le]; simp [μ]
  rw [eq]
  apply integral_mono ((integrable_const _).sub ip) ic; intro z
  change 1-(r z)^k ≤ min 1 (k*(1-r z)); apply le_min
  · linarith [pow_nonneg (r0 z) k]
  · have bern := one_add_mul_sub_le_pow (by linarith [r0 z] : -1 ≤ r z) k; linarith

end InformationTheory
