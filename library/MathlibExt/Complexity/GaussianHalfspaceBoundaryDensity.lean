/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.StdGaussianHyperplane
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Set MeasureTheory ProbabilityTheory Filter Metric
open MathlibExt.Probability.Distributions.StdGaussianHyperplane
open scoped Topology

/-- **Gaussian boundary density at a linear decision threshold.**
Let $u$ be a unit vector in standard Gaussian $n$-space and let $t$ be real. The open and
closed lower halfspaces with normal $u$ and threshold $t$ both have volume $\Phi(t)$.
Write $H$ for their boundary hyperplane. The Gaussian mass at distance less than $h/2$
from $H$, divided by $h$, tends as $h\downarrow0$ to the standard Gaussian density at
$t$. In particular the central hyperplane has boundary density $1/\sqrt{2\pi}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 11.49, p. 345, using the halfspace boundary-tube formula
(11.13), p. 344. The statement here uses that tube representation, not an equivalence of
surface-area definitions for general sets. -/
theorem gaussian_halfspace_boundary_density {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (t : ℝ) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let H := {x | inner ℝ u x = t}
    let α := (gaussianReal 0 1).real (Iic t)
    μ.real {x | inner ℝ u x ≤ t} = α ∧ μ.real {x | inner ℝ u x < t} = α ∧
      Tendsto (fun h => μ.real {x | infDist x H < h / 2} / h) (𝓝[>] 0)
        (𝓝 (gaussianPDFReal 0 1 t)) ∧
      (t = 0 → gaussianPDFReal 0 1 t = (sqrt (2 * π))⁻¹) := by
  intro μ H α
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let v x := inner ℝ u x
  have mv : Measurable v := (continuous_const.inner continuous_id).measurable
  have law := map_inner_stdGaussian hu
  have vol (B : Set ℝ) (mb : MeasurableSet B) : μ.real (v ⁻¹' B)=(gaussianReal 0 1).real B := by
    rw [measureReal_def, ← Measure.map_apply mv mb,law]; rfl
  have distance (x) : infDist x H=|v x-t| := by
    let y := x-(v x-t) • u
    have normSq : inner ℝ u u=1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
    have hy : y∈H := by
      change inner ℝ u (x-(v x-t) • u)=t
      rw [inner_sub_right,real_inner_smul_right,normSq]; dsimp [v]; ring
    apply le_antisymm
    · apply (infDist_le_dist_of_mem hy).trans_eq
      simp [y,norm_smul,hu,Real.norm_eq_abs]
    · apply (le_infDist ⟨y,hy⟩).mpr; intro z hz
      change inner ℝ u z=t at hz; rw [← hz, ← inner_sub_right]
      simpa only [hu,one_mul,dist_eq_norm] using abs_real_inner_le_norm u (x-z)
  refine ⟨vol _ measurableSet_Iic,?_,?_,?_⟩
  · change μ.real (v ⁻¹' Iio t)=_
    rw [vol _ measurableSet_Iio,measureReal_def,measure_congr Iio_ae_eq_Iic]; rfl
  · let φ := gaussianPDFReal 0 1; let F x := ∫ z in t..x,φ z
    have cont : Continuous φ := by dsimp only [φ]; simp only [gaussianPDFReal_def]; fun_prop
    have der : HasDerivAt F (φ t) t := intervalIntegral.integral_hasDerivAt_right
      (cont.intervalIntegrable ..) cont.stronglyMeasurable.stronglyMeasurableAtFilter
      cont.continuousAt
    have un (s : ℝ) : HasDerivAt (fun h : ℝ => F (t+s*h)) (φ t*s) 0 := by
      have T : HasDerivAt (fun h : ℝ => t+s*h) s 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_mul s).const_add t
      simpa only [Function.comp_def] using
        (show HasDerivAt F (φ t) (t+s*0) by simpa using der).comp 0 T
    have D := (un (1/2)).sub (un (-1/2))
    have lim := D.tendsto_slope_zero_right
    rw [show φ t*(1/2)-φ t*(-1/2)=φ t by ring] at lim
    apply lim.congr'; filter_upwards [self_mem_nhdsWithin] with h hp
    have pos : 0<h := hp
    have eq : {x | infDist x H < h/2}=v ⁻¹' Ioo (t-h/2) (t+h/2) := by
      ext x; change (infDist x H<h/2) ↔ _; rw [distance,abs_lt]; change _ ↔ _ ∧ _
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    rw [eq,vol _ measurableSet_Ioo,measureReal_def,gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => (gaussianPDFReal_nonneg ..))]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : t-h/2≤t+h/2)]
    have add := intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable (μ := volume) t (t-h/2))
      (cont.intervalIntegrable (μ := volume) (t-h/2) (t+h/2))
    simp only [Pi.sub_apply,zero_add,mul_zero,add_zero,sub_self,sub_zero,smul_eq_mul]
    change h⁻¹*(F (t+1/2*h)-F (t+ -1/2*h))=_
    rw [show t+1/2*h=t+h/2 by ring,show t+ -1/2*h=t-h/2 by ring]; dsimp only [F]
    rw [← add]; ring
  · rintro rfl; simp [gaussianPDFReal_def]

end MathlibExt.Complexity
