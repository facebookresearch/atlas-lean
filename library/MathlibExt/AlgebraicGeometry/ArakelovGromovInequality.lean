/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.Analysis.Complex.HartogsSeparateAnalyticity


/-!
# Gromov's inequality for Hermitian holomorphic line bundles

A common finite cover by complex coordinate charts presents the bundles in local holomorphic
frames. Nonvanishing transition functions with the cocycle condition glue the local complex
lines. Positive weights give the norms of the local frames, and metric compatibility glues
them to smooth Hermitian metrics. The tensor powers use products of the corresponding
transition powers and frame norm powers. Values of local functions off their chart domains
(or overlaps) are irrelevant.

The volume measure has smooth positive Lebesgue densities in these same charts. This is the
measure of a smooth positive volume form for the canonical complex orientation.

## Main definitions

* `MetaMathlibExt.Gromov.ChartCover`: a finite cover of `M` by complex coordinate charts.
* `MetaMathlibExt.Gromov.PositiveVolume`: a measure with smooth positive densities in the charts.
* `MetaMathlibExt.Gromov.HermitianLines`: Hermitian holomorphic line bundles in local frames.
* `MetaMathlibExt.Gromov.Section`: a holomorphic section of a tensor product of their powers.
* `MetaMathlibExt.Gromov.Section.pointwiseNorm`: its pointwise norm in the tensor metric.

## Main result

* `MetaMathlibExt.gromov_sup_pow_le_integral`: Gromov's inequality
  `|s|^p(x) ≤ C ⌈p⌉^(2n) (1 + ∑ m)^(2n) ∫ |s|^p dΩ`.

## Proof

For `f` analytic on a neighbourhood of a closed disc and `p > 0`, the sub-mean-value inequality
for `log⁺ |f / δ|` over circles, the tangent-line inequality for `exp (p ·)` and the bound
`max (t, δ)^p ≤ t^p + δ^p` give `|f(c)|^p ≤` the circle average of `|f|^p`. Integrating over the
radii in polar coordinates gives the disc version, and Fubini's theorem in each coordinate the
polydisc version: the volume of a closed polydisc times `|f(c)|^p` is at most the integral of
`|f|^p` over it.

On `M`, every point has a chart and a radius `ρ > 0` such that the closed polydisc of radius
`2ρ` around its chart image lies in the chart target; by compactness alone (no separation axiom),
finitely many of the corresponding open polydisc neighbourhoods cover `M`. This gives a radius
`ε > 0` such that every closed polydisc of radius `ε` around the chart image of a point lies in
one of these finitely many compact polydiscs, on which the volume densities are bounded below by
`d₀ > 0` and the derivatives of the logarithms of the frame weights are bounded by `L₀`, with
`ε L₀ ≤ 1`. On the polydisc of radius `r = ε / (⌈p⌉ (1 + ∑ m))` the `p`-th power of the product
of the weights changes by a factor at most `e`, so the polydisc inequality bounds `|s|^p(x)` by
`e / (d₀ (π r²)^n)` times the integral of `|s|^p` over `M`, and
`C = e / (d₀ (π ε²)^n)`.

## References

* A. Moriwaki, *Continuity of volumes on arithmetic varieties*, J. Algebraic Geom. 18 (2009),
  407–457, [arXiv:math/0612269v2](https://arxiv.org/abs/math/0612269v2), Corollary 1.1.2, p. 8.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff Manifold

namespace MetaMathlibExt
namespace Gromov

variable {n k l : ℕ} {M : Type*} [TopologicalSpace M]

/-- **Finite complex coordinate cover.** This is a family of `k` open partial homeomorphisms
from `M` to complex `n`-space. The `compatible` condition places each chart in the maximal
complex-analytic atlas of the given charted space, and the chart sources cover `M`. -/
structure ChartCover (n k : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] where
  chart : Fin k → OpenPartialHomeomorph M (Fin n → ℂ)
  compatible : ∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω M
  covers : ∀ x : M, ∃ i, x ∈ (chart i).source

variable [ChartedSpace (Fin n → ℂ) M]

/-- **Smooth positive volume measure.** The measure on `M` has a smooth, strictly positive real
density on each chart target. The `map_restrict` condition says that pushing the measure
restricted to the chart source forward by the chart gives Lebesgue measure weighted by that
density and restricted to the chart target. On a complex manifold with its Borel measurable
space, these densities describe a positive volume form for the complex orientation. -/
structure PositiveVolume [MeasurableSpace M] (U : ChartCover n k M) where
  measure : Measure M
  density : Fin k → (Fin n → ℂ) → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (density i) (U.chart i).target
  positive : ∀ i z, z ∈ (U.chart i).target → 0 < density i z
  map_restrict : ∀ i, (measure.restrict (U.chart i).source).map (U.chart i) =
    (volume.withDensity fun z ↦ ENNReal.ofReal (density i z)).restrict (U.chart i).target

/-- **Hermitian holomorphic line bundles in local frames.** In a family of `l` lines, the scalar
`transition a i j x` takes the fiber coordinate of line `a` from frame `i` to frame `j`.
On each chart overlap it is holomorphic in chart coordinates and nonzero. The `cocycle`
condition says that on a triple overlap the change from `i` through `j` to `h` equals
the change from `i` to `h`. The weight of each frame is its smooth positive norm.
The `metric_compatible` condition says that the norm of the transition scalar times
the weight in frame `j` equals the weight in frame `i`. -/
structure HermitianLines (U : ChartCover n k M) (l : ℕ) where
  transition : Fin l → Fin k → Fin k → M → ℂ
  transition_analytic : ∀ a i j,
    AnalyticOnNhd ℂ (fun z ↦ transition a i j ((U.chart i).symm z))
      {z ∈ (U.chart i).target | (U.chart i).symm z ∈ (U.chart j).source}
  transition_ne_zero : ∀ a i j x,
    x ∈ (U.chart i).source → x ∈ (U.chart j).source → transition a i j x ≠ 0
  cocycle : ∀ a i j h x,
    x ∈ (U.chart i).source → x ∈ (U.chart j).source → x ∈ (U.chart h).source →
    transition a j h x * transition a i j x = transition a i h x
  weight : Fin l → Fin k → M → ℝ
  weight_smooth : ∀ a i,
    ContDiffOn ℝ ∞ (fun z ↦ weight a i ((U.chart i).symm z)) (U.chart i).target
  weight_pos : ∀ a i x, x ∈ (U.chart i).source → 0 < weight a i x
  metric_compatible : ∀ a i j x,
    x ∈ (U.chart i).source → x ∈ (U.chart j).source →
    ‖transition a i j x‖ * weight a j x = weight a i x

variable {U : ChartCover n k M} {H : HermitianLines U l} {m : Fin l → ℕ}

/-- **Holomorphic section of a tensor product of line-bundle powers.** For a multidegree `m`
of nonnegative integers, the section is represented by a holomorphic scalar in each local
tensor frame. The `compatible` condition says that, on an overlap, the scalar in frame `j`
is the scalar in frame `i` times the product of the line transitions from `i` to `j`,
with transition `a` raised to the power `m a`. -/
structure Section (H : HermitianLines U l) (m : Fin l → ℕ) where
  coord : Fin k → M → ℂ
  analytic : ∀ i,
    AnalyticOnNhd ℂ (fun z ↦ coord i ((U.chart i).symm z)) (U.chart i).target
  compatible : ∀ i j x, x ∈ (U.chart i).source → x ∈ (U.chart j).source →
    coord j x = (∏ a, H.transition a i j x ^ m a) * coord i x

/-- **Pointwise norm in the tensor product metric.** In any frame whose chart contains `x`,
multiply the complex norm of the section coordinate by the product of the frame weights
at `x`, with weight `a` raised to the power `m a`. The section and metric compatibility
conditions make this value independent of the chosen chart. -/
def Section.pointwiseNorm (s : Section H m) (x : M) : ℝ :=
  let i := (U.covers x).choose
  ‖s.coord i x‖ * ∏ a, H.weight a i x ^ m a

end Gromov

open Metric

/-- Sub-mean-value inequality for `‖g‖ ^ p` over circles: if `0 ≤ R`, `0 ≤ p` and `g` is analytic
on a neighbourhood of `closedBall c R`, then `‖g c‖ ^ p` is at most the average of `‖g‖ ^ p` over
the circle of radius `R` about `c`. The cases `p = 0` and `R = 0` are equalities. -/
private theorem norm_rpow_le_circleAverage {g : ℂ → ℂ} {c : ℂ} {R p : ℝ} (hR : 0 ≤ R)
    (hp : 0 ≤ p) (hg : AnalyticOnNhd ℂ g (closedBall c R)) :
    ‖g c‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) c R := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [Real.circleAverage_const]
  rcases hR.eq_or_lt with rfl | hR
  · exact (Real.circleAverage_zero (f := fun z ↦ ‖g z‖ ^ p) (c := c)).ge
  have hsph : sphere c |R| ⊆ closedBall c R := by
    rw [abs_of_pos hR]; exact sphere_subset_closedBall
  have hgc : ContinuousOn g (sphere c |R|) := hg.continuousOn.mono hsph
  have hint : CircleIntegrable (fun z ↦ ‖g z‖ ^ p) c R :=
    (hgc.norm.rpow_const fun _ _ ↦ Or.inr hp.le).circleIntegrable'
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε ^ p⁻¹ with hδ
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hε _
  have hδp : δ ^ p = ε := by
    rw [hδ, ← Real.rpow_mul hε.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  set h : ℂ → ℂ := fun z ↦ (δ⁻¹ : ℂ) * g z with hh_def
  have hh : AnalyticOnNhd ℂ h (closedBall c R) := analyticOnNhd_const.mul hg
  have hnh : ∀ z, ‖h z‖ = δ⁻¹ * ‖g z‖ := fun z ↦ by
    simp [hh_def, abs_of_pos hδpos]
  set u : ℂ → ℝ := fun z ↦ Real.posLog ‖h z‖ with hu_def
  have huc : ContinuousOn u (sphere c |R|) :=
    Real.continuous_posLog.comp_continuousOn (hh.continuousOn.mono hsph).norm
  have hu_int : CircleIntegrable u c R := huc.circleIntegrable'
  set a := Real.circleAverage u c R
  have hexp_int : CircleIntegrable (fun z ↦ Real.exp (p * u z)) c R :=
    (Real.continuous_exp.comp_continuousOn (huc.const_smul p)).circleIntegrable'
  have hjensen : Real.exp (p * a) ≤ Real.circleAverage (fun z ↦ Real.exp (p * u z)) c R := by
    have h1 : ∀ z, Real.exp (p * a) + (Real.exp (p * a) * p) • (u z - a) ≤
        Real.exp (p * u z) := by
      intro z
      have := Real.add_one_le_exp (p * (u z - a))
      calc _ = Real.exp (p * a) * (p * (u z - a) + 1) := by rw [smul_eq_mul]; ring
        _ ≤ Real.exp (p * a) * Real.exp (p * (u z - a)) := by gcongr
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have hlin_int : CircleIntegrable (fun z ↦ u z - a) c R :=
      hu_int.sub (circleIntegrable_const a c R)
    have hint2 : CircleIntegrable (fun z ↦ (Real.exp (p * a) * p) • (u z - a)) c R :=
      hlin_int.const_smul (a := Real.exp (p * a) * p)
    calc Real.exp (p * a) = Real.circleAverage
          (fun z ↦ Real.exp (p * a) + (Real.exp (p * a) * p) • (u z - a)) c R := by
          rw [Real.circleAverage_fun_add (circleIntegrable_const _ c R) hint2,
            Real.circleAverage_fun_smul, Real.circleAverage_fun_sub hu_int
              (circleIntegrable_const a c R), Real.circleAverage_const, Real.circleAverage_const]
          simp [a]
      _ ≤ _ := Real.circleAverage_mono ((circleIntegrable_const _ c R).add hint2) hexp_int
          fun z _ ↦ h1 z
  have hexp : ∀ z, Real.exp (p * u z) = max 1 ‖h z‖ ^ p := fun z ↦ by
    change Real.exp (p * Real.posLog ‖h z‖) = _
    rw [Real.posLog_eq_log_max_one (norm_nonneg _),
      Real.rpow_def_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)), mul_comm]
  have hlog := MathlibExt.Analysis.Complex.HartogsWanted.hartogs_posLog_norm_le_circleAverage hR hh
  have hmain : max 1 ‖h c‖ ^ p ≤ Real.circleAverage (fun z ↦ max 1 ‖h z‖ ^ p) c R := by
    rw [← hexp]
    simp_rw [← hexp]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hp.le)).trans hjensen
  have hmax : ∀ z, δ ^ p * max 1 ‖h z‖ ^ p = max δ ‖g z‖ ^ p := fun z ↦ by
    rw [← Real.mul_rpow hδpos.le (by positivity), mul_max_of_nonneg _ _ hδpos.le, hnh,
      ← mul_assoc, mul_inv_cancel₀ hδpos.ne', one_mul, mul_one]
  have hpt : ∀ z, max δ ‖g z‖ ^ p ≤ ‖g z‖ ^ p + ε := fun z ↦ by
    rcases le_total δ ‖g z‖ with hz | hz
    · rw [max_eq_right hz]; linarith
    · rw [max_eq_left hz, hδp]; linarith [Real.rpow_nonneg (norm_nonneg (g z)) p]
  have hmax_int : CircleIntegrable (fun z ↦ max 1 ‖h z‖ ^ p) c R := by
    simpa [hexp] using hexp_int
  calc ‖g c‖ ^ p ≤ max δ ‖g c‖ ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) hp.le
    _ = δ ^ p * max 1 ‖h c‖ ^ p := (hmax c).symm
    _ ≤ δ ^ p * Real.circleAverage (fun z ↦ max 1 ‖h z‖ ^ p) c R := by gcongr
    _ = Real.circleAverage (fun z ↦ max δ ‖g z‖ ^ p) c R := by
        rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
        simp_rw [smul_eq_mul, hmax]
    _ ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p + ε) c R := by
        refine Real.circleAverage_mono ?_ (hint.add (circleIntegrable_const ε c R))
          fun z _ ↦ hpt z
        have := hmax_int.const_smul (a := δ ^ p)
        simp_rw [← hmax]
        exact this
    _ = _ := by rw [Real.circleAverage_fun_add hint (circleIntegrable_const ε c R),
        Real.circleAverage_const]

/-- Polar coordinates on a closed disc: if `F` is continuous on `closedBall c R`, then its integral
over the disc is the iterated integral of `r F (c + r e^{iθ})` over `r ∈ (0, R]`, `θ ∈ (-π, π)`. -/
private theorem setLIntegral_closedBall_polar {F : ℂ → ENNReal} {c : ℂ} {R : ℝ}
    (hF : ContinuousOn F (closedBall c R)) :
    ∫⁻ z in closedBall c R, F z = ∫⁻ r in Set.Ioc 0 R, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r * F (circleMap c r θ) := by
  have hcm : Continuous fun q : ℝ × ℝ ↦ circleMap c q.1 q.2 := by
    simp only [circleMap]; fun_prop
  have hmaps : ∀ q ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
      circleMap c q.1 q.2 ∈ closedBall c R := fun q hq ↦ by
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
      abs_of_pos hq.1.1]
    exact hq.1.2
  have haem : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * F (circleMap c q.1 q.2))
      ((volume.prod volume).restrict (Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
    measurable_fst.ennreal_ofReal.aemeasurable.mul
      ((hF.comp hcm.continuousOn hmaps).aemeasurable (measurableSet_Ioc.prod measurableSet_Ioo))
  calc ∫⁻ z in closedBall c R, F z = ∫⁻ w, (closedBall c R).indicator F (c + w) := by
        rw [lintegral_add_left_eq_self, lintegral_indicator measurableSet_closedBall]
    _ = ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 •
          (closedBall c R).indicator F (c + Complex.polarCoord.symm q) :=
        (Complex.lintegral_comp_polarCoord_symm (fun w ↦ (closedBall c R).indicator F (c + w))).symm
    _ = ∫⁻ q in Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal q.1 * F (circleMap c q.1 q.2) := by
        rw [← lintegral_indicator polarCoord.open_target.measurableSet,
          ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
        congr 1
        funext q
        have hq : c + Complex.polarCoord.symm q = circleMap c q.1 q.2 := by
          simp only [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
          push_cast; ring
        have hq2 : c + q.1 * (Complex.cos q.2 + Complex.sin q.2 * Complex.I) =
            circleMap c q.1 q.2 := by rw [← hq]; simp
        have hd : dist (circleMap c q.1 q.2) c = |q.1| := by
          rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero]
        by_cases h1 : 0 < q.1 <;> by_cases h2 : q.2 ∈ Set.Ioo (-Real.pi) Real.pi <;>
          by_cases h3 : q.1 ≤ R <;>
          simp [Set.indicator, polarCoord_target, hq2, hd, h1, h2, h3, abs_of_pos]
    _ = _ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by
          rw [Measure.prod_restrict]; exact haem)]

/-- Sub-mean-value inequality for `‖g‖ ^ p` over discs: if `0 ≤ p` and `g` is analytic on a
neighbourhood of `closedBall c R`, then the area of the disc times `‖g c‖ ^ p` is at most the
integral of `‖g‖ ^ p` over the disc. -/
private theorem volume_mul_le_setLIntegral_closedBall {g : ℂ → ℂ} {c : ℂ} {R p : ℝ}
    (hp : 0 ≤ p) (hg : AnalyticOnNhd ℂ g (closedBall c R)) :
    volume (closedBall c R) * ENNReal.ofReal (‖g c‖ ^ p) ≤
      ∫⁻ z in closedBall c R, ENNReal.ofReal (‖g z‖ ^ p) := by
  have hG : ContinuousOn (fun z ↦ ENNReal.ofReal (‖g z‖ ^ p)) (closedBall c R) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (hg.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp)
  rw [mul_comm, ← setLIntegral_const, setLIntegral_closedBall_polar continuousOn_const,
    setLIntegral_closedBall_polar hG]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hgr : AnalyticOnNhd ℂ g (closedBall c r) := hg.mono (closedBall_subset_closedBall hr.2)
  have hcont : Continuous fun θ ↦ ‖g (circleMap c r θ)‖ ^ p := by
    refine (hgr.continuousOn.comp_continuous (continuous_circleMap c r) fun θ ↦ ?_).norm.rpow_const
      fun _ ↦ Or.inr hp
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr.1]
  have hint : MeasureTheory.IntegrableOn (fun θ ↦ ‖g (circleMap c r θ)‖ ^ p)
      (Set.Ioo (-Real.pi) Real.pi) :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcirc := norm_rpow_le_circleAverage hr.1.le hp hgr
  have hper := ((periodic_circleMap c r).comp fun z ↦ ‖g z‖ ^ p).intervalIntegral_add_eq
    (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hper
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp only [Function.comp_def] at hper
  rw [hper]
  rw [Real.circleAverage_def, smul_eq_mul] at hcirc
  calc ‖g c‖ ^ p * (Real.pi - -Real.pi) = (2 * Real.pi) * ‖g c‖ ^ p := by ring
    _ ≤ (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap c r θ)‖ ^ p) := by gcongr
    _ = _ := by field_simp

private theorem analyticAt_finCons {n : ℕ} (z : ℂ) (w : Fin n → ℂ) :
    AnalyticAt ℂ (fun v : Fin n → ℂ ↦ (Fin.cons z v : Fin (n + 1) → ℂ)) w := by
  refine analyticAt_pi_iff.mpr fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa using analyticAt_const
  · simp only [Fin.cons_succ]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt w

private theorem analyticAt_finCons_left {n : ℕ} (z : ℂ) (w : Fin n → ℂ) :
    AnalyticAt ℂ (fun y : ℂ ↦ (Fin.cons y w : Fin (n + 1) → ℂ)) z := by
  refine analyticAt_pi_iff.mpr fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [Fin.cons_zero]
    exact analyticAt_id
  · simpa using analyticAt_const

private theorem finCons_mem_closedBall {n : ℕ} {c : Fin (n + 1) → ℂ} {R : ℝ} {z : ℂ}
    {w : Fin n → ℂ} (hz : z ∈ closedBall (c 0) R) (hw : w ∈ closedBall (Fin.tail c) R) :
    (Fin.cons z w : Fin (n + 1) → ℂ) ∈ closedBall c R := by
  have hR : 0 ≤ R := dist_nonneg.trans hz
  rw [mem_closedBall, dist_pi_le_iff hR] at hw ⊢
  refine Fin.cases ?_ (fun i ↦ ?_)
  · simpa using hz
  · simpa [Fin.tail] using hw i

/-- Sub-mean-value inequality for `‖F‖ ^ p` over polydiscs (closed balls of `Fin n → ℂ` for the
sup metric): if `0 ≤ p` and `F` is analytic on a neighbourhood of `closedBall c R`, then the
volume of the polydisc times `‖F c‖ ^ p` is at most the integral of `‖F‖ ^ p` over it. No sign
condition on `R` is needed: for `R < 0` the polydisc is empty. -/
private theorem volume_mul_le_setLIntegral_polydisc (n : ℕ) : ∀ {F : (Fin n → ℂ) → ℂ}
    {c : Fin n → ℂ} {R p : ℝ}, 0 ≤ p → AnalyticOnNhd ℂ F (closedBall c R) →
    volume (closedBall c R) * ENNReal.ofReal (‖F c‖ ^ p) ≤
      ∫⁻ z in closedBall c R, ENNReal.ofReal (‖F z‖ ^ p) := by
  induction n with
  | zero =>
    intro F c R p _ _
    have hF : ∀ z, F z = F c := fun z ↦ congrArg F (Subsingleton.elim z c)
    simp_rw [hF]
    rw [setLIntegral_const, mul_comm]
  | succ n ih =>
    intro F c R p hp hF
    rcases lt_or_ge R 0 with hneg | hR
    · simp [Metric.closedBall_eq_empty.mpr hneg]
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℂ)) 0
    have hesymm : ∀ y : ℂ × (Fin n → ℂ), e.symm y = Fin.cons y.1 y.2 := fun y ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hpre : closedBall c R = e ⁻¹' (closedBall (c 0) R ×ˢ closedBall (Fin.tail c) R) := by
      ext x
      have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
      constructor
      · intro hx'
        rw [hx, hesymm, mem_closedBall, dist_pi_le_iff hR] at hx'
        refine ⟨?_, ?_⟩
        · simpa using hx' 0
        · change (e x).2 ∈ closedBall (Fin.tail c) R
          rw [mem_closedBall, dist_pi_le_iff hR]
          intro j
          simpa [Fin.tail] using hx' j.succ
      · rintro ⟨h0, h1⟩
        rw [hx, hesymm]
        exact finCons_mem_closedBall h0 h1
    have hcons : Continuous fun y : ℂ × (Fin n → ℂ) ↦ (Fin.cons y.1 y.2 : Fin (n + 1) → ℂ) :=
      Continuous.finCons (A := fun _ ↦ ℂ) continuous_fst continuous_snd
    have haem : AEMeasurable (fun y : ℂ × (Fin n → ℂ) ↦
        ENNReal.ofReal (‖F (Fin.cons y.1 y.2)‖ ^ p))
        ((volume.restrict (closedBall (c 0) R)).prod
          (volume.restrict (closedBall (Fin.tail c) R))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aemeasurable ?_ (measurableSet_closedBall.prod measurableSet_closedBall)
      refine ENNReal.continuous_ofReal.comp_continuousOn
        (((hF.continuousOn.comp hcons.continuousOn ?_).norm).rpow_const fun _ _ ↦ Or.inr hp)
      exact fun y hy ↦ finCons_mem_closedBall hy.1 hy.2
    have hvol : volume (closedBall c R) =
        volume (closedBall (c 0) R) * volume (closedBall (Fin.tail c) R) := by
      rw [volume_pi_closedBall c hR, Fin.prod_univ_succ, volume_pi_closedBall _ hR]
      rfl
    calc volume (closedBall c R) * ENNReal.ofReal (‖F c‖ ^ p)
        = volume (closedBall (Fin.tail c) R) * (volume (closedBall (c 0) R) *
            ENNReal.ofReal (‖F (Fin.cons (c 0) (Fin.tail c))‖ ^ p)) := by
          rw [hvol, Fin.cons_self_tail]; ring
      _ ≤ volume (closedBall (Fin.tail c) R) * ∫⁻ z in closedBall (c 0) R,
            ENNReal.ofReal (‖F (Fin.cons z (Fin.tail c))‖ ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hg : AnalyticOnNhd ℂ (fun z ↦ F (Fin.cons z (Fin.tail c)))
              (closedBall (c 0) R) := fun z hz ↦
            (hF _ (finCons_mem_closedBall hz (mem_closedBall_self hR))).comp
              (f := fun y : ℂ ↦ (Fin.cons y (Fin.tail c) : Fin (n + 1) → ℂ))
              (analyticAt_finCons_left z (Fin.tail c))
          exact volume_mul_le_setLIntegral_closedBall (g := fun z ↦ F (Fin.cons z (Fin.tail c)))
            hp hg
      _ = ∫⁻ z in closedBall (c 0) R, volume (closedBall (Fin.tail c) R) *
            ENNReal.ofReal (‖F (Fin.cons z (Fin.tail c))‖ ^ p) :=
          (lintegral_const_mul' _ _ measure_closedBall_lt_top.ne).symm
      _ ≤ ∫⁻ z in closedBall (c 0) R, ∫⁻ w in closedBall (Fin.tail c) R,
            ENNReal.ofReal (‖F (Fin.cons z w)‖ ^ p) := by
          refine setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ?_
          refine ih (F := fun v ↦ F (Fin.cons z v)) hp fun w hw ↦ ?_
          exact (hF _ (finCons_mem_closedBall hz hw)).comp
            (f := fun v : Fin n → ℂ ↦ (Fin.cons z v : Fin (n + 1) → ℂ)) (analyticAt_finCons z w)
      _ = ∫⁻ y in closedBall (c 0) R ×ˢ closedBall (Fin.tail c) R,
            ENNReal.ofReal (‖F (e.symm y)‖ ^ p) ∂(volume.prod volume) := by
          rw [← Measure.prod_restrict]
          simp only [hesymm]
          rw [lintegral_prod _ haem]
      _ = ∫⁻ x in closedBall c R, ENNReal.ofReal (‖F x‖ ^ p) := by
          rw [hpre, ← he.setLIntegral_comp_preimage_emb e.measurableEmbedding]
          simp only [MeasurableEquiv.symm_apply_apply]

private theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ t, 0 < t ∧ ∀ i, t ≤ f i := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i ↦ (f i)⁻¹).bddAbove
  have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
  refine ⟨(max C 1)⁻¹, inv_pos.mpr hC1, fun i ↦ ?_⟩
  have h : (f i)⁻¹ ≤ max C 1 := (hC ⟨i, rfl⟩).trans (le_max_left _ _)
  exact (inv_le_comm₀ (hf i) hC1).mp h

private theorem exists_pos_forall_ge_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ C, 0 < C ∧ ∀ i, f i ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun i ↦ (hC ⟨i, rfl⟩).trans (le_max_left _ _)⟩

private theorem continuousOn_source_of_symm {n : ℕ} {M E : Type*} [TopologicalSpace M]
    [TopologicalSpace E] (e : OpenPartialHomeomorph M (Fin n → ℂ)) {f : M → E}
    (hf : ContinuousOn (fun z ↦ f (e.symm z)) e.target) : ContinuousOn f e.source :=
  (hf.comp e.continuousOn e.mapsTo).congr fun y hy ↦ by simp [e.left_inv hy]

private theorem constant_eq (n : ℕ) (A c S ε d π e : ℝ) :
    e * A / (d * (π * (ε / (c * S)) ^ 2) ^ n) =
      e / (d * (π * ε ^ 2) ^ n) * c ^ (2 * n) * S ^ (2 * n) * A := by
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow, pow_mul, inv_inv]
  ring

section Manifold

variable {n k l : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
  {U : Gromov.ChartCover n k M} {H : Gromov.HermitianLines U l} {m : Fin l → ℕ}

/-- The pointwise norm of a section may be computed in any chart whose source contains the point. -/
private theorem pointwiseNorm_eq (s : Gromov.Section H m) {x : M} {j : Fin k}
    (hj : x ∈ (U.chart j).source) :
    s.pointwiseNorm x = ‖s.coord j x‖ * ∏ a, H.weight a j x ^ m a := by
  have hi := (U.covers x).choose_spec
  change ‖s.coord (U.covers x).choose x‖ * ∏ a, H.weight a (U.covers x).choose x ^ m a = _
  rw [s.compatible _ j x hi hj, norm_mul, norm_prod]
  simp_rw [norm_pow]
  rw [mul_comm (∏ a, ‖H.transition a _ j x‖ ^ m a), mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [← mul_pow, H.metric_compatible _ _ j x hi hj]

/-- The pointwise norm of a section is continuous. -/
private theorem continuous_pointwiseNorm (s : Gromov.Section H m) :
    Continuous s.pointwiseNorm := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨j, hj⟩ := U.covers x
  have hc : ContinuousOn (fun y ↦ ‖s.coord j y‖ * ∏ a, H.weight a j y ^ m a)
      (U.chart j).source := by
    refine (continuousOn_source_of_symm _ (s.analytic j).continuousOn).norm.mul ?_
    exact continuousOn_finsetProd _ fun a _ ↦
      (continuousOn_source_of_symm _ (H.weight_smooth a j).continuousOn).pow _
  have hnhds := (U.chart j).open_source.mem_nhds hj
  exact (hc.continuousAt hnhds).congr
    (Filter.eventuallyEq_of_mem hnhds fun y hy ↦ (pointwiseNorm_eq s hy).symm)

/-- The volume measure is finite on a neighbourhood of every point. -/
private theorem isLocallyFiniteMeasure_measure [MeasurableSpace M] [OpensMeasurableSpace M]
    (Ω : Gromov.PositiveVolume U) : IsLocallyFiniteMeasure Ω.measure := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := U.covers x
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (U.chart i).open_target _
    ((U.chart i).map_source hi)
  have hcb : closedBall (U.chart i x) (r / 2) ⊆ (U.chart i).target :=
    (closedBall_subset_ball (by linarith)).trans hrsub
  obtain ⟨D, hD⟩ := (isCompact_closedBall (U.chart i x) (r / 2)).exists_bound_of_continuousOn
    ((Ω.smooth i).continuousOn.mono hcb)
  refine ⟨(U.chart i).source ∩ U.chart i ⁻¹' ball (U.chart i x) (r / 2),
    ((U.chart i).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hi, mem_ball_self (by linarith)⟩, ?_⟩
  have hae : AEMeasurable (U.chart i) (Ω.measure.restrict (U.chart i).source) :=
    (U.chart i).continuousOn.aemeasurable (U.chart i).open_source.measurableSet
  have h := congrArg (fun ν ↦ ν (ball (U.chart i x) (r / 2))) (Ω.map_restrict i)
  rw [Measure.map_apply_of_aemeasurable hae measurableSet_ball,
    Measure.restrict_apply' (U.chart i).open_source.measurableSet,
    Measure.restrict_apply measurableSet_ball,
    withDensity_apply _ (measurableSet_ball.inter (U.chart i).open_target.measurableSet)] at h
  rw [Set.inter_comm, h]
  calc ∫⁻ z in ball (U.chart i x) (r / 2) ∩ (U.chart i).target, ENNReal.ofReal (Ω.density i z)
      ≤ ∫⁻ z in closedBall (U.chart i x) (r / 2), ENNReal.ofReal (Ω.density i z) :=
        lintegral_mono_set (Set.inter_subset_left.trans ball_subset_closedBall)
    _ ≤ ∫⁻ _ in closedBall (U.chart i x) (r / 2), ENNReal.ofReal D :=
        setLIntegral_mono' measurableSet_closedBall fun z hz ↦
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hD z hz))
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

/-- On a convex subset `S` of the target of chart `i` on which the derivatives of the logarithms of
the frame weights have norm at most `L`, the `p`-th power (`0 ≤ p`) of the product of the weights
at `z₀` is at most `exp (p (∑ m) L ‖z - z₀‖)` times its value at `z`. -/
private theorem weight_rpow_le (H : Gromov.HermitianLines U l) (m : Fin l → ℕ) (i : Fin k)
    {S : Set (Fin n → ℂ)} (hS : Convex ℝ S) (hSt : S ⊆ (U.chart i).target) {L : ℝ}
    (hL : ∀ a, ∀ z ∈ S,
      ‖fderiv ℝ (fun z ↦ Real.log (H.weight a i ((U.chart i).symm z))) z‖ ≤ L)
    {p : ℝ} (hp : 0 ≤ p) {z₀ z : Fin n → ℂ} (hz₀ : z₀ ∈ S) (hz : z ∈ S) :
    (∏ a, H.weight a i ((U.chart i).symm z₀) ^ m a) ^ p ≤
      Real.exp (p * (∑ a, (m a : ℝ)) * L * ‖z - z₀‖) *
        (∏ a, H.weight a i ((U.chart i).symm z) ^ m a) ^ p := by
  set G : Fin l → (Fin n → ℂ) → ℝ := fun a z ↦ Real.log (H.weight a i ((U.chart i).symm z))
    with hG_def
  have hwpos : ∀ a, ∀ y ∈ (U.chart i).target, 0 < H.weight a i ((U.chart i).symm y) :=
    fun a y hy ↦ H.weight_pos a i _ ((U.chart i).map_target hy)
  have hGsmooth : ∀ a, ContDiffOn ℝ ∞ (G a) (U.chart i).target := fun a ↦
    (H.weight_smooth a i).log fun y hy ↦ (hwpos a y hy).ne'
  have hGdiff : ∀ a, ∀ y ∈ S, DifferentiableAt ℝ (G a) y := fun a y hy ↦
    ((hGsmooth a).differentiableOn (by simp)).differentiableAt
      ((U.chart i).open_target.mem_nhds (hSt hy))
  have hGlip : ∀ a, G a z₀ ≤ G a z + L * ‖z - z₀‖ := fun a ↦ by
    have h := hS.norm_image_sub_le_of_norm_fderiv_le (hGdiff a) (hL a) hz hz₀
    rw [norm_sub_rev z₀ z, Real.norm_eq_abs] at h
    linarith [le_abs_self (G a z₀ - G a z)]
  have hWpos : ∀ y ∈ (U.chart i).target,
      0 < ∏ a, H.weight a i ((U.chart i).symm y) ^ m a :=
    fun y hy ↦ Finset.prod_pos fun a _ ↦ pow_pos (hwpos a y hy) _
  have hlogW : ∀ y ∈ (U.chart i).target,
      Real.log (∏ a, H.weight a i ((U.chart i).symm y) ^ m a) = ∑ a, (m a : ℝ) * G a y :=
    fun y hy ↦ by
      rw [Real.log_prod fun a _ ↦ (pow_pos (hwpos a y hy) _).ne']
      simp_rw [Real.log_pow, hG_def]
  rw [Real.rpow_def_of_pos (hWpos _ (hSt hz₀)), Real.rpow_def_of_pos (hWpos _ (hSt hz)),
    ← Real.exp_add, Real.exp_le_exp, hlogW _ (hSt hz₀), hlogW _ (hSt hz)]
  have hsum : ∑ a, (m a : ℝ) * G a z₀ ≤
      ∑ a, (m a : ℝ) * G a z + (∑ a, (m a : ℝ)) * (L * ‖z - z₀‖) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ by
      nlinarith [hGlip a, (m a).cast_nonneg (α := ℝ)]
  have := mul_le_mul_of_nonneg_right hsum hp
  linarith

end Manifold

/-- **Gromov's inequality.** Let `M` be a compact space with a finite cover `U` by complex
coordinate charts of dimension `n` from its complex-analytic maximal atlas, a measure with smooth
positive densities in these charts (on a measurable space in which open sets are measurable), and
a finite family of smooth Hermitian holomorphic line bundles presented in these charts. Then
there is a constant `C > 0` depending only on these data. For every real `p > 0`, nonnegative
multidegree `m`, and global holomorphic section `s` of the corresponding tensor product of
powers, its pointwise tensor-metric norm to the power `p` is bounded everywhere by
`C * (⌈p⌉)^(2n) * (1 + ∑ m)^(2n)` times the integral of that same power of the norm.

Neither nonemptiness, nor the Hausdorff property, nor a global complex-manifold structure on `M`
is needed: the finite cover by chart polydiscs comes from compactness alone. Moriwaki's
Corollary 1.1.2, for a nonempty compact complex manifold with a smooth positive volume form and
its Borel measure, is the special case.

Source: A. Moriwaki, *Continuity of volumes on arithmetic varieties*, J. Algebraic Geom. 18 (2009),
407–457, [arXiv:math/0612269v2](https://arxiv.org/abs/math/0612269v2), Corollary 1.1.2, p. 8. -/
public theorem gromov_sup_pow_le_integral {n k l : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (Fin n → ℂ) M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (U : Gromov.ChartCover n k M)
    (Ω : Gromov.PositiveVolume U) (H : Gromov.HermitianLines U l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ), 0 < p → ∀ (m : Fin l → ℕ) (s : Gromov.Section H m) (x : M),
      Real.rpow (s.pointwiseNorm x) p ≤
        C * (⌈p⌉ : ℝ) ^ (2 * n) * (1 + ∑ a, (m a : ℝ)) ^ (2 * n) *
          ∫ y, Real.rpow (s.pointwiseNorm y) p ∂Ω.measure := by
  have := isLocallyFiniteMeasure_measure Ω
  -- every point has a chart and a radius whose doubled closed ball lies in the chart target
  have hloc : ∀ x : M, ∃ i : Fin k, ∃ ρ : ℝ, 0 < ρ ∧ x ∈ (U.chart i).source ∧
      closedBall (U.chart i x) (2 * ρ) ⊆ (U.chart i).target := by
    intro x
    obtain ⟨i, hi⟩ := U.covers x
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (U.chart i).open_target _
      ((U.chart i).map_source hi)
    exact ⟨i, r / 4, by positivity, hi, (closedBall_subset_ball (by linarith)).trans hrsub⟩
  choose ι δ hδpos hxsrc hδsub using hloc
  -- finitely many of the open sets `source ∩ chart⁻¹' ball (chart q) (δ q)` cover `M`
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun q : M ↦ (U.chart (ι q)).source ∩ U.chart (ι q) ⁻¹' ball (U.chart (ι q) q) (δ q))
    (fun q ↦ (U.chart (ι q)).isOpen_inter_preimage isOpen_ball)
    (fun q _ ↦ Set.mem_iUnion.mpr ⟨q, hxsrc q, mem_ball_self (hδpos q)⟩)
  have hK'c : ∀ q : T, IsCompact (closedBall (U.chart (ι q) q) (2 * δ q)) :=
    fun q ↦ isCompact_closedBall _ _
  -- lower bounds for the densities
  choose d hdpos hdle using fun q : T ↦ (hK'c q).exists_forall_le'
    ((Ω.smooth (ι q)).continuousOn.mono (hδsub q)) fun z hz ↦
      Ω.positive (ι q) z (hδsub q hz)
  -- bounds for the derivatives of the logarithms of the weights
  have hGsmooth : ∀ a i, ContDiffOn ℝ ∞
      (fun z ↦ Real.log (H.weight a i ((U.chart i).symm z))) (U.chart i).target :=
    fun a i ↦ (H.weight_smooth a i).log fun y hy ↦
      (H.weight_pos a i _ ((U.chart i).map_target hy)).ne'
  choose L hL using fun a (q : T) ↦ (hK'c q).exists_bound_of_continuousOn
    (((hGsmooth a (ι q)).continuousOn_fderiv_of_isOpen (U.chart (ι q)).open_target
      (by simp)).mono (hδsub q))
  -- uniform constants
  obtain ⟨L₀, hL₀pos, hL₀⟩ := exists_pos_forall_ge_of_finite fun q : Fin l × T ↦ L q.1 q.2
  obtain ⟨d₀, hd₀pos, hd₀⟩ := exists_pos_forall_le_of_finite d hdpos
  obtain ⟨t, htpos, htδ⟩ := exists_pos_forall_le_of_finite (fun q : T ↦ δ q) fun q ↦ hδpos q
  set ε := min t L₀⁻¹
  have hεpos : 0 < ε := lt_min htpos (inv_pos.mpr hL₀pos)
  have hεL : ε * L₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hL₀pos.le).trans_eq
      (inv_mul_cancel₀ hL₀pos.ne')
  refine ⟨Real.exp 1 / (d₀ * (Real.pi * ε ^ 2) ^ n), by positivity, fun p hp m s x ↦ ?_⟩
  obtain ⟨q₀, hq₀T, hxq⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  set q : T := ⟨q₀, hq₀T⟩
  set i := ι q₀ with hi_def
  have hxs : x ∈ (U.chart i).source := hxq.1
  set z₀ := U.chart i x with hz₀_def
  have hz₀q : dist z₀ (U.chart i q₀) < δ q₀ := hxq.2
  set S : ℝ := 1 + ∑ a, (m a : ℝ)
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ (m a).cast_nonneg)
  have hceil : (1 : ℝ) ≤ ⌈p⌉ := by exact_mod_cast Int.one_le_ceil_iff.mpr hp
  set N : ℝ := ⌈p⌉ * S with hN_def
  have hN1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le hceil hS1
  set r := ε / N with hr_def
  have hr : 0 < r := div_pos hεpos (by linarith)
  have hrε : r ≤ ε := div_le_self hεpos.le hN1
  have hball : closedBall z₀ ε ⊆ closedBall (U.chart (ι q) q) (2 * δ q) := by
    refine closedBall_subset_closedBall' ?_
    have h1 : ε ≤ δ q₀ := (min_le_left _ _).trans (htδ q)
    change ε + dist z₀ (U.chart i q₀) ≤ 2 * δ q₀
    linarith
  have hballt : closedBall z₀ ε ⊆ (U.chart i).target := hball.trans (hδsub q)
  have hrball : closedBall z₀ r ⊆ closedBall z₀ ε := closedBall_subset_closedBall hrε
  set f : (Fin n → ℂ) → ℂ := fun z ↦ s.coord i ((U.chart i).symm z)
  set W : (Fin n → ℂ) → ℝ := fun z ↦ ∏ a, H.weight a i ((U.chart i).symm z) ^ m a
  have hWnn : ∀ z ∈ (U.chart i).target, 0 ≤ W z := fun z hz ↦
    Finset.prod_nonneg fun a _ ↦ pow_nonneg (H.weight_pos a i _ ((U.chart i).map_target hz)).le _
  have hpw : ∀ z ∈ (U.chart i).target, s.pointwiseNorm ((U.chart i).symm z) = ‖f z‖ * W z :=
    fun z hz ↦ pointwiseNorm_eq s ((U.chart i).map_target hz)
  have hpwx : s.pointwiseNorm x = ‖f z₀‖ * W z₀ := by
    rw [← hpw z₀ ((U.chart i).map_source hxs), hz₀_def, (U.chart i).left_inv hxs]
  -- the weights change by a bounded factor on the small polydisc
  have hWle : ∀ z ∈ closedBall z₀ r, W z₀ ^ p ≤ Real.exp 1 * W z ^ p := by
    intro z hz
    have hz' : z ∈ closedBall z₀ ε := hrball hz
    refine (weight_rpow_le H m i (convex_closedBall z₀ ε) hballt
      (fun a y hy ↦ (hL a q y (hball hy)).trans (hL₀ (a, q))) hp.le
      (mem_closedBall_self hεpos.le) hz').trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg (hWnn z (hballt hz')) _)
    have hdist : ‖z - z₀‖ ≤ r := by rw [← dist_eq_norm]; exact hz
    have hpN : p * ∑ a, (m a : ℝ) ≤ N :=
      mul_le_mul (Int.le_ceil p) (by linarith) (Finset.sum_nonneg fun a _ ↦ (m a).cast_nonneg)
        (by linarith)
    have hNr : N * r = ε := by rw [hr_def]; field_simp
    calc p * (∑ a, (m a : ℝ)) * L₀ * ‖z - z₀‖ = (p * ∑ a, (m a : ℝ)) * (L₀ * ‖z - z₀‖) := by
          ring
      _ ≤ N * (L₀ * r) := mul_le_mul hpN (by gcongr) (by positivity) (by linarith)
      _ = N * L₀ * r := by ring
      _ = ε * L₀ := by rw [mul_right_comm, hNr]
      _ ≤ 1 := hεL
  -- the sub-mean-value inequality on the polydisc
  have hpoly := volume_mul_le_setLIntegral_polydisc n hp.le
    ((s.analytic i).mono (hrball.trans hballt))
  have hloc : volume (closedBall z₀ r) * ENNReal.ofReal (s.pointwiseNorm x ^ p) ≤
      ENNReal.ofReal (Real.exp 1) * ∫⁻ z in closedBall z₀ r,
        ENNReal.ofReal (s.pointwiseNorm ((U.chart i).symm z) ^ p) := by
    rw [hpwx, Real.mul_rpow (norm_nonneg _) (hWnn z₀ (hballt (mem_closedBall_self hεpos.le))),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), ← mul_assoc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc volume (closedBall z₀ r) * ENNReal.ofReal (‖f z₀‖ ^ p) * ENNReal.ofReal (W z₀ ^ p)
        ≤ (∫⁻ z in closedBall z₀ r, ENNReal.ofReal (‖f z‖ ^ p)) * ENNReal.ofReal (W z₀ ^ p) :=
          mul_le_mul_of_nonneg_right hpoly zero_le
      _ = ∫⁻ z in closedBall z₀ r, ENNReal.ofReal (‖f z‖ ^ p) * ENNReal.ofReal (W z₀ ^ p) :=
          (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ?_
          have hzt := hballt (hrball hz)
          rw [hpw z hzt, Real.mul_rpow (norm_nonneg _) (hWnn z hzt),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖f z‖ ^ p * W z₀ ^ p ≤ ‖f z‖ ^ p * (Real.exp 1 * W z ^ p) :=
                mul_le_mul_of_nonneg_left (hWle z hz) (Real.rpow_nonneg (norm_nonneg _) _)
            _ = _ := by ring
  -- comparison with the volume measure on `M`
  have hμ : ENNReal.ofReal d₀ • volume.restrict (closedBall z₀ r) ≤
      (volume.withDensity fun z ↦ ENNReal.ofReal (Ω.density i z)).restrict
        (U.chart i).target := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [smul_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
      withDensity_apply _ (hA.inter (U.chart i).open_target.measurableSet), smul_eq_mul,
      ← setLIntegral_const]
    calc ∫⁻ _ in A ∩ closedBall z₀ r, ENNReal.ofReal d₀
        ≤ ∫⁻ z in A ∩ closedBall z₀ r, ENNReal.ofReal (Ω.density i z) :=
          setLIntegral_mono' (hA.inter measurableSet_closedBall) fun z hz ↦
            ENNReal.ofReal_le_ofReal ((hd₀ q).trans (hdle q z (hball (hrball hz.2))))
      _ ≤ _ := lintegral_mono_set (Set.inter_subset_inter_right _ (hrball.trans hballt))
  have hae : AEMeasurable (U.chart i) (Ω.measure.restrict (U.chart i).source) :=
    (U.chart i).continuousOn.aemeasurable (U.chart i).open_source.measurableSet
  have htrans : ENNReal.ofReal d₀ * ∫⁻ z in closedBall z₀ r,
      ENNReal.ofReal (s.pointwiseNorm ((U.chart i).symm z) ^ p) ≤
        ∫⁻ y, ENNReal.ofReal (s.pointwiseNorm y ^ p) ∂Ω.measure := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (s.pointwiseNorm ((U.chart i).symm z) ^ p)
          ∂(volume.withDensity fun z ↦ ENNReal.ofReal (Ω.density i z)).restrict
            (U.chart i).target := lintegral_mono' hμ le_rfl
      _ = ∫⁻ z, ENNReal.ofReal (s.pointwiseNorm ((U.chart i).symm z) ^ p)
          ∂(Ω.measure.restrict (U.chart i).source).map (U.chart i) := by
          rw [Ω.map_restrict i]
      _ ≤ ∫⁻ y in (U.chart i).source,
          ENNReal.ofReal (s.pointwiseNorm ((U.chart i).symm (U.chart i y)) ^ p) ∂Ω.measure :=
          lintegral_map_le _ hae
      _ = ∫⁻ y in (U.chart i).source, ENNReal.ofReal (s.pointwiseNorm y ^ p) ∂Ω.measure :=
          setLIntegral_congr_fun (U.chart i).open_source.measurableSet fun y hy ↦ by
            simp only [(U.chart i).left_inv hy]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hpwnn : ∀ y, 0 ≤ s.pointwiseNorm y := fun y ↦ by
    obtain ⟨j, hj⟩ := U.covers y
    rw [pointwiseNorm_eq s hj]
    exact mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun a _ ↦ pow_nonneg (H.weight_pos a j y hj).le _)
  have hint : Integrable (fun y ↦ s.pointwiseNorm y ^ p) Ω.measure :=
    ((continuous_pointwiseNorm s).rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI : ENNReal.ofReal (∫ y, s.pointwiseNorm y ^ p ∂Ω.measure) =
      ∫⁻ y, ENNReal.ofReal (s.pointwiseNorm y ^ p) ∂Ω.measure :=
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (hpwnn y) _)
  have hI0 : 0 ≤ ∫ y, s.pointwiseNorm y ^ p ∂Ω.measure :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (hpwnn y) _
  have hvol : volume (closedBall z₀ r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n) := by
    rw [volume_pi_closedBall z₀ hr.le]
    simp only [Complex.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hr.le, mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hkey : ENNReal.ofReal (d₀ * (Real.pi * r ^ 2) ^ n * s.pointwiseNorm x ^ p) ≤
      ENNReal.ofReal (Real.exp 1 * ∫ y, s.pointwiseNorm y ^ p ∂Ω.measure) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hd₀pos.le,
      ENNReal.ofReal_mul (Real.exp_pos 1).le, hI, ← hvol, mul_assoc]
    calc ENNReal.ofReal d₀ * (volume (closedBall z₀ r) * ENNReal.ofReal (s.pointwiseNorm x ^ p))
        ≤ ENNReal.ofReal d₀ * (ENNReal.ofReal (Real.exp 1) * ∫⁻ z in closedBall z₀ r,
            ENNReal.ofReal (s.pointwiseNorm ((U.chart i).symm z) ^ p)) :=
          mul_le_mul_of_nonneg_left hloc zero_le
      _ = ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal d₀ * ∫⁻ z in closedBall z₀ r,
            ENNReal.ofReal (s.pointwiseNorm ((U.chart i).symm z) ^ p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htrans zero_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hkey
  change s.pointwiseNorm x ^ p ≤ Real.exp 1 / (d₀ * (Real.pi * ε ^ 2) ^ n) * (⌈p⌉ : ℝ) ^ (2 * n) *
    S ^ (2 * n) * ∫ y, s.pointwiseNorm y ^ p ∂Ω.measure
  have hpos : 0 < d₀ * (Real.pi * r ^ 2) ^ n := by positivity
  have h1 : s.pointwiseNorm x ^ p ≤
      Real.exp 1 * (∫ y, s.pointwiseNorm y ^ p ∂Ω.measure) / (d₀ * (Real.pi * r ^ 2) ^ n) := by
    rw [le_div_iff₀ hpos]; linarith
  refine h1.trans_eq ?_
  rw [hr_def, hN_def]
  exact constant_eq n _ _ _ _ _ _ _

end MetaMathlibExt
