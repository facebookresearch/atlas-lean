/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Uniform compactness for integrals against a continuous kernel

Integration against densities bounded in integral norm gives functionals with a common Lipschitz
bound on the space of continuous kernel slices. Arzelà–Ascoli applies on the compact parameter
space. For arc-length integrals, the speed of the parametrization enters the density.
-/

public section

open Set MeasureTheory Metric Filter Topology
open scoped BoundedContinuousFunction NNReal

namespace ContinuousMap

/-- **Uniform subsequences for compact families of continuous kernel slices.**
Let $K:X\times Y\to\mathbb C$ be continuous on a product of compact metric spaces, and let
$\gamma$ be a measurable map from a measure space into $Y$. If the complex densities $u_n$ have
bounded $L^1$ norms, the functions $x\mapsto\int u_n(t)K(x,\gamma(t))\,d\mu(t)$ have a
uniformly convergent subsequence with continuous limit.

Source: The circle arc-length problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.6,
p. 177. The general measure space, integral norm bound and compact parameter spaces are
derived here. -/
theorem exists_uniform_subsequence_kernel_integrals {X Y Ω : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Ω]
    {μ : Measure Ω} {γ : Ω → Y} (hγ : Measurable γ) (K : C(X × Y, ℂ))
    (u : ℕ → Ω → ℂ) (hu : ∀ n, Integrable (u n) μ) {M : ℝ≥0} (hM : ∀ n, (∫ t, ‖u n t‖ ∂μ) ≤ M) :
    ∃ (g : C(X, ℂ)) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoUniformly
      (fun n x => ∫ t, u (φ n) t * K (x, γ t) ∂μ) g atTop := by
  let L (n : ℕ) (v : C(Y, ℂ)) := ∫ t, u n t * v (γ t) ∂μ
  have hint (n : ℕ) (v : C(Y, ℂ)) : Integrable (fun t => u n t * v (γ t)) μ :=
    (hu n).mul_bdd (v.continuous.measurable.comp hγ).aestronglyMeasurable
      (.of_forall fun t => v.norm_coe_le_norm (γ t))
  have hnorm (n : ℕ) (v : C(Y, ℂ)) : ‖L n v‖ ≤ M * ‖v‖ := by
    calc
      _ ≤ ∫ t, ‖u n t * v (γ t)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖u n t‖ * ‖v‖ ∂μ := by
        apply integral_mono_ae (hint n v).norm ((hu n).norm.mul_const _)
        exact .of_forall fun t => by
          change ‖u n t * v (γ t)‖ ≤ ‖u n t‖ * ‖v‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _)
      _ ≤ _ := by rw [integral_mul_const]; gcongr; exact hM n
  have hlip (n : ℕ) : LipschitzWith M (L n) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    have he : L n v - L n w = L n (v - w) := by
      simp only [L, ← integral_sub (hint n v) (hint n w), ContinuousMap.sub_apply, mul_sub]
    rw [he]
    exact hnorm n _
  let F (n : ℕ) : X →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨(L n) ∘ K.curry, (hlip n).continuous.comp K.curry.continuous⟩
  have hcomp : IsCompact (closure (range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) (M * ‖K.curry‖))
      (isCompact_closedBall _ _)
    · rintro _ x ⟨n, rfl⟩
      apply mem_closedBall_zero_iff.mpr
      exact (hnorm n (K.curry x)).trans (mul_le_mul_of_nonneg_left
        (K.curry.norm_coe_le_norm x) M.coe_nonneg)
    · have hL := (LipschitzWith.uniformEquicontinuous L M hlip).equicontinuous
      have hF : Equicontinuous (fun n x => F n x) :=
        equicontinuous_iff_continuous.mpr
          ((equicontinuous_iff_continuous.mp hL).comp K.curry.continuous)
      choose idx hidx using (fun v : range F => v.2)
      simpa only [Function.comp_def, hidx] using hF.comp idx
  obtain ⟨g, _, φ, hφ, hg⟩ := hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨g.toContinuousMap, φ, hφ, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg⟩

/-- **Uniform subsequences of speed-weighted circle kernel integrals.**
Let $\gamma$ be a continuous circle-valued path with integrable speed $|\gamma'|$ on $[0,1]$.
Given a continuous kernel $K$ on the closed disk times the circle and uniformly bounded continuous
complex functions $f_n$ on the circle, the functions
$$F_n(z)=\int_0^1 f_n(\gamma(t))K(z,\gamma(t))|\gamma'(t)|\,dt$$
have a subsequence converging uniformly on the closed disk to a continuous function. For Lebl's
piecewise smooth parametrizations this is an arc-length integral. The statement assumes only that
$t\mapsto\lVert\gamma'(t)\rVert$, the norm of the derivative of $\gamma$ on $\mathbb R$ (taken to
be $0$ where $\gamma$ is not differentiable), is integrable on $[0,1]$. It does not assume that
$\gamma$ is piecewise smooth.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.6,
p. 177; see §9.2, Definition 9.2.14, p. 78, for arc length. For the speed-weighted parameter
integral, the extension to continuous paths with integrable speed is derived here. -/
theorem exists_uniform_subsequence_circle_arc_kernel
    (γ : C(ℝ, sphere (0 : ℂ) 1))
    (hs : IntervalIntegrable (fun t => ‖deriv (fun r => (γ r : ℂ)) t‖) volume 0 1)
    (K : C(closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1, ℂ)) (f : ℕ → C(sphere (0 : ℂ) 1, ℂ))
    {B : ℝ≥0} (hb : ∀ n w, ‖f n w‖ ≤ B) :
    ∃ (g : C(closedBall (0 : ℂ) 1, ℂ)) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoUniformly
      (fun n z => ∫ t in (0 : ℝ)..1, (‖deriv (fun r => (γ r : ℂ)) t‖ : ℂ) *
        f (φ n) (γ t) * K (z, γ t)) g atTop := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let s (t : ℝ) := ‖deriv (fun r => (γ r : ℂ)) t‖
  have hs' : Integrable s μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hs
  let u (n : ℕ) (t : ℝ) : ℂ := (s t : ℂ) * f n (γ t)
  have hu (n : ℕ) : Integrable (u n) μ := hs'.ofReal.mul_bdd
    ((f n).continuous.comp γ.continuous).aestronglyMeasurable (.of_forall (fun t => hb n (γ t)))
  let M : ℝ≥0 := ⟨(∫ t, s t ∂μ) * B, mul_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    B.coe_nonneg⟩
  have hM (n : ℕ) : (∫ t, ‖u n t‖ ∂μ) ≤ M := by
    change _ ≤ (∫ t, s t ∂μ) * B
    rw [← integral_mul_const]
    apply integral_mono_ae (hu n).norm (hs'.mul_const _)
    exact .of_forall fun t => by
      change ‖(s t : ℂ) * f n (γ t)‖ ≤ s t * ↑B
      have ht : 0 ≤ s t := norm_nonneg _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hb n (γ t)) ht
  obtain ⟨g, φ, hφ, hg⟩ := exists_uniform_subsequence_kernel_integrals γ.continuous.measurable K u
    hu hM
  exact ⟨g, φ, hφ, by simpa only [intervalIntegral.integral_of_le zero_le_one, μ, s, u] using hg⟩

end ContinuousMap
