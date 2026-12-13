/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.ContinuousPartialsContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Coordinate partials under a finite integral

Only derivatives in the parameters are needed. For a jointly continuous Banach-valued
integrand on an open parameter domain, joint continuity of the coordinate partials on the
product with a compact integration set gives a continuous derivative after integration.
At each parameter value the linearization error also admits a two-point estimate whose radius
works simultaneously for every finite measure and measurable subset of that compact set.
-/

public section

open Filter Set Metric MeasureTheory
open scoped Topology

namespace IntegratedCoordinatePartials

variable {n : ℕ} {A E : Type*} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set (Fin n → ℝ)} {K S : Set A}
  {f : (Fin n → ℝ) → A → E} {d : Fin n → (Fin n → ℝ) → A → E}
private noncomputable def jac (d : Fin n → (Fin n → ℝ) → A → E) (x : Fin n → ℝ) (t : A) :
    (Fin n → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (d i x t)

private theorem slices (hu : IsOpen U)
    (hd : ∀ i, ∀ x ∈ U, ∀ t ∈ K, HasLineDerivAt ℝ (fun y => f y t) (d i x t) x (Pi.single i 1))
    (hc : ∀ i, ContinuousOn (d i).uncurry (U ×ˢ K)) :
    (∀ x ∈ U, ∀ t ∈ K, HasFDerivAt (fun y => f y t) (jac d x t) x) ∧
      ContinuousOn (jac d).uncurry (U ×ˢ K) := by
  constructor
  · intro x hx t ht
    unfold jac
    apply MetaMathlibExt.hasFDerivAt_of_hasLineDerivAt_single (g := fun i y => d i y t)
    · filter_upwards [hu.mem_nhds hx] with y hy i using hd i y hy t ht
    · intro i; exact ((hc i).uncurry_right t ht).continuousAt (hu.mem_nhds hx)
  · unfold jac Function.uncurry
    apply continuousOn_finsetSum; intro i _
    let L := ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E (ContinuousLinearMap.proj (R := ℝ) i)
    exact L.continuous.comp_continuousOn (hc i)

variable [MeasurableSpace A] [OpensMeasurableSpace A]

private theorem cont_integral {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {v : (Fin n → ℝ) → A → D} (hc : ContinuousOn v.uncurry (U ×ˢ K)) (hk : IsCompact K)
    (μ : Measure A) (hS : MeasurableSet S) (hm : μ S ≠ ⊤) (hsk : S ⊆ K) :
    ContinuousOn (fun x => ∫ t in S, v x t ∂μ) U := by
  intro x hx; apply Metric.continuousWithinAt_iff'.mpr; intro ε he
  let δ := ε / (μ.real S + 1)
  have hδ : 0 < δ := div_pos he (by positivity)
  obtain ⟨V, hv, hb⟩ := hk.mem_uniformity_of_prod hc hx (dist_mem_uniformity hδ)
  filter_upwards [hv, self_mem_nhdsWithin] with y hy hyU
  have hi z (hz : z ∈ U) := (hc.uncurry_left z hz).integrableOn_of_subset_isCompact hk hS hsk hm
  rw [dist_eq_norm, ← integral_sub (hi y hyU) (hi x hx)]
  calc
    _ ≤ δ * μ.real S := norm_setIntegral_le_of_norm_le_const hm.lt_top fun t ht => by
      simpa only [← dist_eq_norm] using (hb y hy t (hsk ht)).le
    _ < ε := by have H : δ * (μ.real S + 1) = ε := div_mul_cancel₀ _ (by positivity); linarith

/-- **A finite integral of a family with continuous coordinate partials is C¹.**
Let $U\subseteq\mathbb R^n$ be open, $E$ a real Banach space, and $K$ compact in a topological
space with measurable open sets. Let $S\subseteq K$ be measurable with finite measure $\mu(S)$.
Suppose $f:U\times K\to E$ is continuous, and at every $(x,t)$ each partial derivative
$d_i(x,t)=\partial_{x_i} f(x,t)$ exists and is jointly continuous on $U\times K$.
Then $F(x)=\int_S f(x,t)\,d\mu(t)$ is $C^1$ on $U$, with Fréchet derivative
$DF(x)h=\sum_i h_i\int_S d_i(x,t)\,d\mu(t)$.
Completeness of $E$ excludes the convention that every Bochner integral into an incomplete space
is zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.5, p. 68, poses the continuous differentiability question for a real-valued integral on
$[0,1]$. The compact-set and Banach-valued formulation and derivative formula are derived here. -/
theorem integral_c1 [_hE : CompleteSpace E] (hu : IsOpen U) (hk : IsCompact K) (μ : Measure A)
    (hS : MeasurableSet S) (hm : μ S ≠ ⊤) (hsk : S ⊆ K)
    (hf : ContinuousOn f.uncurry (U ×ˢ K))
    (hd : ∀ i, ∀ x ∈ U, ∀ t ∈ K, HasLineDerivAt ℝ (fun y => f y t) (d i x t) x (Pi.single i 1))
    (hc : ∀ i, ContinuousOn (d i).uncurry (U ×ˢ K)) :
    ContDiffOn ℝ 1 (fun x => ∫ t in S, f x t ∂μ) U ∧
      ∀ x ∈ U, HasFDerivAt (fun y => ∫ t in S, f y t ∂μ)
        (∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (∫ t in S, d i x t ∂μ)) x := by
  obtain ⟨hslice, hj⟩ := slices hu hd hc
  have intD (x : (Fin n → ℝ)) (hx : x ∈ U) : HasFDerivAt (fun y => ∫ t in S, f y t ∂μ)
      (∫ t in S, jac d x t ∂μ) x := by
    have H := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (hu.mem_nhds hx) hk hS hm hsk hf
      (fun t ht y hy => (hslice y hy t ht).differentiableAt.differentiableWithinAt)
      (hj.congr fun p hp => (hslice p.1 hp.1 p.2 hp.2).fderiv)
    rwa [setIntegral_congr_fun hS (fun t ht => (hslice x hx t (hsk ht)).fderiv)] at H
  constructor
  · rw [← zero_add 1, contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨fun x hx => (intD x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (cont_integral hj hk μ hS hm hsk).congr fun x hx => (intD x hx).fderiv
  · intro x hx; convert intD x hx using 1
    ext v
    have hi (i : Fin n) := ((hc i).uncurry_left x hx).integrableOn_of_subset_isCompact hk hS hsk hm
    rw [ContinuousLinearMap.integral_apply ((hj.uncurry_left x hx).integrableOn_of_subset_isCompact
      hk hS hsk hm)]
    simp only [jac, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hI (i) : Integrable (fun t => v i • d i x t) (μ.restrict S) := (hi i).smul _
    rw [integral_finsetSum Finset.univ (fun i _ => hI i)]; simp only [integral_smul]

/-- **One first-order error bound works for all finite integration measures on a compact set.**
Let $U\subseteq\mathbb R^n$ be open and $K$ compact in a topological space with measurable
open sets. Let $f:U\times K\to E$ be continuous with jointly continuous parameter partials
$d_i=\partial_{x_i}f$ in a real Banach space $E$. For $p\in U$ and $\varepsilon>0$, some
$r>0$ has the following property for all $x,y\in B(p,r)$, every measure $\mu$ and every
measurable $S\subseteq K$ of finite measure: writing $F(x)=\int_S f(x,t)\,d\mu(t)$, one has
$\|F(y)-F(x)-\sum_i(y_i-x_i)\int_S d_i(p,t)\,d\mu(t)\|\le\varepsilon\|y-x\|\mu(S)$
for the sup norm on the parameter space.
Completeness of $E$ excludes the convention that every Bochner integral into an incomplete space
is zero.

Source: proved here. -/
theorem uniform_remainder [_hE : CompleteSpace E] (hu : IsOpen U) (hk : IsCompact K)
    {p : Fin n → ℝ} (hp : p ∈ U)
    (hf : ContinuousOn f.uncurry (U ×ˢ K))
    (hd : ∀ i, ∀ x ∈ U, ∀ t ∈ K, HasLineDerivAt ℝ (fun y => f y t) (d i x t) x (Pi.single i 1))
    (hc : ∀ i, ContinuousOn (d i).uncurry (U ×ˢ K)) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r, ∀ (μ : Measure A) (S : Set A),
      MeasurableSet S → S ⊆ K → μ S ≠ ⊤ →
      ‖(∫ t in S, f y t ∂μ) - (∫ t in S, f x t ∂μ) - ∑ i, (y i - x i) • ∫ t in S, d i p t ∂μ‖ ≤
        ε * ‖y - x‖ * μ.real S := by
  obtain ⟨hd', hj⟩ := slices hu hd hc
  obtain ⟨V, hv, hv'⟩ := hk.mem_uniformity_of_prod hj hp (dist_mem_uniformity he)
  rw [nhdsWithin_eq_nhds.mpr (hu.mem_nhds hp)] at hv
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hv (hu.mem_nhds hp))
  refine ⟨r, hr, ?_⟩; intro x hx y hy μ S hS hsk hm
  have hi z (hz : z ∈ U) := (hf.uncurry_left z hz).integrableOn_of_subset_isCompact hk hS hsk hm
  have hj' (i : Fin n) := ((hc i).uncurry_left p hp).integrableOn_of_subset_isCompact hk hS hsk hm
  let c := fun i => y i - x i
  have hI (i) : Integrable (fun t => c i • d i p t) (μ.restrict S) := (hj' i).smul _
  have hsI := integrable_finsetSum Finset.univ (fun i _ => hI i)
  change ‖_ - _ - ∑ i, c i • ∫ t in S, d i p t ∂μ‖ ≤ _
  simp_rw [← integral_smul]; rw [← integral_finsetSum Finset.univ (fun i _ => hI i)]
  have hsub : Integrable (fun t => f y t - f x t) (μ.restrict S) :=
    (hi y (hb hy).2).sub (hi x (hb hx).2)
  rw [← integral_sub (hi y (hb hy).2) (hi x (hb hx).2), ← integral_sub hsub hsI]
  apply norm_setIntegral_le_of_norm_le_const hm.lt_top; intro t ht
  have H := (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun x => f x t) (f' := fun x => jac d x t) (φ := jac d p t)
    (fun z hz => (hd' z (hb hz).2 t (hsk ht)).hasFDerivWithinAt)
    (fun z hz => by simpa only [← dist_eq_norm] using (hv' z (hb hz).1 t (hsk ht)).le) hx hy
  simpa only [jac, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply] using H

end IntegratedCoordinatePartials
