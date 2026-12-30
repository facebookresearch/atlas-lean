/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.FisherKPPExistence
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Domains.Biology.Epidemiology.EarlyEpidemicFinalSize
import MathlibExt.Analysis.Complex.LogNormHarmonicPlane
import MathlibExt.Analysis.PDE.GaussianSmoothing
import MathlibExt.Analysis.PDE.HeatKernel
import MathlibExt.Analysis.PDE.HeatMaximumPrinciple
import MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spreading speed of the spatial SIR model

`WantedExt.Biology.SpatialSIRSpreadingWanted.spreading_speed` characterizes cumulative
infection on the plane. It satisfies a forced Fisher–KPP equation and converges to the
unique positive bounded stationary solution inside each disk expanding below the critical
speed. Beyond each faster disk it converges uniformly to zero.

A heat-kernel bound gives the exterior estimate. Moving subsolutions give an interior
lower bound where the reaction is strictly decreasing. Comparison of time translates then
gives uniform convergence, and stationary comparison identifies the limit at spatial infinity.
-/

@[expose] public section

namespace WantedExt.Biology.SpatialSIRSpreadingWanted

open Filter Real MeasureTheory
open scoped Topology

/-- The spatial domain, with its Euclidean norm and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A nonnegative classical solution `(S, I)` on the plane of the spatial SIR system with
immobile susceptibles, `∂ₜS = -β S I` and `∂ₜI = d ΔI - α I + β S I` for `t > 0`, with
`I(t, ·)` twice continuously differentiable, `S` and `I` continuous on `[0, ∞) × ℝ²` and
bounded on `[0, T] × ℝ²` for each `T > 0`. -/
def IsSpatialSolution (d α β : ℝ) (S I : ℝ → Plane → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × Plane => S p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × Plane => I p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ X : Plane,
    0 ≤ S t X ∧ S t X ≤ C ∧ 0 ≤ I t X ∧ I t X ≤ C) ∧
  ∀ t : ℝ, 0 < t → ∀ X : Plane,
    ContDiffAt ℝ 2 (I t) X ∧
    HasDerivAt (fun s => S s X) (-(β * S t X * I t X)) t ∧
    HasDerivAt (fun s => I s X)
      (d * Laplacian.laplacian (I t) X - α * I t X + β * S t X * I t X) t

/-- The cumulative infection `v(t, X) = ∫₀ᵗ I(s, X) ds` at each point `X`. -/
noncomputable def cumulativeInfection (I : ℝ → Plane → ℝ) (t : ℝ) (X : Plane) : ℝ :=
  ∫ s in (0 : ℝ)..t, I s X

/-- A positive bounded stationary solution of `-d Δw = f(w) + I₀`.
The spatial equation is distributional, tested against smooth compactly supported functions,
so continuous initial data do not require an additional Hölder assumption. -/
def IsStationary (d : ℝ) (f : ℝ → ℝ) (I₀ w : Plane → ℝ) : Prop :=
  Continuous w ∧ (∀ X, 0 < w X) ∧ Bornology.IsBounded (Set.range w) ∧
  ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
    -d * (∫ X : Plane, w X * Laplacian.laplacian (φ : Plane → ℝ) X) =
      ∫ X : Plane, (f (w X) + I₀ X) * φ X

/-- Uniform convergence to the stationary profile inside the expanding disk, and to zero
outside the faster expanding disk, for every `0 < ε < c`. -/
def SpreadsAtSpeed (v : ℝ → Plane → ℝ) (w : Plane → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < c → ∀ δ : ℝ, 0 < δ →
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      (∀ X : Plane, ‖X‖ ≤ (c - ε) * t → |v t X - w X| < δ) ∧
      (∀ X : Plane, (c + ε) * t ≤ ‖X‖ → |v t X| < δ)

private theorem reaction_hasDerivAt (α β S₀ z : ℝ) :
    HasDerivAt (fun u : ℝ => S₀ * (1 - exp (-β * u)) - α * u)
      (S₀ * β * exp (-β * z) - α) z := by
  exact (((((hasDerivAt_id z).const_mul (-β)).exp.const_sub 1).const_mul S₀).sub
    ((hasDerivAt_id z).const_mul α)) |>.congr_deriv (by simp; ring)

/-- The linearization of the cumulative-infection reaction at zero. -/
private theorem reaction_deriv_zero (α β S₀ : ℝ) (hα : 0 < α) :
    deriv (fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z) 0 = α * (S₀ * β / α - 1) := by
  rw [(reaction_hasDerivAt α β S₀ 0).deriv]
  simp only [mul_zero, exp_zero, mul_one]
  field_simp [hα.ne']

private theorem reaction_concave (α : ℝ) {β S₀ : ℝ} (hβ : 0 < β) (hS₀ : 0 < S₀) :
    ConcaveOn ℝ Set.univ (fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z) := by
  apply StrictConcaveOn.concaveOn
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ (by fun_prop) ?_
  intro x _ y _ hxy
  rw [(reaction_hasDerivAt α β S₀ x).deriv, (reaction_hasDerivAt α β S₀ y).deriv]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hβ))) (mul_pos hS₀ hβ)) α

open MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize in
private theorem positive_reaction_root {α β S₀ : ℝ} (hα : 0 < α) (hS₀ : 0 < S₀)
    (hR : 1 < S₀ * β / α) :
    let f := fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z
    ∃ vStar : ℝ, 0 < vStar ∧ f vStar = 0 ∧ (∀ z : ℝ, 0 < z → f z = 0 → z = vStar) := by
  dsimp only
  let R := S₀ * β / α
  let τ := finalSizeRoot R
  have hτ : 0 < τ := finalSizeRoot_pos hR
  have hscale (x : ℝ) : -(R * x) = -β * (S₀ * x / α) := by dsimp [R]; ring
  refine ⟨S₀ * τ / α, by positivity, ?_, ?_⟩
  · rw [← hscale, ← one_sub_finalSizeRoot hR]
    dsimp [τ, R]
    field_simp [hα.ne']
    ring
  · intro z hz hzero
    have hx : 1 - α * z / S₀ = exp (-(R * (α * z / S₀))) := by
      rw [hscale, show S₀ * (α * z / S₀) / α = z by field_simp]
      field_simp [hS₀.ne']
      rw [show -(z * β) = -β * z by ring]
      linarith
    have heq : α * z / S₀ = τ := eq_finalSizeRoot hR (by positivity) hx
    field_simp [hS₀.ne'] at heq
    field_simp [hα.ne']
    linarith

open Set

private theorem continuousOn_time_slice {u : ℝ → Plane → ℝ}
    (hu : ContinuousOn (fun p : ℝ × Plane => u p.1 p.2) (Ici 0 ×ˢ univ)) (X : Plane) :
    ContinuousOn (fun s => u s X) (Ici 0) :=
  hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, trivial⟩)

private theorem infection_intervalIntegrable {I : ℝ → Plane → ℝ} {X : Plane}
    (hI : ContinuousOn (fun s => I s X) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => I s X) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact hI.mono Icc_subset_Ici_self

/-- The time derivative of cumulative infection at a fixed point of the plane. -/
private theorem IsSpatialSolution.hasDerivAt_cumulativeInfection {d α β : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) {t : ℝ} (ht : 0 < t) (X : Plane) :
    HasDerivAt (fun s => cumulativeInfection I s X) (I t X) t := by
  have hI := continuousOn_time_slice h.2.1 X
  exact intervalIntegral.integral_hasDerivAt_right (infection_intervalIntegrable hI ht.le)
    ((hI.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    ((hI t ht.le).continuousAt (Ici_mem_nhds ht))

/-- Integrating the susceptible equation gives the remaining density at each point. -/
private theorem IsSpatialSolution.susceptible_eq {d α β : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) {t : ℝ} (ht : 0 ≤ t) (X : Plane) :
    S t X = S 0 X * exp (-β * cumulativeInfection I t X) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [cumulativeInfection]
  let v := fun s => cumulativeInfection I s X
  let F := fun s => S s X * exp (β * v s)
  have hv : ContinuousOn v (Icc 0 t) := by
    have hint := infection_intervalIntegrable (continuousOn_time_slice h.2.1 X) ht.le
    simpa only [v, cumulativeInfection, uIcc_of_le ht.le] using
      (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc)
  have hF : ContinuousOn F (Icc 0 t) :=
    ((continuousOn_time_slice h.1 X).mono Icc_subset_Ici_self).mul
      (continuous_exp.comp_continuousOn (continuousOn_const.mul hv))
  have hF' (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt F 0 s := by
    have hd := (h.2.2.2 s hs.1 X).2.1
    have hv' : HasDerivAt v (I s X) s := h.hasDerivAt_cumulativeInfection hs.1 X
    exact (hd.mul (hv'.const_mul β).exp).congr_deriv (by ring)
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) ht hF hF'
  have hcon : F t = F 0 := by
    have := (eq_div_iff (sub_ne_zero.mpr ht.ne')).mp hs
    linarith
  have hv₀ : v 0 = 0 := by simp [v, cumulativeInfection]
  dsimp only [F] at hcon
  rw [hv₀, mul_zero, exp_zero, mul_one] at hcon
  calc
    S t X = S t X * (exp (β * v t) * exp (-β * v t)) := by
      rw [← exp_add]; simp
    _ = S 0 X * exp (-β * v t) := by rw [← mul_assoc, hcon]

open InnerProductSpace Laplacian Metric
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
open MathlibExt.Analysis.PDE.HeatMaximumPrinciple
open MathlibExt.Analysis.PDE.HeatKernel

private theorem subcaloric_nonpos {u ut : ℝ → Plane → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn (fun p : ℝ × Plane => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hx : ∀ t ∈ Ioc 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun s => u s x) (ut t x) t)
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x, ut t x ≤ Δ (u t) x)
    (hinit : ∀ x, u 0 x ≤ 0) {C : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ C) (X : Plane) :
    u T X ≤ 0 := by
  have hε (ε : ℝ) (he : 0 < ε) : u T X ≤ ε * (‖X‖ ^ 2 + 4 * T) := by
    let R := max (‖X‖ + 1) (sqrt (max C 0 / ε))
    have hXR : ‖X‖ < R := lt_of_lt_of_le (by linarith : ‖X‖ < ‖X‖ + 1) (le_max_left _ _)
    have hR := lt_of_le_of_lt (norm_nonneg X) hXR
    have hCR : C ≤ ε * R ^ 2 := by
      have hl : sqrt (max C 0 / ε) ≤ R := le_max_right _ _
      have hs := sq_le_sq' (by linarith [sqrt_nonneg (max C 0 / ε)]) hl
      rw [sq_sqrt (by positivity)] at hs
      linarith [(div_le_iff₀ he).mp hs, le_max_left C 0]
    let b := fun (t : ℝ) (x : Plane) => ‖x‖ ^ 2 + 4 * t
    let w := fun (t : ℝ) (x : Plane) => u t x - ε * b t x
    have hb (t : ℝ) : ContDiff ℝ 2 (b t) := (contDiff_norm_sq ℝ).add contDiff_const
    have hΔ (t : ℝ) (x : Plane) : Δ (b t) x = 4 := by
      rw [show b t = (fun y : Plane => ‖y‖ ^ 2) + (fun _ => 4 * t) from rfl,
        (contDiff_norm_sq ℝ).contDiffAt.laplacian_add contDiffAt_const, laplacian_norm_sq]
      norm_num [InnerProductSpace.laplacian_const, finrank_euclideanSpace]
    have hsub : Icc 0 T ×ˢ closure (ball (0 : Plane) R) ⊆ Icc 0 T ×ˢ (univ : Set Plane) :=
      fun _ hp => ⟨hp.1, trivial⟩
    obtain ⟨p, hp, hmax⟩ := exists_mem_parabolicBoundary_isMaxOn
      (U := ball (0 : Plane) R) (u := w) (ut := fun t x => ut t x - ε * 4)
      hT isBounded_ball isOpen_ball (nonempty_ball.mpr hR)
      ((hc.mono hsub).sub
        (continuousOn_const.mul (by dsimp [b]; fun_prop)))
      (fun t htm x _ => (hx t htm x).sub (contDiffAt_const.mul (hb t).contDiffAt))
      (fun t htm x _ => by
        have hd : HasDerivAt (fun s => b s x) 4 t := by
          simpa [b] using (((hasDerivAt_id t).const_mul 4).const_add (‖x‖ ^ 2))
        exact ((ht t htm x).sub (hd.const_mul ε)).hasDerivWithinAt)
      (fun t htm x _ => by
        have hpert : Δ (fun y => ε * b t y) x = ε * 4 := by
          change Δ (ε • b t) x = _
          rw [laplacian_smul ε (hb t).contDiffAt, hΔ, smul_eq_mul]
        rw [show w t = (u t) - (fun y => ε * b t y) from rfl,
          (hx t htm x).laplacian_sub (contDiffAt_const.mul (hb t).contDiffAt), hpert]
        linarith [hpde t htm x])
    have hpnon : w p.1 p.2 ≤ 0 := by
      rcases hp with ⟨ht0, _⟩ | ⟨htp, hsp⟩
      · change p.1 = 0 at ht0
        dsimp [w, b]
        rw [ht0]
        nlinarith [hinit p.2, mul_nonneg he.le (sq_nonneg ‖p.2‖)]
      · have hnorm : ‖p.2‖ = R := by
          simpa [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hsp
        dsimp [w, b]
        rw [hnorm]
        nlinarith [hbound p.1 htp p.2, mul_nonneg he.le htp.1]
    have hmem : (T, X) ∈ Icc 0 T ×ˢ closure (ball (0 : Plane) R) :=
      ⟨right_mem_Icc.mpr hT, subset_closure (by simpa using hXR)⟩
    exact sub_nonpos.mp ((hmax hmem).trans hpnon)
  have hlim : Tendsto (fun ε : ℝ => ε * (‖X‖ ^ 2 + 4 * T)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hi.mul_const (‖X‖ ^ 2 + 4 * T)
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono (fun ε he => hε ε he))

private theorem kernel_plane (t : ℝ) (x : Plane) :
    heatKernel Plane t x = (4 * π * t)⁻¹ * exp (-‖x‖ ^ 2 / (4 * t)) := by
  simp only [heatKernel, Plane, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    show (-(2 : ℝ) / 2) = -1 by norm_num, rpow_neg_one]

private theorem kernel_contDiff (t : ℝ) : ContDiff ℝ 2 (heatKernel Plane t) := by
  simp_rw [funext (kernel_plane t)]
  exact contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const _).exp

private theorem exists_kernel_majorant {g : Plane → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, g x ≤ M * heatKernel Plane 1 x := by
  have hp (x : Plane) : 0 < heatKernel Plane 1 x := heatKernel_pos one_pos x
  obtain ⟨M, hM⟩ := hc.bddAbove_image (hg.div (kernel_contDiff 1).continuous
    (fun x => (hp x).ne')).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (div_le_iff₀ (hp x)).mp ((hM ⟨x, hx, rfl⟩).trans (le_max_left _ _))
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact mul_nonneg (le_max_right _ _) (hp x).le

private theorem gaussian_upper_bound {d α β S₀ : ℝ} {S I : ℝ → Plane → ℝ}
    (hd : 0 < d) (hβ : 0 < β) (hS : 0 < S₀) (hr : 0 < S₀ * β - α)
    (h : IsSpatialSolution d α β S I) (hinit : ∀ x, S 0 x = S₀)
    {M : ℝ} (hM : 0 ≤ M) (hM₀ : ∀ x, I 0 x ≤ M * heatKernel Plane 1 x)
    {T : ℝ} (hT : 0 < T) (X : Plane) :
    I T X ≤ exp ((S₀ * β - α) * T) * (M * heatKernel Plane (1 + d * T) X) := by
  let r := S₀ * β - α
  let a := fun s : ℝ => exp (-r * (s / d))
  let k := fun (s : ℝ) (x : Plane) => heatKernel Plane (1 + s) x
  let u := fun (s : ℝ) (x : Plane) => a s * I (s / d) x - M * k s x
  obtain ⟨C, hC⟩ := h.2.2.1 T hT
  have htime {s : ℝ} (hs : s ≤ d * T) : s / d ≤ T :=
    (div_le_iff₀ hd).mpr (by linarith)
  have hI (s : ℝ) (hs : s ∈ Icc 0 (d * T)) (x : Plane) :=
    hC (s / d) (div_nonneg hs.1 hd.le) (htime hs.2) x
  have hSle (s : ℝ) (hs : s ∈ Icc 0 (d * T)) (x : Plane) : S (s / d) x ≤ S₀ := by
    rw [h.susceptible_eq (div_nonneg hs.1 hd.le), hinit]
    apply mul_le_of_le_one_right hS.le
    apply exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le)
    exact intervalIntegral.integral_nonneg (div_nonneg hs.1 hd.le)
      (fun t ht => (hC t ht.1 (ht.2.trans (htime hs.2)) x).2.2.1)
  let q := fun t x => d * Δ (I t) x - α * I t x + β * S t x * I t x
  let ut := fun s x => a s * ((q (s / d) x - r * I (s / d) x) / d) - M * Δ (k s) x
  have hpos : 0 < d * T := mul_pos hd hT
  have hle : u (d * T) X ≤ 0 := by
    apply subcaloric_nonpos (ut := ut) hpos.le (C := C)
    · have hi := h.2.1.comp (f := fun p : ℝ × Plane => (p.1 / d, p.2))
          (continuous_fst.div_const d |>.prodMk continuous_snd).continuousOn
          (s := Icc 0 (d * T) ×ˢ (univ : Set Plane))
          (fun p hp => ⟨div_nonneg hp.1.1 hd.le, trivial⟩)
      apply ContinuousOn.sub (ContinuousOn.mul (by dsimp [a]; fun_prop) hi)
      apply ContinuousOn.mul continuousOn_const
      change ContinuousOn (fun p : ℝ × Plane => heatKernel Plane (1 + p.1) p.2) _
      simp_rw [kernel_plane]
      apply ContinuousOn.mul
      · apply ContinuousOn.inv₀ (by fun_prop)
        intro p hp
        have := hp.1.1
        positivity
      · apply continuous_exp.comp_continuousOn
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro p hp
        have := hp.1.1
        positivity
    · intro s hs x
      exact (contDiffAt_const.mul (h.2.2.2 _ (div_pos hs.1 hd) x).1).sub
        (contDiffAt_const.mul (kernel_contDiff _).contDiffAt)
    · intro s hs x
      have hj : HasDerivAt (fun t : ℝ => t / d) (1 / d) s := (hasDerivAt_id s).div_const d
      have hI' := ((h.2.2.2 _ (div_pos hs.1 hd) x).2.2).comp s hj
      have ha := (hj.const_mul (-r)).exp
      have hspos : 0 < 1 + s := by linarith [hs.1]
      have hk := (heatKernel_hasDerivAt_time_eq_laplacian hspos x).comp
        s ((hasDerivAt_id s).const_add 1)
      exact ((ha.mul hI').sub (hk.const_mul M)).congr_deriv (by dsimp [ut, q, k, a]; ring)
    · intro s hs x
      have hx := (h.2.2.2 (s / d) (div_pos hs.1 hd) x).1
      have hk := (kernel_contDiff (1 + s)).contDiffAt (x := x)
      have hlap : Δ (u s) x = a s * Δ (I (s / d)) x - M * Δ (k s) x := by
        change Δ ((a s • I (s / d)) - M • k s) x = _
        have hax : ContDiffAt ℝ 2 (a s • I (s / d)) x := contDiffAt_const.smul hx
        have hMk : ContDiffAt ℝ 2 (M • k s) x := contDiffAt_const.smul hk
        rw [hax.laplacian_sub hMk,
          laplacian_smul _ hx, laplacian_smul _ hk, smul_eq_mul, smul_eq_mul]
      rw [hlap]
      apply sub_le_sub_right
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply (div_le_iff₀ hd).mpr
      dsimp [q, r]
      have hdiff := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSle s ⟨hs.1.le, hs.2⟩ x) hβ.le)
        (hI s ⟨hs.1.le, hs.2⟩ x).2.2.1
      linarith
    · intro x
      simpa [u, a, k] using sub_nonpos.mpr (hM₀ x)
    · intro s hs x
      have hak : a s ≤ 1 := exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (div_nonneg hs.1 hd.le))
      have hks : 0 ≤ M * k s x := mul_nonneg hM (heatKernel_pos (by linarith [hs.1]) x).le
      exact (sub_le_self _ hks).trans (((mul_le_mul_of_nonneg_right hak
        (hI s hs x).2.2.1).trans_eq (one_mul _)).trans (hI s hs x).2.2.2)
  have hh := sub_nonpos.mp hle
  change exp (-r * (d * T / d)) * I (d * T / d) X ≤ M * heatKernel Plane (1 + d * T) X at hh
  rw [mul_div_cancel_left₀ _ hd.ne', neg_mul, exp_neg] at hh
  calc
    I T X = exp (r * T) * ((exp (r * T))⁻¹ * I T X) := by
      rw [← mul_assoc, mul_inv_cancel₀ (exp_pos _).ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (exp_pos _).le

private theorem kernel_exp_bound {u : ℝ} (hu : 1 ≤ u) (x : Plane) (l : ℝ) :
    heatKernel Plane u x ≤ exp (l ^ 2 * u - l * ‖x‖) := by
  have hu₀ : 0 < u := by linarith
  have hp : 1 ≤ 4 * π * u := by nlinarith [pi_gt_three, mul_nonneg (sub_nonneg.mpr hu) pi_pos.le]
  rw [kernel_plane]
  calc
    _ ≤ exp (-‖x‖ ^ 2 / (4 * u)) :=
      mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hp)
    _ ≤ _ := by
      apply exp_le_exp.mpr
      apply (div_le_iff₀ (by positivity : 0 < 4 * u)).mpr
      nlinarith [sq_nonneg (‖x‖ - 2 * l * u)]

/-- Cumulative infection converges uniformly to zero beyond any speed strictly greater
than the linear spreading speed. -/
private theorem IsSpatialSolution.exterior_decay {d α β S₀ : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hβ : 0 < β) (hS₀ : 0 < S₀)
    (hr : 0 < S₀ * β - α) (hinit : ∀ x, S 0 x = S₀)
    (hcont : Continuous (I 0)) (hcompact : HasCompactSupport (I 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ∀ x : Plane, (2 * sqrt (d * (S₀ * β - α)) + ε) * t ≤ ‖x‖ →
        |cumulativeInfection I t x| < δ := by
  intro ε hε δ hδ
  let r := S₀ * β - α
  let l := sqrt (r / d)
  have hl : 0 < l := sqrt_pos.mpr (div_pos hr hd)
  have hlsq : l ^ 2 * d = r := (eq_div_iff hd.ne').mp (sq_sqrt (div_pos hr hd).le)
  have hsqrt : sqrt (d * r) = d * l := by
    rw [show d * r = (d * l) ^ 2 by linear_combination -d * hlsq,
      sqrt_sq (mul_pos hd hl).le]
  obtain ⟨M, hM, hM₀⟩ := exists_kernel_majorant hcont hcompact
  let A := M * exp (l ^ 2)
  have hA : 0 ≤ A := mul_nonneg hM (exp_pos _).le
  have hlim : Tendsto (fun t : ℝ => A * (t * exp (-(l * ε) * t))) atTop (𝓝 0) := by
    simpa only [rpow_one, neg_mul, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (l * ε) (mul_pos hl hε)).const_mul A
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_lt_const hδ)
  refine ⟨max T 1, by positivity, fun t ht x hx => ?_⟩
  have ht₀ : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans ht)
  obtain ⟨_, hbound⟩ := h.2.2.1 t ht₀
  have hv : 0 ≤ cumulativeInfection I t x := intervalIntegral.integral_nonneg ht₀.le
    (fun s hs => (hbound s hs.1 hs.2 x).2.2.1)
  have hsup (s : ℝ) (hs : s ∈ Icc 0 t) : I s x ≤ A * exp (-(l * ε) * t) := by
    have hg : I s x ≤ exp (r * s) * (M * heatKernel Plane (1 + d * s) x) := by
      rcases hs.1.eq_or_lt with hzero | hpos
      · simpa [← hzero] using hM₀ x
      · exact gaussian_upper_bound hd hβ hS₀ hr h hinit hM hM₀ hpos x
    have htangent := kernel_exp_bound (le_add_of_nonneg_right (mul_nonneg hd.le hs.1)) x l
    change (2 * sqrt (d * r) + ε) * t ≤ ‖x‖ at hx
    have hrate : r * s + (l ^ 2 * (1 + d * s) - l * ‖x‖) ≤ l ^ 2 + -(l * ε) * t := by
      rw [hsqrt] at hx
      nlinarith [mul_le_mul_of_nonneg_left hx hl.le,
        mul_le_mul_of_nonneg_left hs.2 hr.le,
        congrArg (fun a : ℝ => a * s) hlsq, congrArg (fun a : ℝ => a * t) hlsq]
    calc
      I s x ≤ _ := hg
      _ ≤ exp (r * s) * (M * exp (l ^ 2 * (1 + d * s) - l * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htangent hM) (exp_pos _).le
      _ = M * exp (r * s + (l ^ 2 * (1 + d * s) - l * ‖x‖)) := by rw [exp_add]; ring
      _ ≤ M * exp (l ^ 2 + -(l * ε) * t) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hrate) hM
      _ = A * exp (-(l * ε) * t) := by rw [exp_add]; dsimp [A]; ring
  rw [abs_of_nonneg hv]
  have hinter := intervalIntegral.integral_mono_on ht₀.le
    (infection_intervalIntegrable (continuousOn_time_slice h.2.1 x) ht₀.le)
    intervalIntegrable_const hsup
  calc
    cumulativeInfection I t x ≤ _ := hinter
    _ = A * (t * exp (-(l * ε) * t)) := by simp [intervalIntegral.integral_const, mul_left_comm]
    _ < δ := hT t ((le_max_left _ _).trans ht)

private noncomputable abbrev direction (e : Plane) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x e

private theorem continuous_direction {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (e : Plane) :
    Continuous (direction e f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem contDiff_direction {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (e : Plane) :
    ContDiff ℝ 1 (direction e f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem laplacian_pair {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) :
    Δ f = direction (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (direction (EuclideanSpace.basisFun (Fin 2) ℝ 0) f) +
      direction (EuclideanSpace.basisFun (Fin 2) ℝ 1)
      (direction (EuclideanSpace.basisFun (Fin 2) ℝ 1) f) := by
  ext x
  rw [MathlibExt.Analysis.PDE.GaussianSmoothing.laplacian_eq_sum_fderiv
    (EuclideanSpace.basisFun (Fin 2) ℝ) hf, Fin.sum_univ_two]
  rfl

private theorem continuous_lap {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [laplacian_pair hf]
  exact (continuous_direction (contDiff_direction hf _) _).add
    (continuous_direction (contDiff_direction hf _) _)

private theorem compact_lap {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (hk : HasCompactSupport f) :
    HasCompactSupport (Δ f) := by
  rw [laplacian_pair hf]
  exact ((hk.fderiv_apply ℝ _).fderiv_apply ℝ _).add ((hk.fderiv_apply ℝ _).fderiv_apply ℝ _)

private theorem integrate_direction {f g : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) (e : Plane) :
    (∫ x, f x * direction e g x) = -(∫ x, direction e f x * g x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_direction hf e).mul hg.continuous).integrable_of_hasCompactSupport
      hk.mul_left
  · exact (hf.continuous.mul (continuous_direction hg e)).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ e).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_left
  · exact fun x _ => hf.differentiable (by norm_num) x
  · exact fun x _ => hg.differentiable (by norm_num) x

private theorem integrate_laplacian {f g : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hk : HasCompactSupport g) :
    (∫ x, f x * Δ g x) = ∫ x, Δ f x * g x := by
  have h (e : Plane) : (∫ x, f x * direction e (direction e g) x) =
      ∫ x, direction e (direction e f) x * g x := by
    rw [integrate_direction (hf.of_le (by norm_num)) (contDiff_direction hg e)
      (hk.fderiv_apply ℝ e), integrate_direction (contDiff_direction hf e)
      (hg.of_le (by norm_num)) hk, neg_neg]
  have hi (e : Plane) : Integrable (fun x => f x * direction e (direction e g) x) :=
    (hf.continuous.mul (continuous_direction (contDiff_direction hg e) e))
      |>.integrable_of_hasCompactSupport ((hk.fderiv_apply ℝ e).fderiv_apply ℝ e).mul_left
  have hj (e : Plane) : Integrable (fun x => direction e (direction e f) x * g x) :=
    ((continuous_direction (contDiff_direction hf e) e).mul
    hg.continuous).integrable_of_hasCompactSupport (μ := volume) hk.mul_left
  simp only [laplacian_pair hg, laplacian_pair hf, Pi.add_apply, mul_add, add_mul,
    integral_add (hi _) (hi _), integral_add (hj _) (hj _), h]

private theorem laplacian_affine {f g : Plane → ℝ} {x : Plane} (e c : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => e * f y - g y - c) x = e * Δ f x - Δ g x := by
  have he : ContDiffAt ℝ 2 (e • f) x := contDiffAt_const.smul hf
  have hc : ContDiffAt ℝ 2 (fun _ : Plane => c) x := contDiffAt_const
  calc
    _ = Δ (e • f - g) x - Δ (fun _ : Plane => c) x := (he.sub hg).laplacian_sub hc
    _ = _ := by
      rw [he.laplacian_sub hg, laplacian_smul e hf]
      simp [InnerProductSpace.laplacian_const]

private theorem time_increment_bound {d α β : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    {K : Set Plane} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ t ∈ Icc a (a + 1), ∀ x ∈ K, |I t x - I a x| ≤ B * (t - a) := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : Plane)
  let χ : ContDiffBump (0 : Plane) := ⟨R, R + 1, hR, by linarith⟩
  obtain ⟨C, hC⟩ := h.2.2.1 (a + 1) (by linarith)
  have hC₀ := hC a ha.le (by linarith) 0
  have hCpos : 0 ≤ C := hC₀.1.trans hC₀.2.1
  let F := fun s x => -α * I s x + β * S s x * I s x
  let N := |α| * C + |β| * C * C
  have hF (s : ℝ) (hs : s ∈ Icc a (a + 1)) (x : Plane) : |F s x| ≤ N := by
    obtain ⟨hs₀, hsC, hi₀, hiC⟩ := hC s (ha.le.trans hs.1) hs.2 x
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · simpa [abs_mul, abs_of_nonneg hi₀] using mul_le_mul_of_nonneg_left hiC (abs_nonneg α)
    · simp only [abs_mul, abs_of_nonneg hi₀, abs_of_nonneg hs₀]
      gcongr
  have hdI : ContDiff ℝ 2 (I a) := contDiff_iff_contDiffAt.mpr fun x => (h.2.2.2 a ha x).1
  have hsigned (e : ℝ) (he : |e| ≤ 1) : ∃ L : ℝ, ∀ t ∈ Icc a (a + 1), ∀ x ∈ K,
      e * (I t x - I a x) ≤ L * (t - a) := by
    let g := fun x => χ x * (e * I a x - C)
    have hg : ContDiff ℝ 2 g := χ.contDiff.mul ((contDiff_const.mul hdI).sub contDiff_const)
    have hgk : HasCompactSupport g := χ.hasCompactSupport.mul_right
    obtain ⟨D, hD⟩ := (compact_lap hg hgk).exists_bound_of_continuous (continuous_lap hg)
    let L := N / d + D
    refine ⟨L * d, fun t ht x hx => ?_⟩
    let τ := d * (t - a)
    have hτ : 0 ≤ τ := mul_nonneg hd.le (sub_nonneg.mpr ht.1)
    let j := fun s : ℝ => a + s / d
    have hj {s : ℝ} (hs : s ∈ Icc 0 τ) : j s ∈ Icc a (a + 1) := by
      have hdiv := (div_le_iff₀ hd).mpr (by linarith only [hs.2] : s ≤ (t - a) * d)
      exact ⟨le_add_of_nonneg_right (div_nonneg hs.1 hd.le), by dsimp [j]; linarith [ht.2]⟩
    have hei (s : ℝ) (hs : s ∈ Icc a (a + 1)) (y : Plane) : e * I s y ≤ C := by
      have hi := hC s (ha.le.trans hs.1) hs.2 y
      exact (mul_le_of_le_one_left hi.2.2.1 ((le_abs_self _).trans he)).trans hi.2.2.2
    let u := fun (s : ℝ) (y : Plane) => e * I (j s) y - g y - (C + L * s)
    let ut := fun s y => e * ((d * Δ (I (j s)) y + F (j s) y) / d) - L
    obtain ⟨G, hG⟩ := hgk.exists_bound_of_continuous hg.continuous
    have hu : u τ x ≤ 0 := by
      apply subcaloric_nonpos (ut := ut) hτ (C := G + |L| * τ)
      · have hc : ContinuousOn (fun p : ℝ × Plane => I (j p.1) p.2) (Icc 0 τ ×ˢ univ) :=
          h.2.1.comp (f := fun p : ℝ × Plane => (j p.1, p.2)) (by dsimp [j]; fun_prop)
            (fun p hp => ⟨ha.le.trans (hj hp.1).1, trivial⟩)
        exact ((continuousOn_const.mul hc).sub
          (hg.continuous.comp continuous_snd).continuousOn).sub
          (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
      · intro s hs y
        have hxI := (h.2.2.2 (j s) (ha.trans_le (hj ⟨hs.1.le, hs.2⟩).1) y).1
        exact ((contDiffAt_const.mul hxI).sub hg.contDiffAt).sub contDiffAt_const
      · intro s hs y
        have hder := (h.2.2.2 (j s) (ha.trans_le (hj ⟨hs.1.le, hs.2⟩).1) y).2.2
        have hj' : HasDerivAt j (1 / d) s := ((hasDerivAt_id s).div_const d).const_add a
        have hl := ((hasDerivAt_id s).const_mul L).const_add C
        exact ((((hder.comp s hj').const_mul e).sub_const (g y)).sub hl).congr_deriv
          (by dsimp [ut, F]; ring)
      · intro s hs y
        have htime := hj ⟨hs.1.le, hs.2⟩
        have hxI := (h.2.2.2 (j s) (ha.trans_le htime.1) y).1
        have hLap : Δ (u s) y = e * Δ (I (j s)) y - Δ g y :=
          laplacian_affine e (C + L * s) hxI hg.contDiffAt
        have hb : e * F (j s) y ≤ N := by
          simpa only [abs_mul] using (le_abs_self (e * F (j s) y)).trans
            (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hF _ htime y))
        have hΔ : Δ g y ≤ D := (le_abs_self _).trans (hD y)
        rw [hLap]
        dsimp [ut, L]
        field_simp [hd.ne']
        nlinarith [mul_le_mul_of_nonneg_right hΔ hd.le]
      · intro y
        have hval := hei a ⟨le_rfl, by linarith⟩ y
        simp only [u, j, zero_div, add_zero, mul_zero, g]
        nlinarith [mul_nonneg (sub_nonneg.mpr (χ.le_one (x := y))) (sub_nonneg.mpr hval)]
      · intro s hs y
        have hgy : -g y ≤ G := (neg_le_abs _).trans (hG y)
        have hLs : -(L * s) ≤ |L| * τ := by
          calc
            _ ≤ |L * s| := neg_le_abs _
            _ = |L| * s := by rw [abs_mul, abs_of_nonneg hs.1]
            _ ≤ _ := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg L)
        dsimp [u]
        linarith [hei (j s) (hj hs) y]
    have hχ : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall (hKR hx))
    have hjτ : j τ = t := by dsimp [j, τ]; field_simp; ring
    simp only [u, hjτ, g, hχ, one_mul, τ] at hu
    linarith
  obtain ⟨L, hL⟩ := hsigned 1 (by norm_num)
  obtain ⟨M, hM⟩ := hsigned (-1) (by norm_num)
  refine ⟨max L M, fun t ht x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right (le_max_right L M) (sub_nonneg.mpr ht.1)
    linarith [hM t ht x hx]
  · have := mul_le_mul_of_nonneg_right (le_max_left L M) (sub_nonneg.mpr ht.1)
    linarith [hL t ht x hx]

private theorem space_slice {u : ℝ → Plane → ℝ}
    (h : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (u t) :=
  h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, trivial⟩)

private theorem continuous_cumulative {I : ℝ → Plane → ℝ}
    (h : ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ univ)) :
    ContinuousOn (Function.uncurry (cumulativeInfection I)) (Ici 0 ×ˢ univ) := by
  let g := fun (p : ℝ × Plane) (s : ℝ) => I (max s 0) p.2
  have hg : Continuous (Function.uncurry g) := h.comp_continuous
    ((continuous_snd.max continuous_const).prodMk (continuous_snd.comp continuous_fst))
    (fun p => ⟨le_max_right _ _, trivial⟩)
  have hcont : Continuous (fun p : ℝ × Plane => ∫ s in (0 : ℝ)..p.1, g p s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg continuous_fst
  apply hcont.continuousOn.congr
  intro p hp
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hp.1] at hs
  simp [g, max_eq_left hs.1]

private theorem continuous_pairing {u : ℝ → Plane → ℝ} {φ : Plane → ℝ}
    (h : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hc : Continuous φ) (hk : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ x, u t x * φ x) (Ici 0) := by
  apply continuousOn_integral_of_compact_support hk
  · exact (h.mono (Set.prod_mono_right (subset_univ _))).mul
      (hc.comp continuous_snd).continuousOn
  · intro t x _ hx
    simp [image_eq_zero_of_notMem_tsupport hx]

private theorem pairing_right_deriv {u : ℝ → Plane → ℝ} {du φ : Plane → ℝ} {a B : ℝ}
    (hc : ∀ t ∈ Icc a (a + 1), Continuous (u t))
    (hφ : Continuous φ) (hk : HasCompactSupport φ)
    (hder : ∀ x, HasDerivAt (fun t => u t x) (du x) a)
    (hinc : ∀ t ∈ Icc a (a + 1), ∀ x ∈ tsupport φ, |u t x - u a x| ≤ B * (t - a)) :
    HasDerivWithinAt (fun t => ∫ x, u t x * φ x) (∫ x, du x * φ x) (Ioi a) a := by
  have ha : a ∈ Icc a (a + 1) := ⟨le_rfl, by linarith⟩
  have hev : ∀ᶠ t in 𝓝[>] a, t ∈ Ioc a (a + 1) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : a < a + 1))] with t ht hle
    exact ⟨ht, hle⟩
  let G := fun (t : ℝ) (x : Plane) => ((u t x - u a x) / (t - a)) * φ x
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)]
  have hlim : Tendsto (fun t => ∫ x, G t x) (𝓝[>] a) (𝓝 (∫ x, du x * φ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => B * |φ x|)
    · filter_upwards [hev] with t ht
      exact ((((hc t ⟨ht.1.le, ht.2⟩).sub (hc a ha)).div_const _).mul hφ).aestronglyMeasurable
    · filter_upwards [hev] with t ht
      apply ae_of_all
      intro x
      by_cases hx : x ∈ tsupport φ
      · dsimp only [G]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sub_pos.mpr ht.1)]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr ht.1)).mpr
          (hinc t ⟨ht.1.le, ht.2⟩ x hx)) (abs_nonneg _)
      · simp [G, image_eq_zero_of_notMem_tsupport hx]
    · exact (hφ.integrable_of_hasCompactSupport hk).abs.const_mul _
    · apply ae_of_all
      intro x
      have hlim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp
        ((hder x).hasDerivWithinAt (s := Ioi a))
      simpa only [G, slope_def_field] using hlim.mul_const (φ x)
  refine hlim.congr' (hev.mono fun t ht => ?_)
  have hi (s : ℝ) (hs : s ∈ Icc a (a + 1)) :
      Integrable (fun x => u s x * φ x) := ((hc s hs).mul hφ).integrable_of_hasCompactSupport
        hk.mul_left
  rw [slope_def_field, ← integral_sub (hi t ⟨ht.1.le, ht.2⟩) (hi a ha), ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp [G]; ring

private theorem increment_of_bounded_deriv {u du : ℝ → Plane → ℝ} {a L : ℝ}
    (hd : ∀ t ∈ Icc a (a + 1), ∀ x, HasDerivAt (fun s => u s x) (du t x) t)
    (hL : ∀ t ∈ Icc a (a + 1), ∀ x, |du t x| ≤ L) :
    ∀ t ∈ Icc a (a + 1), ∀ x, |u t x - u a x| ≤ L * (t - a) := by
  intro t ht x
  have h0 : a ∈ Icc a (a + 1) := ⟨le_rfl, by linarith⟩
  have h := (convex_Icc a (a + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs x).hasDerivWithinAt) (fun s hs => hL s hs x) h0 ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using h

/-- Testing the cumulative equation transfers the spatial Laplacian onto the test function. -/
private theorem IsSpatialSolution.weak_reduction {d α β S₀ : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hinit : ∀ x, S 0 x = S₀)
    {t : ℝ} (ht : 0 < t) (φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    let v := cumulativeInfection I
    let f := fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z
    (∫ x, I t x * φ x) - d * (∫ x, v t x * Δ (φ : Plane → ℝ) x) =
      ∫ x, (f (v t x) + I 0 x) * φ x := by
  let v := cumulativeInfection I
  let f := fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z
  let P := fun s x => I s x + (S s x + α * v s x)
  let g : Plane → ℝ := Δ (φ : Plane → ℝ)
  let W := fun s => (∫ x, P s x * φ x) - d * (∫ x, v s x * g x)
  have hv := continuous_cumulative h.2.1
  have hP : ContinuousOn (Function.uncurry P) (Ici 0 ×ˢ univ) :=
    h.2.1.add (h.1.add (continuousOn_const.mul hv))
  have hφ : ContDiff ℝ 2 (φ : Plane → ℝ) := φ.contDiff.of_le (by simp)
  have hg : Continuous g := continuous_lap hφ
  have hgk : HasCompactSupport g := compact_lap hφ φ.hasCompactSupport
  have hcW : ContinuousOn W (Ici 0) := (continuous_pairing hP φ.continuous φ.hasCompactSupport).sub
    (continuousOn_const.mul (continuous_pairing hv hg hgk))
  have hdW (a : ℝ) (ha : 0 < a) : HasDerivWithinAt W 0 (Ioi a) a := by
    obtain ⟨C, hC⟩ := h.2.2.1 (a + 1) (by linarith)
    let J := Icc a (a + 1)
    have hbound {s : ℝ} (hs : s ∈ J) := hC s (ha.le.trans hs.1) hs.2
    have hv' (s : ℝ) (hs : s ∈ J) (x : Plane) : HasDerivAt (fun y => v y x) (I s x) s :=
      h.hasDerivAt_cumulativeInfection (ha.trans_le hs.1) x
    have hinv := increment_of_bounded_deriv hv' (fun s hs x => by
      have hi := hbound hs x
      simpa only [abs_of_nonneg hi.2.2.1] using hi.2.2.2)
    have hvpair := pairing_right_deriv
      (fun s hs => space_slice hv (ha.le.trans hs.1)) hg hgk
      (hv' a ⟨le_rfl, by linarith⟩) (fun s hs x _ => hinv s hs x)
    let Q := fun s x => S s x + α * v s x
    let q := fun s x => -(β * S s x * I s x) + α * I s x
    have hQ (s : ℝ) (hs : s ∈ J) (x : Plane) : HasDerivAt (fun y => Q y x) (q s x) s :=
      ((h.2.2.2 s (ha.trans_le hs.1) x).2.1).add ((hv' s hs x).const_mul α)
    have hCpos : 0 ≤ C := (hbound (show a ∈ J from ⟨le_rfl, by linarith⟩) 0).1.trans
      (hbound (show a ∈ J from ⟨le_rfl, by linarith⟩) 0).2.1
    let L := |β| * C * C + |α| * C
    have hq (s : ℝ) (hs : s ∈ J) (x : Plane) : |q s x| ≤ L := by
      obtain ⟨hs₀, hsC, hi₀, hiC⟩ := hbound hs x
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · simp only [abs_neg, abs_mul, abs_of_nonneg hs₀, abs_of_nonneg hi₀]
        gcongr
      · simpa only [abs_mul, abs_of_nonneg hi₀] using mul_le_mul_of_nonneg_left hiC (abs_nonneg α)
    have hinc := increment_of_bounded_deriv hQ hq
    obtain ⟨B, hB⟩ := time_increment_bound h hd ha φ.hasCompactSupport
    have haJ : a ∈ J := ⟨le_rfl, by linarith⟩
    have htest : HasDerivWithinAt (fun s => ∫ x, P s x * φ x)
        (∫ x, (d * Δ (I a) x) * φ x) (Ioi a) a := by
      apply pairing_right_deriv (fun s hs => space_slice hP (ha.le.trans hs.1)) φ.continuous
        φ.hasCompactSupport (B := B + L)
      · intro x
        exact (((h.2.2.2 a ha x).2.2).add (hQ a haJ x)).congr_deriv (by dsimp [q]; ring)
      · intro s hs x hx
        change |I s x + Q s x - (I a x + Q a x)| ≤ _
        rw [add_sub_add_comm, add_mul]
        exact (abs_add_le ..).trans (add_le_add (hB s hs x hx) (hinc s hs x))
    have hlap := integrate_laplacian
      (contDiff_iff_contDiffAt.mpr (fun x => (h.2.2.2 a ha x).1)) hφ φ.hasCompactSupport
    exact (htest.sub (hvpair.const_mul d)).congr_deriv (by
      simp only [mul_assoc, integral_const_mul, g, hlap, sub_self])
  have hWt : W t = W 0 := by
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), W t = W a := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
        with a ha hat
      apply constant_of_has_deriv_right_zero (a := a) (b := t) _ _ t ⟨hat.le, le_rfl⟩
      · exact hcW.mono (fun _ hs => ha.le.trans hs.1)
      · intro s hs
        exact hasDerivWithinAt_Ioi_iff_Ici.mp (hdW s (ha.trans_le hs.1))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
      ((hcW 0 le_rfl).mono Ioi_subset_Ici_self)
  have hi {u : Plane → ℝ} (hu : Continuous u) : Integrable (fun x => u x * φ x) :=
    (hu.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hsource : Continuous (fun x => f (v t x) + I 0 x) :=
    ((by dsimp [f]; fun_prop : Continuous f).comp (space_slice hv ht.le)).add
      (space_slice h.2.1 le_rfl)
  have heq : (∫ x, P t x * φ x) + (∫ x, (f (v t x) + I 0 x) * φ x) =
      (∫ x, I t x * φ x) + ∫ x, P 0 x * φ x := by
    rw [← integral_add (hi (space_slice hP ht.le)) (hi hsource),
      ← integral_add (hi (space_slice h.2.1 ht.le)) (hi (space_slice hP le_rfl))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [P, f, h.susceptible_eq ht.le, hinit, v, cumulativeInfection,
      intervalIntegral.integral_same, mul_zero, add_zero]
    ring
  have hWzero : W 0 = ∫ x, P 0 x * φ x := by simp [W, v, cumulativeInfection]
  rw [hWzero] at hWt
  change (∫ x, P t x * φ x) - d * (∫ x, v t x * g x) = _ at hWt
  change (∫ x, I t x * φ x) - d * (∫ x, v t x * g x) = ∫ x, (f (v t x) + I 0 x) * φ x
  linarith only [hWt, heq]

open ContinuousLinearMap
open scoped Convolution ContDiff

private theorem laplacian_kernel_translate (k : Plane → ℝ) (x y : Plane) :
    Δ (fun z => k (x - z)) y = Δ k (x - y) := by
  let n := LinearIsometryEquiv.neg ℝ (E := Plane)
  have heq : (fun z => k (x - z)) = fun z => (k ∘ n) (z - x) := by
    ext z
    simp [n, sub_eq_add_neg]
  rw [heq]
  calc
    _ = Δ (k ∘ n) (y - x) := by
      simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub]
    _ = _ := by
      rw [MathlibExt.Analysis.Complex.LogNormHarmonicPlaneWanted.laplacian_comp_linearIsometryEquiv]
      simp [n, sub_eq_add_neg]

private theorem convolve_direction {u k : Plane → ℝ} (hu : Continuous u) (hk : ContDiff ℝ 1 k)
    (hc : HasCompactSupport k) (e : Plane) :
    direction e (u ⋆[lsmul ℝ ℝ] k) = u ⋆[lsmul ℝ ℝ] direction e k := by
  funext x
  exact ((congrArg (fun L : Plane →L[ℝ] ℝ => L e)
    (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu.locallyIntegrable hk x).fderiv).trans
    (convolution_precompR_apply _ hu.locallyIntegrable (hc.fderiv ℝ)
      (hk.continuous_fderiv (by norm_num)) x e))

private theorem convolve_laplacian {u k : Plane → ℝ} (hu : Continuous u) (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) (x : Plane) :
    Δ (u ⋆[lsmul ℝ ℝ] k) x = ∫ y, u y * Δ (fun z => k (x - z)) y := by
  have huK : ContDiff ℝ 2 (u ⋆[lsmul ℝ ℝ] k) :=
    hc.contDiff_convolution_right _ hu.locallyIntegrable hk
  have hdir (e : Plane) :
      direction e (direction e (u ⋆[lsmul ℝ ℝ] k)) =
        u ⋆[lsmul ℝ ℝ] direction e (direction e k) := by
    rw [convolve_direction hu (hk.of_le (by norm_num)) hc, convolve_direction hu
      (contDiff_direction hk e) (hc.fderiv_apply ℝ e)]
  have hi (e : Plane) : Integrable (fun y => u y * direction e (direction e k) (x - y)) :=
    (hu.mul ((continuous_direction (contDiff_direction hk e) e).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (((hc.fderiv_apply ℝ e).fderiv_apply ℝ e).comp_homeomorph (Homeomorph.subLeft x)).mul_left
  simp only [laplacian_kernel_translate, laplacian_pair huK, laplacian_pair hk, Pi.add_apply,
    hdir, mul_add, integral_add (hi _) (hi _), convolution_lsmul, smul_eq_mul]

private theorem elliptic_nonpos {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    {α d M : ℝ} (hα : 0 < α) (hd : 0 < d) (hM : ∀ x, u x ≤ M)
    (hLu : ∀ x, α * u x ≤ d * Δ u x) (x : Plane) : u x ≤ 0 := by
  let r := α / d
  have hr : 0 < r := div_pos hα hd
  have hT (T : ℝ) (hT : 0 ≤ T) : exp (r * T) * u x ≤ M := by
    let w := fun (t : ℝ) (y : Plane) => exp (r * t) * u y - M
    suffices w T x ≤ 0 from sub_nonpos.mp this
    apply subcaloric_nonpos (ut := fun t y => exp (r * t) * (r * u y)) hT
      (C := exp (r * T) * |M| + |M|)
    · exact (((continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (hu.continuous.comp continuous_snd)).sub continuous_const).continuousOn
    · exact fun t _ y => (contDiffAt_const.mul hu.contDiffAt).sub contDiffAt_const
    · intro t _ y
      exact (((((hasDerivAt_id t).const_mul r).exp).mul_const (u y)).sub_const M).congr_deriv
        (by simp; ring)
    · intro t _ y
      have hess : Δ (w t) y = exp (r * t) * Δ u y := by
        have hb := laplacian_affine (exp (r * t)) M (hu.contDiffAt (x := y))
          (contDiffAt_const (c := (0 : ℝ)))
        simpa only [sub_zero, InnerProductSpace.laplacian_const, Pi.zero_apply] using hb
      rw [hess]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      dsimp [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      linarith [hLu y]
    · simpa [w] using fun y => sub_nonpos.mpr (hM y)
    · intro t ht y
      have hmax := mul_le_mul_of_nonneg_left ((hM y).trans (le_abs_self M)) (exp_pos (r * t)).le
      have hb := mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 hr.le)) (abs_nonneg M)
      dsimp [w]
      linarith [neg_le_abs M]
  by_contra! hpos
  have ht : Tendsto (fun t => exp (r * t) * u x) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)).atTop_mul_const hpos
  obtain ⟨t, ht₀, htM⟩ := ((eventually_ge_atTop (0 : ℝ)).and (ht.eventually_gt_atTop M)).exists
  exact htM.not_ge (hT t ht₀)

private theorem weak_elliptic_nonpos {u : Plane → ℝ} (hu : Continuous u)
    {α d M : ℝ} (hα : 0 < α) (hd : 0 < d) (hM : ∀ x, u x ≤ M)
    (hweak : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤, (∀ y, 0 ≤ φ y) →
      α * (∫ y, u y * φ y) ≤ d * (∫ y, u y * Δ (φ : Plane → ℝ) y)) (x : Plane) : u x ≤ 0 := by
  have hmono (b : ContDiffBump (0 : Plane)) : (b.normed volume ⋆[lsmul ℝ ℝ] u) x ≤ 0 := by
    let k := b.normed volume
    have hkc : HasCompactSupport k := b.hasCompactSupport_normed
    have hk : ContDiff ℝ ∞ k := b.contDiff_normed
    have hs : ContDiff ℝ 2 (u ⋆[lsmul ℝ ℝ] k) := hkc.contDiff_convolution_right _
      hu.locallyIntegrable (hk.of_le (by simp))
    have heq : (b.normed volume ⋆[lsmul ℝ ℝ] u) x = (u ⋆[lsmul ℝ ℝ] k) x := by
      rw [convolution_lsmul_swap, convolution_lsmul]
      simp [k, smul_eq_mul, mul_comm]
    rw [heq]
    apply elliptic_nonpos hs hα hd (M := M)
    · intro z
      rw [convolution_lsmul]
      have hki : Integrable (fun y => k (z - y)) :=
        ((b.integrable_normed (μ := volume)).comp_sub_left z)
      have hmass : (∫ y, k (z - y)) = 1 := by
        rw [integral_sub_left_eq_self]
        exact b.integral_normed
      have hint := (hu.mul (hk.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (μ := volume) (hkc.comp_homeomorph (Homeomorph.subLeft z)).mul_left
      calc
        _ ≤ ∫ y, M * k (z - y) := integral_mono hint (hki.const_mul M)
          (fun y => mul_le_mul_of_nonneg_right (hM y) (b.nonneg_normed _))
        _ = M := by rw [integral_const_mul, hmass, mul_one]
    · intro z
      let φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
        ⟨fun y => k (z - y), hk.comp (contDiff_const.sub contDiff_id),
          hkc.comp_homeomorph (Homeomorph.subLeft z), subset_univ _⟩
      rw [convolve_laplacian hu (hk.of_le (by simp)) hkc z, convolution_lsmul]
      exact hweak φ (fun _ => b.nonneg_normed _)
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let B (n : ℕ) : ContDiffBump (0 : Plane) := ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hl : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hl hu x)
    (.of_forall (fun n => hmono (B n)))

private theorem pairing_sub_const {u φ : Plane → ℝ} (hu : Continuous u) (C : ℝ)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ x, (u x - C) * φ x) = (∫ x, u x * φ x) - C * ∫ x, φ x := by
  have hp : Integrable (fun x => u x * φ x) :=
    (hu.mul hφ).integrable_of_hasCompactSupport hk.mul_left
  simp only [sub_mul, integral_sub hp ((hφ.integrable_of_hasCompactSupport hk).const_mul C),
    integral_const_mul]

/-- A time-independent upper bound on the cumulative infection. -/
private theorem IsSpatialSolution.cumulative_le {d α β S₀ : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hα : 0 < α) (hS : 0 < S₀)
    (hinit : ∀ x, S 0 x = S₀) {M : ℝ} (hM : ∀ x, I 0 x ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (x : Plane) : cumulativeInfection I t x ≤ (S₀ + M) / α := by
  let A := (S₀ + M) / α
  let v := cumulativeInfection I t
  obtain ⟨C, hC⟩ := h.2.2.1 (t + 1) (by linarith)
  rcases ht.eq_or_lt with hzero | ht
  · have hM₀ := ((hC 0 le_rfl (by linarith) x).2.2.1).trans (hM x)
    rw [← hzero]
    simp only [cumulativeInfection, intervalIntegral.integral_same]
    positivity
  have hv : Continuous v := space_slice (continuous_cumulative h.2.1) ht.le
  have hvb (y : Plane) : v y ≤ t * C := by
    have hle := intervalIntegral.integral_mono_on ht.le
      (infection_intervalIntegrable (continuousOn_time_slice h.2.1 y) ht.le)
      intervalIntegrable_const
      (fun s hs => (hC s hs.1 (by linarith [hs.2]) y).2.2.2)
    simpa only [v, cumulativeInfection, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      using hle
  apply sub_nonpos.mp
  apply weak_elliptic_nonpos (u := fun y => v y - A) (hv.sub continuous_const) hα hd
    (fun y => sub_le_sub_right (hvb y) A) _ x
  intro φ hφ
  have hcφ : ContDiff ℝ 2 (φ : Plane → ℝ) := φ.contDiff.of_le (by simp)
  have hΔφ : (∫ y, Δ (φ : Plane → ℝ) y) = 0 := by
    have hh := integrate_laplacian (contDiff_const (c := (1 : ℝ))) hcφ φ.hasCompactSupport
    simpa only [one_mul, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_mul, integral_zero]
      using hh
  rw [pairing_sub_const hv A φ.continuous φ.hasCompactSupport,
    pairing_sub_const hv A (continuous_lap hcφ) (compact_lap hcφ φ.hasCompactSupport), hΔφ,
    mul_zero, sub_zero]
  let f := fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hi {j : Plane → ℝ} (hj : Continuous j) : Integrable (fun y => j y * φ y) :=
    (hj.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hsrc : Integrable (fun y => (f (v y) + I 0 y) * φ y) :=
    hi ((hf.comp hv).add (space_slice h.2.1 le_rfl))
  have hV := hi hv
  have hI := hi (space_slice h.2.1 ht.le)
  have hAA : α * A = S₀ + M := by dsimp [A]; field_simp
  have haux : (∫ y, α * (v y * φ y) + (f (v y) + I 0 y) * φ y) ≤
      ∫ y, (S₀ + M) * φ y + I t y * φ y := by
    apply integral_mono ((hV.const_mul α).add hsrc)
      (((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _).add hI)
    intro y
    dsimp only [Pi.add_apply]
    rw [← mul_assoc, ← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hφ y)
    dsimp [f]
    nlinarith [hM y, (hC t ht.le (by linarith) y).2.2.1,
      mul_nonneg hS.le (exp_pos (-β * v y)).le]
  rw [integral_add (hV.const_mul α) hsrc,
    integral_add ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _)
      hI,
    integral_const_mul, integral_const_mul] at haux
  have hw := h.weak_reduction hd hinit ht φ
  change (∫ y, I t y * φ y) - d * (∫ y, v y * Δ (φ : Plane → ℝ) y) =
    ∫ y, (f (v y) + I 0 y) * φ y at hw
  rw [mul_sub, ← mul_assoc, hAA]
  linarith

private theorem monotone_cumulative {d α β : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (x : Plane) :
    Monotone (fun s : ℝ => cumulativeInfection I (max s 0) x) := by
  intro s t hst
  obtain ⟨C, hC⟩ := h.2.2.1 (max t 0 + 1) (by linarith [le_max_right t 0])
  apply intervalIntegral.integral_mono_interval le_rfl (le_max_right s 0) (max_le_max hst le_rfl)
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      (hC u hu.1.le (by linarith [hu.2]) x).2.2.1
  · exact infection_intervalIntegrable (continuousOn_time_slice h.2.1 x) (le_max_right t 0)

/-- The bounded monotone cumulative infection has a finite limit at every point. -/
private theorem IsSpatialSolution.exists_pointwise_limit {d α β S₀ : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hα : 0 < α) (hS : 0 < S₀)
    (hinit : ∀ x, S 0 x = S₀) {M : ℝ} (hM : ∀ x, I 0 x ≤ M) :
    ∃ w : Plane → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ (S₀ + M) / α) ∧
      ∀ x, Tendsto (fun t => cumulativeInfection I t x) atTop (𝓝 (w x)) := by
  let U := fun t x => cumulativeInfection I (max t 0) x
  let w := fun x => ⨆ t : ℝ, U t x
  have hbound (x : Plane) : BddAbove (range (fun t => U t x)) :=
    ⟨_, forall_mem_range.mpr (fun t => h.cumulative_le hd hα hS hinit hM (le_max_right t 0) x)⟩
  refine ⟨w, fun x => ⟨?_, ?_⟩, fun x => ?_⟩
  · have h₀ := le_ciSup (hbound x) (0 : ℝ)
    simpa [U, w, cumulativeInfection] using h₀
  · exact ciSup_le fun t => h.cumulative_le hd hα hS hinit hM (le_max_right t 0) x
  · exact (tendsto_atTop_ciSup (monotone_cumulative h x) (hbound x)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => by rw [max_eq_left ht])

/-- With a nonzero initial infection and positive diffusivity, infection is positive everywhere
at positive times. -/
private theorem IsSpatialSolution.infection_pos {d α β : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hβ : 0 ≤ β) (hseed : I 0 ≠ 0)
    {T : ℝ} (hT : 0 < T) (x : Plane) : 0 < I T x := by
  obtain ⟨C, hC⟩ := h.2.2.1 T hT
  by_contra! hn
  have hzero : I T x = 0 := le_antisymm hn (hC T hT.le le_rfl x).2.2.1
  let a := fun t : ℝ => -exp (α * t)
  let u := fun t y => a t * I t y
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ => d)
  let q := fun t y => a t * (d * Δ (I t) y + β * S t y * I t y)
  have hu0 : u T x = 0 := by simp [u, hzero]
  have htconst := MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple.strong_maximum_principle
    (T := T) (U := univ) (u := u) (ut := q) (a := fun _ _ => A)
    (b := fun _ _ _ => 0) (c := fun _ _ => 0) isOpen_univ isConnected_univ
    (by
      have hc : Continuous (fun p : ℝ × Plane => a p.1) := by dsimp [a]; fun_prop
      exact hc.continuousOn.mul (h.2.1.mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _))))
    (fun t ht y _ => contDiffAt_const.mul (h.2.2.2 t ht.1 y).1)
    (fun t ht y _ => by
      have ha := ((hasDerivAt_id t).const_mul α).exp.neg
      exact (ha.mul (h.2.2.2 t ht.1 y).2.2).hasDerivWithinAt.congr_deriv
        (by dsimp [a, q]; ring))
    (fun _ _ _ _ => Matrix.isSymm_diagonal _)
    (by
      refine ⟨d, hd, fun _ _ _ _ ξ => ?_⟩
      simp [A, Matrix.diagonal_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq]
      nlinarith)
    (by
      refine ⟨d, fun _ _ _ _ i j => ?_⟩
      by_cases hij : i = j
      · subst j
        simp [A, abs_of_pos hd]
      · simp [A, hd.le, hij])
    ⟨0, by simp⟩ ⟨0, by simp⟩
    (fun t ht y _ => by
      have hx := (h.2.2.2 t ht.1 y).1
      have hlap : Δ (u t) y = a t * Δ (I t) y := laplacian_smul (a t) hx
      have htrace := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (u t)
        (EuclideanSpace.basisFun (Fin 2) ℝ)) y
      simp only [EuclideanSpace.basisFun_apply, Fin.sum_univ_two] at htrace
      simp [A, Matrix.diagonal_apply, Fin.sum_univ_two, q]
      obtain ⟨hs, _, hi, _⟩ := hC t ht.1.le ht.2 y
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos (α * t)).le)
        (mul_nonneg (mul_nonneg hβ hs) hi), congrArg (fun z : ℝ => d * z) (hlap.symm.trans htrace)])
    (mem_univ x) ⟨hT, le_rfl⟩ (by
      intro p hp
      change a p.1 * I p.1 p.2 ≤ u T x
      rw [hu0]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le)
        (hC p.1 hp.1.1 hp.1.2 p.2).2.2.1)
    (Or.inl (by simp))
  apply hseed
  funext y
  have hcd := (continuousOn_time_slice h.2.1 y 0 le_rfl).mono Ioi_subset_Ici_self
  apply tendsto_nhds_unique hcd
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hT)] with s hs hsT
  have he := htconst s ⟨hs, hsT⟩ y (mem_univ _)
  rw [hu0] at he
  exact ((mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (exp_ne_zero _))).symm

private theorem cumulative_pos {d α β : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hβ : 0 ≤ β) (hseed : I 0 ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < cumulativeInfection I t x := by
  obtain ⟨C, hC⟩ := h.2.2.1 t ht
  apply intervalIntegral.integral_pos ht
    ((continuousOn_time_slice h.2.1 x).mono Icc_subset_Ici_self)
  · exact fun s hs => (hC s hs.1.le hs.2 x).2.2.1
  · refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact h.infection_pos hd hβ hseed (by positivity) x

private theorem cumulative_pair_deriv {d α β : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) {g : Plane → ℝ} (hg : Continuous g)
    (hk : HasCompactSupport g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, cumulativeInfection I s x * g x) (∫ x, I t x * g x) t := by
  have hJ : ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 (t + 1) := Ioo_mem_nhds ht (by linarith)
  obtain ⟨C, hC⟩ := h.2.2.1 (t + 1) (by linarith)
  have hv := continuous_cumulative h.2.1
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => cumulativeInfection I s x * g x) (F' := fun s x => I s x * g x)
    hJ (hJ.mono fun s hs => ((space_slice hv hs.1.le).mul hg).aestronglyMeasurable)
    (((space_slice hv ht.le).mul hg).integrable_of_hasCompactSupport hk.mul_left)
    (((space_slice h.2.1 ht.le).mul hg).aestronglyMeasurable)
    (ae_of_all _ fun x s hs => by
      have hi := hC s hs.1.le hs.2.le x
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hi.2.2.1] using
        mul_le_mul_of_nonneg_right hi.2.2.2 (abs_nonneg (g x)))
    ((hg.integrable_of_hasCompactSupport hk).abs.const_mul C)
    (ae_of_all _ fun x s hs => (h.hasDerivAt_cumulativeInfection hs.1 x).mul_const (g x))).2

private theorem tendsto_cumulative_pairing {d α β : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) {A : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x, cumulativeInfection I t x ∈ Icc 0 A)
    {w : Plane → ℝ} (hw : ∀ x, Tendsto (fun t => cumulativeInfection I t x) atTop (𝓝 (w x)))
    {p : ℝ → ℝ} (hp : Continuous p) {g : Plane → ℝ} (hg : Continuous g)
    (hk : HasCompactSupport g) :
    Tendsto (fun t => ∫ x, p (cumulativeInfection I t x) * g x) atTop
      (𝓝 (∫ x, p (w x) * g x)) := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := A)).bddAbove_image hp.abs.continuousOn
  have hv := continuous_cumulative h.2.1
  apply tendsto_integral_filter_of_dominated_convergence (fun x => D * |g x|)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ((hp.comp (space_slice hv ht)).mul hg).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hD ⟨_, hb t ht x, rfl⟩) (abs_nonneg _)
  · exact (hg.integrable_of_hasCompactSupport hk).abs.const_mul _
  · exact ae_of_all _ fun x => (hp.continuousAt.tendsto.comp (hw x)).mul_const (g x)

/-- The pointwise limit satisfies the stationary equation against compactly supported tests. -/
private theorem IsSpatialSolution.weak_limit {d α β S₀ : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hα : 0 < α) (hS : 0 < S₀)
    (hinit : ∀ x, S 0 x = S₀) {M : ℝ} (hM : ∀ x, I 0 x ≤ M)
    {w : Plane → ℝ} (hw : ∀ x, Tendsto (fun t => cumulativeInfection I t x) atTop (𝓝 (w x)))
    (φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤) :
    -d * (∫ x, w x * Δ (φ : Plane → ℝ) x) =
      ∫ x, (S₀ * (1 - exp (-β * w x)) - α * w x + I 0 x) * φ x := by
  let v := cumulativeInfection I
  let f := fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z
  let g : Plane → ℝ := Δ (φ : Plane → ℝ)
  let W := fun t => ∫ x, v t x * φ x
  let J := fun t => ∫ x, I t x * φ x
  have hφ : ContDiff ℝ 2 (φ : Plane → ℝ) := φ.contDiff.of_le (by simp)
  have hg : Continuous g := continuous_lap hφ
  have hgk : HasCompactSupport g := compact_lap hφ φ.hasCompactSupport
  have hb (t : ℝ) (ht : 0 ≤ t) (x : Plane) : v t x ∈ Icc 0 ((S₀ + M) / α) := by
    obtain ⟨C, hC⟩ := h.2.2.1 (t + 1) (by linarith)
    exact ⟨intervalIntegral.integral_nonneg ht
      (fun s hs => (hC s hs.1 (by linarith [hs.2]) x).2.2.1),
      h.cumulative_le hd hα hS hinit hM ht x⟩
  have hW := tendsto_cumulative_pairing h hb hw continuous_id φ.continuous φ.hasCompactSupport
  change Tendsto W atTop (𝓝 (∫ x, w x * φ x)) at hW
  have hΔ := tendsto_cumulative_pairing h hb hw continuous_id hg hgk
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hsrc := tendsto_cumulative_pairing h hb hw hf φ.continuous φ.hasCompactSupport
  let m := fun n : ℕ => (n : ℝ) + 1
  have hm : Tendsto m atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hm' : Tendsto (fun n => m n + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 hm
  have hmpos (n : ℕ) : 0 < m n := by dsimp [m]; positivity
  have has (n : ℕ) : ∃ t ∈ Ioo (m n) (m n + 1), J t = W (m n + 1) - W (m n) := by
    obtain ⟨s, hs, hv'⟩ := exists_hasDerivAt_eq_slope W J (by linarith : m n < m n + 1)
      (fun t ht => (cumulative_pair_deriv h φ.continuous φ.hasCompactSupport
        ((hmpos n).trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => cumulative_pair_deriv h φ.continuous φ.hasCompactSupport ((hmpos n).trans ht.1))
    exact ⟨s, hs, by simpa only [add_sub_cancel_left, div_one] using hv'⟩
  choose t ht hJ using has
  have htlim := tendsto_atTop_mono (fun n => (ht n).1.le) hm
  have hJlim : Tendsto (fun n => J (t n)) atTop (𝓝 0) := by
    simp_rw [hJ]
    simpa only [Function.comp_apply, sub_self] using (hW.comp hm').sub (hW.comp hm)
  have hmeas : Measurable w := measurable_of_tendsto_metrizable
    (f := fun n : ℕ => v (m n)) (fun n => (space_slice (continuous_cumulative h.2.1)
      (hmpos n).le).measurable) (tendsto_pi_nhds.mpr (fun x => (hw x).comp hm))
  have hi₀ : Integrable (fun x => I 0 x * φ x) :=
    ((space_slice h.2.1 le_rfl).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have heq (n : ℕ) : J (t n) - d * (∫ x, v (t n) x * g x) =
      (∫ x, f (v (t n) x) * φ x) + ∫ x, I 0 x * φ x := by
    have hp := (hmpos n).trans (ht n).1
    have hh := h.weak_reduction hd hinit hp φ
    have hi : Integrable (fun x => f (v (t n) x) * φ x) :=
      ((hf.comp (space_slice (continuous_cumulative h.2.1) hp.le)).mul
        φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    change J (t n) - d * (∫ x, v (t n) x * g x) = ∫ x, (f (v (t n) x) + I 0 x) * φ x at hh
    simpa only [add_mul, integral_add hi hi₀] using hh
  have hstat := tendsto_nhds_unique ((hJlim.sub ((hΔ.comp htlim).const_mul d)).congr heq)
    ((hsrc.comp htlim).add_const (∫ x, I 0 x * φ x))
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := (S₀ + M) / α)).bddAbove_image hf.abs.continuousOn
  have hwi (x : Plane) : w x ∈ Icc 0 ((S₀ + M) / α) := isClosed_Icc.mem_of_tendsto (hw x)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hb t ht x)
  have hiw : Integrable (fun x => f (w x) * φ x) :=
    ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs.const_mul D).mono'
      ((hf.measurable.comp hmeas).mul φ.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hD ⟨_, hwi x, rfl⟩) (abs_nonneg _))
  change -d * (∫ x, w x * g x) = ∫ x, (f (w x) + I 0 x) * φ x
  simpa only [add_mul, integral_add hiw hi₀, id_eq, zero_sub, neg_mul] using hstat

private abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤

private structure WeakLap (u g : Plane → ℝ) : Prop where
  cont : Continuous u
  source : Continuous g
  eqn : ∀ φ : Test, (∫ y, u y * Δ (φ : Plane → ℝ) y) = ∫ y, g y * φ y

private theorem WeakLap.of_contDiff {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) : WeakLap u (Δ u) :=
  ⟨hu.continuous, continuous_lap hu, fun φ => integrate_laplacian hu
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport⟩

private theorem int_pair_sub {u w ψ : Plane → ℝ} (hu : Continuous u) (hw : Continuous w)
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∫ x, (u x - w x) * ψ x) = (∫ x, u x * ψ x) - ∫ x, w x * ψ x := by
  simp_rw [sub_mul]
  exact integral_sub ((hu.mul hψ).integrable_of_hasCompactSupport hk.mul_left)
    ((hw.mul hψ).integrable_of_hasCompactSupport hk.mul_left)

private theorem WeakLap.sub {u w g j : Plane → ℝ} (h : WeakLap u g) (k : WeakLap w j) :
    WeakLap (fun x => u x - w x) (fun x => g x - j x) := by
  refine ⟨h.cont.sub k.cont, h.source.sub k.source, fun φ => ?_⟩
  have hφ : ContDiff ℝ 2 (φ : Plane → ℝ) := φ.contDiff.of_le (by simp)
  rw [int_pair_sub h.cont k.cont (continuous_lap hφ) (compact_lap hφ φ.hasCompactSupport),
    int_pair_sub h.source k.source φ.continuous φ.hasCompactSupport, h.eqn φ, k.eqn φ]

private theorem WeakLap.smul {u g : Plane → ℝ} (h : WeakLap u g) (a : ℝ) :
    WeakLap (fun x => a * u x) (fun x => a * g x) := by
  refine ⟨continuous_const.mul h.cont, continuous_const.mul h.source, fun φ => ?_⟩
  simp_rw [mul_assoc, integral_const_mul, h.eqn φ]

private theorem bump_average_le (b : ContDiffBump (0 : Plane)) {u : Plane → ℝ}
    (hu : Continuous u) {z : Plane} {M : ℝ} (hle : ∀ y, dist z y < b.rOut → u y ≤ M) :
    (u ⋆[lsmul ℝ ℝ] b.normed volume) z ≤ M := by
  let k := b.normed volume
  have hki : Integrable (fun y => k (z - y)) := b.integrable_normed.comp_sub_left z
  have hmass : (∫ y, k (z - y)) = 1 := by
    rw [integral_sub_left_eq_self]
    exact b.integral_normed
  rw [convolution_lsmul]
  calc
    _ ≤ ∫ y, M * k (z - y) := by
      have hk : Continuous k := (b.contDiff_normed (μ := volume) (n := 2)).continuous
      have hi : Integrable (fun y => u y * k (z - y)) :=
        (hu.mul (hk.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)).mul_left
      apply integral_mono hi (hki.const_mul M)
      · intro y
        by_cases hy : k (z - y) = 0
        · change u y * k (z - y) ≤ M * k (z - y)
          simp [hy]
        · have hmem : z - y ∈ Function.support k := hy
          rw [show Function.support k = ball 0 b.rOut from b.support_normed_eq,
            mem_ball_zero_iff, ← dist_eq_norm] at hmem
          exact mul_le_mul_of_nonneg_right (hle y hmem) (b.nonneg_normed _)
    _ = M := by rw [integral_const_mul, hmass, mul_one]

private theorem WeakLap.convolve {u g : Plane → ℝ} (h : WeakLap u g)
    (b : ContDiffBump (0 : Plane)) (z : Plane) :
    Δ (u ⋆[lsmul ℝ ℝ] b.normed volume) z = (g ⋆[lsmul ℝ ℝ] b.normed volume) z := by
  let k := b.normed volume
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  let φ : Test := ⟨fun y => k (z - y), hk.comp (contDiff_const.sub contDiff_id),
    b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z), subset_univ _⟩
  rw [convolve_laplacian h.cont (hk.of_le (by simp)) b.hasCompactSupport_normed, convolution_lsmul]
  exact h.eqn φ

private theorem quad_lap (x y : Plane) : Δ (fun z : Plane => ‖z - x‖ ^ 2) y = 4 := by
  let f := fun z : Plane => ‖z‖ ^ 2
  change Δ (fun z => f (z - x)) y = 4
  calc
    _ = Δ f (y - x) := by
      simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub]
    _ = 4 := by norm_num [f, laplacian_norm_sq, Plane, finrank_euclideanSpace]

/-- Mollify on a ball around the maximum. If the weak Laplacian were positive there,
subtracting a small quadratic would still give a subharmonic function, with boundary
values uniformly below the central value as the mollifier radius tends to zero. -/
private theorem WeakLap.nonpos_at_max {u g : Plane → ℝ} (h : WeakLap u g) {x : Plane}
    (hm : IsLocalMax u x) : g x ≤ 0 := by
  by_contra! hx
  let a := g x / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have hn : ∀ᶠ y in 𝓝 x, 4 * a < g y ∧ u y ≤ u x :=
    ((h.source.tendsto x).eventually_const_lt (by dsimp [a]; linarith)).and hm
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp hn
  let R := r / 2
  have hR : 0 < R := half_pos hr
  let q := fun y : Plane => ‖y - x‖ ^ 2
  have hq : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hbound (b : ContDiffBump (0 : Plane)) (hb : b.rOut ≤ R) :
      (b.normed volume ⋆[lsmul ℝ ℝ] u) x ≤ u x - a * R ^ 2 := by
    let U := u ⋆[lsmul ℝ ℝ] b.normed volume
    have hU : ContDiff ℝ 2 U := b.hasCompactSupport_normed.contDiff_convolution_right _
      h.cont.locallyIntegrable (b.contDiff_normed (n := (2 : ℕ∞)))
    let F := fun y => U y - a * q y
    have hF : ContDiff ℝ 2 F := hU.sub (contDiff_const.mul hq)
    have hnear {z y : Plane} (hz : dist z x ≤ R) (hy : dist z y < b.rOut) :
        4 * a < g y ∧ u y ≤ u x := by
      apply hh
      change dist y x < r
      calc
        _ ≤ dist z y + dist z x := by simpa [dist_comm z y] using dist_triangle y z x
        _ < r := by dsimp [R] at hb hz; linarith
    have hΔ (z : Plane) (hz : z ∈ ball x R) : 0 ≤ Δ F z := by
      have hneg := bump_average_le b h.source.neg (z := z) (M := -(4 * a))
        (fun y hy => neg_le_neg (hnear (le_of_lt hz) hy).1.le)
      simp only [convolution_lsmul, Pi.neg_apply, smul_eq_mul, neg_mul, integral_neg] at hneg
      have hbase : Δ U z = (g ⋆[lsmul ℝ ℝ] b.normed volume) z := h.convolve b z
      change 0 ≤ Δ (U - a • q) z
      have hsm : ContDiffAt ℝ 2 (a • q) z := contDiffAt_const.smul hq.contDiffAt
      rw [hU.contDiffAt.laplacian_sub hsm,
        laplacian_smul a hq.contDiffAt, hbase, show Δ q z = 4 from quad_lap x z, convolution_lsmul]
      simp only [smul_eq_mul]
      linarith
    obtain ⟨z, hz, hmz⟩ := exists_mem_frontier_isMaxOn_of_laplacian_nonneg isOpen_ball
      isBounded_ball (nonempty_ball.mpr hR) hF.continuous.continuousOn
      (fun _ _ => hF.contDiffAt) hΔ
    have hsz : dist z x = R := frontier_ball_subset_sphere hz
    have hu := bump_average_le b h.cont (z := z) (M := u x) (fun y hy => (hnear hsz.le hy).2)
    have h := hmz (subset_closure (mem_ball_self hR))
    change U x - a * ‖x - x‖ ^ 2 ≤ U z - a * ‖z - x‖ ^ 2 at h
    rw [← dist_eq_norm, ← dist_eq_norm, dist_self, hsz] at h
    have heq : (b.normed volume ⋆[lsmul ℝ ℝ] u) x = U x := by
      dsimp only [U]
      rw [convolution_lsmul_swap, convolution_lsmul]
      simp [smul_eq_mul, mul_comm]
    rw [heq]
    change U z ≤ u x at hu
    linarith
  let r' := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr' (n : ℕ) : 0 < r' n := by dsimp [r']; positivity
  let B (n : ℕ) : ContDiffBump (0 : Plane) :=
    ⟨r' n / 2, r' n, half_pos (hr' n), half_lt_self (hr' n)⟩
  have hl : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hle := le_of_tendsto
    (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hl h.cont x)
    ((hl.eventually_lt_const hR).mono fun n hn => hbound (B n) hn.le)
  linarith [mul_pos ha (sq_pos_of_pos hR)]

private def Tube (a b R : ℝ) (p : ℝ → Plane) : Set (ℝ × Plane) :=
  {z | z.1 ∈ Icc a b ∧ dist z.2 (p z.1) ≤ R}

private theorem compact_tube (a b R : ℝ) {p : ℝ → Plane} (hp : Continuous p) :
    IsCompact (Tube a b R p) := by
  let F : ℝ × Plane → ℝ × Plane := fun z => (z.1, p z.1 + z.2)
  have hF : Continuous F := continuous_fst.prodMk ((hp.comp continuous_fst).add continuous_snd)
  have he : F '' (Icc a b ×ˢ closedBall (0 : Plane) R) = Tube a b R p := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, he⟩
      cases he
      exact ⟨hs, by simpa [F, dist_eq_norm] using hy⟩
    · rintro ⟨ht, hx⟩
      exact ⟨(t, x - p t), ⟨ht, by simpa [mem_closedBall, dist_eq_norm] using hx⟩,
        by simp [F]⟩
  rw [← he]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hF

private theorem parabolic_comparison {u : ℝ → Plane → ℝ} {a b R L d : ℝ} {p : ℝ → Plane}
    (hp : Continuous p) (hd : 0 ≤ d) (hc : ContinuousOn (Function.uncurry u) (Tube a b R p))
    (hsub : ∀ t x, (t, x) ∈ Tube a b R p → 0 < u t x →
      a < t ∧ dist x (p t) < R ∧ ∃ j g, HasDerivAt (fun s => u s x) j t ∧
        WeakLap (u t) g ∧ j ≤ d * g x + L * u t x) :
    ∀ t x, (t, x) ∈ Tube a b R p → u t x ≤ 0 := by
  intro T X hTX
  by_contra! hpos
  let e := fun s : ℝ => exp (-(L + 1) * s)
  let F := fun z : ℝ × Plane => e z.1 * u z.1 z.2
  have he (s : ℝ) : 0 < e s := exp_pos _
  have hcF : ContinuousOn F (Tube a b R p) :=
    ((continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul hc
  obtain ⟨⟨t, y⟩, hty, hmax⟩ :=
    (compact_tube a b R hp).exists_isMaxOn ⟨_, hTX⟩ hcF
  have htop : 0 < F (t, y) := (mul_pos (he T) hpos).trans_le (hmax hTX)
  have hu : 0 < u t y := pos_of_mul_pos_right htop (he t).le
  obtain ⟨hat, hy, j, g, hj, hg, heqn⟩ := hsub t y hty hu
  have hspace : IsLocalMax (u t) y := by
    filter_upwards [((continuous_id.dist continuous_const).tendsto y).eventually_lt_const hy]
      with x hx
    exact (mul_le_mul_iff_right₀ (he t)).mp (hmax (show (t, x) ∈ Tube a b R p from
      ⟨hty.1, hx.le⟩))
  have hΔ := hg.nonpos_at_max hspace
  let v := fun s => e s * u s y
  have hv : HasDerivAt v (e t * (j - (L + 1) * u t y)) t :=
    (((hasDerivAt_id t).const_mul (-(L + 1))).exp.mul hj).congr_deriv (by dsimp [e]; ring)
  have hv' : 0 ≤ e t * (j - (L + 1) * u t y) := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hv).1
    have hnb : ∀ᶠ s in 𝓝 t, dist y (p s) < R :=
      ((continuous_const.dist hp).tendsto t).eventually_lt_const hy
    filter_upwards [nhdsWithin_le_nhds hnb, nhdsWithin_le_nhds (Ioi_mem_nhds hat),
      self_mem_nhdsWithin] with s hs has hst
    have hle : v s ≤ v t := hmax (show (s, y) ∈ Tube a b R p from
      ⟨⟨has.le, (le_of_lt hst).trans hty.1.2⟩, hs.le⟩)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (le_of_lt hst))
  have := nonneg_of_mul_nonneg_right hv' (he t)
  linarith [mul_nonpos_of_nonneg_of_nonpos hd hΔ]

/-- The comparison function on a moving disk. The polynomial vanishes on the boundary
when `a = R⁻²`. The exponential factor cancels the first derivatives due to translation. -/
private noncomputable def cap (a : ℝ) (k z : Plane) : ℝ :=
  exp (inner ℝ k z) * (1 - a * ‖z‖ ^ 2) ^ 2

private noncomputable def capSlope (a : ℝ) (k z e : Plane) : ℝ :=
  let B := 1 - a * ‖z‖ ^ 2
  exp (inner ℝ k z) * (inner ℝ k e * B ^ 2 - 4 * a * inner ℝ z e * B)

private theorem cap_diff (a : ℝ) (k : Plane) : ContDiff ℝ 2 (cap a k) := by
  unfold cap
  exact (contDiff_const.inner ℝ contDiff_id).exp.mul
    ((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).pow 2)

private theorem cap_path {z : ℝ → Plane} {t : ℝ} {e : Plane} (hz : HasDerivAt z e t)
    (a : ℝ) (k : Plane) :
    HasDerivAt (fun s => cap a k (z s)) (capSlope a k (z t) e) t := by
  have he := ((hasDerivAt_const t k).inner ℝ hz).exp
  have hq := (hz.inner ℝ hz).const_mul a
  have h := he.mul ((hq.const_sub 1).pow 2)
  simp only [real_inner_self_eq_norm_sq, inner_zero_left, add_zero, real_inner_comm (z t) e] at h
  exact h.congr_deriv (by dsimp [capSlope]; ring)

private theorem cap_second (a : ℝ) (k z e : Plane) :
    iteratedFDeriv ℝ 2 (cap a k) z ![e, e] =
      let B := 1 - a * ‖z‖ ^ 2
      exp (inner ℝ k z) * ((inner ℝ k e) ^ 2 * B ^ 2 -
        8 * a * inner ℝ k e * inner ℝ z e * B +
        8 * a ^ 2 * (inner ℝ z e) ^ 2 - 4 * a * ‖e‖ ^ 2 * B) := by
  rw [iteratedFDeriv_two_apply_eq_deriv_deriv (cap_diff a k).contDiffAt e]
  let Z := fun t : ℝ => z + t • e
  have hZ (t : ℝ) : HasDerivAt Z e t := by
    simpa [Z] using ((hasDerivAt_id t).smul_const e).const_add z
  have hfun : deriv (fun t => cap a k (Z t)) = fun t => capSlope a k (Z t) e :=
    funext fun t => (cap_path (hZ t) a k).deriv
  change deriv (deriv (fun t => cap a k (Z t))) 0 = _
  rw [hfun]
  have he := ((hasDerivAt_const (0 : ℝ) k).inner ℝ (hZ 0)).exp
  have hB := (((hZ 0).inner ℝ (hZ 0)).const_mul a).const_sub 1
  have hI := ((hZ 0).inner ℝ (hasDerivAt_const (0 : ℝ) e)).const_mul (4 * a)
  have hh := he.mul (((hB.pow 2).const_mul (inner ℝ k e)).sub (hI.mul hB))
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, inner_zero_left, inner_zero_right,
    zero_add, add_zero, real_inner_self_eq_norm_sq,
    show Z 0 = z by simp [Z], real_inner_comm z e] at hh
  exact (hh.congr_deriv (by ring)).deriv

private theorem cap_laplacian (a : ℝ) (k z : Plane) :
    Δ (cap a k) z =
      let B := 1 - a * ‖z‖ ^ 2
      exp (inner ℝ k z) * (‖k‖ ^ 2 * B ^ 2 - 8 * a * inner ℝ k z * B +
        8 * a ^ 2 * ‖z‖ ^ 2 - 8 * a * B) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (cap a k) e) z]
  simp only [cap_second, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hsum (v w : Plane) :
      ∑ i, inner ℝ v (e i) * inner ℝ w (e i) = inner ℝ v w := by
    conv_lhs => arg 2; ext i; rw [real_inner_comm (e i) w]
    exact e.sum_inner_mul_inner v w
  simp only [sq (inner ℝ k _), sq (inner ℝ z _), ← Finset.sum_mul, ← Finset.mul_sum,
    show ∀ i, 8 * a * inner ℝ k (e i) * inner ℝ z (e i) =
      (8 * a) * (inner ℝ k (e i) * inner ℝ z (e i)) from fun i => mul_assoc ..,
    hsum, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private theorem cap_subsolution {d a r : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (k z : Plane)
    (hr : d * ‖k‖ ^ 2 + 8 * d * a ≤ r) :
    capSlope a k z ((2 * d) • k) ≤ d * Δ (cap a k) z + r * cap a k z := by
  rw [cap_laplacian]
  simp only [capSlope, cap, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm k z]
  have hnon := mul_nonneg (exp_pos (inner ℝ k z)).le (sq_nonneg (1 - a * ‖z‖ ^ 2))
  have err := mul_nonneg (mul_nonneg hd.le ha) (sq_nonneg (a * ‖z‖ ^ 2))
  nlinarith only [mul_le_mul_of_nonneg_right hr hnon,
    mul_nonneg (exp_pos (inner ℝ k z)).le err]

private noncomputable def reaction (α β S₀ : ℝ) : ℝ → ℝ :=
  fun z => S₀ * (1 - exp (-β * z)) - α * z

private structure Super (d : ℝ) (f : ℝ → ℝ) (v : ℝ → Plane → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ)
  pos : ∀ t, 0 < t → ∀ x, 0 < v t x
  evolution : ∀ t, 0 < t → ∃ g, WeakLap (v t) g ∧ ∀ x, ∃ j,
    HasDerivAt (fun s => v s x) j t ∧ d * g x + f (v t x) ≤ j

private theorem cumulative_lap {d α β S₀ : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hs : ∀ x, S 0 x = S₀)
    {t : ℝ} (ht : 0 < t) :
    let v := cumulativeInfection I
    let f := reaction α β S₀
    WeakLap (v t) (fun x => (I t x - (f (v t x) + I 0 x)) / d) := by
  let v := cumulativeInfection I
  let f := reaction α β S₀
  have hv := space_slice (continuous_cumulative h.2.1) ht.le
  have hI := space_slice h.2.1 ht.le
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    (reaction_hasDerivAt α β S₀ z).continuousAt
  have hsrc := (hf.comp hv).add (space_slice h.2.1 le_rfl)
  refine ⟨hv, (hI.sub hsrc).div_const d, fun φ => ?_⟩
  have he := h.weak_reduction hd hs ht φ
  change (∫ x, I t x * φ x) - d * (∫ x, v t x * Δ (φ : Plane → ℝ) x) =
    ∫ x, (f (v t x) + I 0 x) * φ x at he
  simp_rw [div_mul_eq_mul_div, integral_div]
  apply (eq_div_iff hd.ne').mpr
  have hsub := int_pair_sub hI hsrc φ.continuous φ.hasCompactSupport
  change (∫ x, v t x * Δ (φ : Plane → ℝ) x) * d =
    ∫ x, (I t x - (f (v t x) + I 0 x)) * φ x
  change (∫ x, (I t x - (f (v t x) + I 0 x)) * φ x) = _ at hsub
  rw [hsub]
  change (∫ x, v t x * Δ (φ : Plane → ℝ) x) * d = (∫ x, I t x * φ x) -
    ∫ x, (f (v t x) + I 0 x) * φ x
  linarith

private theorem cumulative_super {d α β S₀ : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hβ : 0 < β)
    (hs : ∀ x, S 0 x = S₀) (hi : I 0 ≠ 0) :
    Super d (reaction α β S₀) (cumulativeInfection I) := by
  refine ⟨continuous_cumulative h.2.1, fun _ ht => cumulative_pos h hd hβ.le hi ht, fun t ht => ?_⟩
  refine ⟨_, cumulative_lap h hd hs ht, fun x => ⟨_, h.hasDerivAt_cumulativeInfection ht x, ?_⟩⟩
  have hi₀ := (h.2.2.1 1 one_pos).choose_spec 0 le_rfl zero_le_one x
  field_simp
  linarith [hi₀.2.2.1]

private theorem stationary_lap {d : ℝ} {f : ℝ → ℝ} {g u : Plane → ℝ}
    (h : IsStationary d f g u) (hd : 0 < d) (hf : Continuous f) (hg : Continuous g) :
    WeakLap u (fun x => -(f (u x) + g x) / d) := by
  refine ⟨h.1, ((hf.comp h.1).add hg).neg.div_const d, fun φ => ?_⟩
  simp_rw [div_mul_eq_mul_div, integral_div, neg_mul, integral_neg]
  exact (eq_div_iff hd.ne').mpr (by linarith [h.2.2.2 φ])

private theorem stationary_super {d : ℝ} {f : ℝ → ℝ} {g u : Plane → ℝ}
    (h : IsStationary d f g u) (hd : 0 < d) (hf : Continuous f) (hg : Continuous g)
    (hg₀ : ∀ x, 0 ≤ g x) : Super d f (fun _ => u) := by
  refine ⟨(h.1.comp continuous_snd).continuousOn, fun _ _ => h.2.1,
    fun _ _ => ⟨_, stationary_lap h hd hf hg, fun x => ⟨0, hasDerivAt_const _ _, ?_⟩⟩⟩
  field_simp
  linarith [hg₀ x]

private theorem cap_le {R : ℝ} (hR : 0 < R) {k z : Plane} (hz : ‖z‖ ≤ R) :
    cap (R ^ 2)⁻¹ k z ≤ exp (‖k‖ * R) := by
  have hq : (R ^ 2)⁻¹ * ‖z‖ ^ 2 ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one (sq_pos_of_pos hR)]
    exact sq_le_sq' (by linarith [norm_nonneg z]) hz
  have hnn : 0 ≤ (R ^ 2)⁻¹ * ‖z‖ ^ 2 := by positivity
  have he := (real_inner_le_norm k z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg k))
  exact (mul_le_of_le_one_right (exp_pos _).le (by
    nlinarith [mul_nonneg hnn (sub_nonneg.mpr hq)])).trans (exp_le_exp.mpr he)

private theorem cap_propagates {d : ℝ} {f : ℝ → ℝ} {v : ℝ → Plane → ℝ} (h : Super d f v)
    (hd : 0 < d) {start stop R A γ r level : ℝ} (hs : 0 < start) (ht : start ≤ stop)
    (hR : 0 < R) (hA : 0 < A) (hγ : 0 ≤ γ) (k x₀ : Plane)
    (hr : d * ‖k‖ ^ 2 + 8 * d * (R ^ 2)⁻¹ + γ ≤ r)
    (hf : ∀ y ∈ Icc 0 level, r * y ≤ f y)
    (hsize : A * exp (γ * (stop - start)) * exp (‖k‖ * R) ≤ level)
    (hinit : ∀ y, dist y x₀ ≤ R → A * cap (R ^ 2)⁻¹ k (y - x₀) ≤ v start y) :
    A * exp (γ * (stop - start)) ≤ v stop (x₀ + (stop - start) • ((-(2 * d)) • k)) := by
  let p := fun t : ℝ => x₀ + (t - start) • ((-(2 * d)) • k)
  let a := (R ^ 2)⁻¹
  let B := fun t : ℝ => A * exp (γ * (t - start))
  let U := fun t x => B t * cap a k (x - p t)
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hU : Continuous (Function.uncurry U) := by
    exact (continuous_const.mul (continuous_exp.comp (continuous_const.mul
      (continuous_fst.sub continuous_const)))).mul ((cap_diff a k).continuous.comp
        (continuous_snd.sub (hp.comp continuous_fst)))
  have hb (t : ℝ) : 0 < B t := mul_pos hA (exp_pos _)
  have hgoal := parabolic_comparison (p := p) (L := r) (d := d)
    (u := fun t x => U t x - v t x) hp hd.le
    (hU.continuousOn.sub (h.cont.mono (fun z (hz : z ∈ Tube start stop R p) =>
      ⟨hs.le.trans hz.1.1, trivial⟩))) (by
      intro t x htx hpos
      obtain ⟨⟨hst, hte⟩, hx⟩ := htx
      change 0 < U t x - v t x at hpos
      have hvt := h.pos t (hs.trans_le hst) x
      have ht' : start < t := by
        apply lt_of_le_of_ne hst
        rintro rfl
        have H := hinit x (by simpa [p] using hx)
        exact (not_lt_of_ge H) (by simpa [U, B, p, a] using sub_pos.mp hpos)
      have hx' : dist x (p t) < R := by
        apply lt_of_le_of_ne hx
        intro he
        have hz : ‖x - p t‖ = R := by simpa [dist_eq_norm] using he
        have hzero : U t x = 0 := by simp [U, cap, a, hz, hR.ne']
        linarith
      obtain ⟨g, hg, hj⟩ := h.evolution t (hs.trans_le hst)
      obtain ⟨j, hj, hineq⟩ := hj x
      let z := x - p t
      have hpath : HasDerivAt (fun s => x - p s) ((2 * d) • k) t := by
        have H := ((((hasDerivAt_id t).sub_const start).smul_const ((-(2 * d)) • k)).const_add x₀
          ).const_sub x
        simpa [p, neg_smul] using H
      have hBt := ((((hasDerivAt_id t).sub_const start).const_mul γ).exp.const_mul A)
      have hu' := (hBt.mul (cap_path hpath a k)).sub hj
      have hl := (WeakLap.of_contDiff ((cap_diff a k).comp (contDiff_id.sub
        (contDiff_const (c := p t))))).smul (B t)
      refine ⟨ht', hx', _, _, hu', hl.sub hg, ?_⟩
      have hcap := cap_subsolution hd (show 0 ≤ a by dsimp [a]; positivity) k z
        (r := r - γ) (by linarith)
      have hΔ : Δ (fun x => cap a k (x - p t)) x = Δ (cap a k) z := by
        simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub, z]
      have hBnd : U t x ≤ level := by
        have hn : ‖z‖ ≤ R := by simpa [z, dist_eq_norm] using hx
        have hB : B t ≤ A * exp (γ * (stop - start)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (sub_le_sub_right hte _) hγ)) hA.le
        have hcap₀ : 0 ≤ cap a k z := mul_nonneg (exp_pos _).le (sq_nonneg _)
        exact (mul_le_mul hB (cap_le hR hn) hcap₀ (by positivity)).trans hsize
      have hf' := hf (v t x) ⟨hvt.le, (le_of_lt (sub_pos.mp hpos)).trans hBnd⟩
      change _ ≤ d * (B t * Δ (fun y => cap a k (y - p t)) x - g x) +
        r * (U t x - v t x)
      rw [hΔ]
      dsimp only [id_eq, U, B]
      change _ ≤ d * (B t * Δ (cap a k) z - g x) + r * (B t * cap a k z - v t x)
      have H := mul_le_mul_of_nonneg_left hcap (hb t).le
      dsimp [B, z] at H ⊢
      nlinarith)
  have he := hgoal stop (p stop) ⟨⟨ht, le_rfl⟩, by simpa using hR.le⟩
  change B stop ≤ v stop (p stop)
  simpa [U, cap, sub_nonpos] using he

private def ConeAbove (v : ℝ → Plane → ℝ) (s level : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ s * t → level ≤ v t x

private theorem exists_radius {d m : ℝ} (hd : 0 < d) (hm : 0 < m) :
    ∃ R : ℝ, 0 < R ∧ 8 * d * (R ^ 2)⁻¹ = m := by
  refine ⟨sqrt (8 * d / m), sqrt_pos.mpr (by positivity), ?_⟩
  rw [sq_sqrt (by positivity)]
  field_simp

private theorem seed_cone {d r s s' level : ℝ} {f : ℝ → ℝ} {v : ℝ → Plane → ℝ}
    (h : Super d f v) (hd : 0 < d) (hs : 0 < s) (hss : s < s') (hl : 0 < level)
    (hr : d * (s' / (2 * d)) ^ 2 < r) (hf : ∀ y ∈ Icc 0 level, r * y ≤ f y) :
    ∃ A : ℝ, 0 < A ∧ ConeAbove v s A := by
  let K := s' / (2 * d)
  have hK : 0 < K := div_pos (hs.trans hss) (by positivity)
  obtain ⟨R, hR, hrad⟩ := exists_radius hd (sub_pos.mpr hr)
  obtain ⟨x₀, _, hm⟩ := (isCompact_closedBall (0 : Plane) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR.le⟩ (space_slice h.cont zero_le_one).continuousOn
  let A := min level (v 1 x₀) / exp (K * R)
  have hA : 0 < A := div_pos (lt_min hl (h.pos 1 one_pos x₀)) (exp_pos _)
  have heq : A * exp (K * R) = min level (v 1 x₀) := div_mul_cancel₀ _ (exp_ne_zero _)
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop (s' / (s' - s)), eventually_gt_atTop (1 : ℝ)] with t hT ht
  intro x hx
  have htime : s * t ≤ s' * (t - 1) := by
    have := (div_le_iff₀ (sub_pos.mpr hss)).mp hT
    linarith
  let k := (-1 / ((t - 1) * (2 * d))) • x
  have hden : 0 < (t - 1) * (2 * d) := by positivity
  have hd₂ : 0 < 2 * d := by positivity
  have hk : ‖k‖ ≤ K := by
    rw [show ‖k‖ = ‖x‖ / ((t - 1) * (2 * d)) by
      simp only [k, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos hden]
      ring]
    rw [div_le_iff₀ hden]
    have hK' : K * (2 * d) = s' := div_mul_cancel₀ _ hd₂.ne'
    nlinarith [hx.trans htime, congrArg (fun a : ℝ => a * (t - 1)) hK']
  have hex := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hR.le)
  have hb : A * exp (‖k‖ * R) ≤ min level (v 1 x₀) := heq ▸ mul_le_mul_of_nonneg_left hex hA.le
  have hmove := cap_propagates h hd (start := 1) (stop := t) one_pos ht.le hR hA
    (γ := 0) le_rfl k 0 (r := r) (by
      nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg k]) hk) hd.le])
    hf (by simpa using hb.trans (min_le_left _ _)) (fun y hy => by
      have hy' : ‖y‖ ≤ R := by simpa [dist_zero_right] using hy
      have hcap := mul_le_mul_of_nonneg_left (cap_le (k := k) hR hy') hA.le
      simpa using hcap.trans ((hb.trans (min_le_right _ _)).trans (hm hy)))
  have hxid : (t - 1) • ((-(2 * d)) • k) = x := by
    simp only [k, smul_smul]
    rw [show (t - 1) * (-(2 * d) * (-1 / ((t - 1) * (2 * d)))) = 1 by field_simp]
    exact one_smul ℝ x
  simpa only [zero_mul, exp_zero, mul_one, zero_add, hxid] using hmove

private theorem raise_cone {d s s' A level r : ℝ} {f : ℝ → ℝ} {v : ℝ → Plane → ℝ}
    (h : Super d f v) (hd : 0 < d) (hss : s < s') (hA : 0 < A)
    (hseed : ConeAbove v s' A) (hl : 0 < level) (hr : 0 < r)
    (hf : ∀ y ∈ Icc 0 level, r * y ≤ f y) : ConeAbove v s level := by
  let γ := r / 2
  have hγ : 0 < γ := half_pos hr
  obtain ⟨R, hR, hrad⟩ := exists_radius hd hγ
  let B := min A level
  have hB : 0 < B := lt_min hA hl
  let L := log (level / B) / γ
  have hlog : 0 ≤ log (level / B) := log_nonneg ((one_le_div hB).mpr (min_le_right _ _))
  have hL : 0 ≤ L := div_nonneg hlog hγ.le
  have hlv : B * exp (γ * L) = level := by
    dsimp only [L]
    rw [show γ * (log (level / B) / γ) = log (level / B) by field_simp, exp_log (div_pos hl hB)]
    field_simp
  obtain ⟨T, hT⟩ := eventually_atTop.mp hseed
  filter_upwards [eventually_ge_atTop (T + L), eventually_gt_atTop L,
    eventually_ge_atTop ((R + s' * L) / (s' - s))] with t ht ht' hcone
  intro x hx
  let start := t - L
  have heq : t - start = L := by dsimp [start]; ring
  have hgeo (y : Plane) (hy : dist y x ≤ R) : ‖y‖ ≤ s' * start := by
    have := (div_le_iff₀ (sub_pos.mpr hss)).mp hcone
    have htri : ‖y‖ ≤ dist y x + ‖x‖ := by simpa using dist_triangle y x 0
    dsimp [start]
    linarith
  have hmove := cap_propagates h hd (start := start) (stop := t) (sub_pos.mpr ht')
    (sub_le_self _ hL) hR hB hγ.le (0 : Plane) x (r := r) (by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      rw [hrad]
      dsimp only [γ]
      linarith) hf (by simp [heq, hlv]) (fun y hy => by
        have hle : cap (R ^ 2)⁻¹ 0 (y - x) ≤ 1 := by
          have hn : ‖y - x‖ ≤ R := hy
          simpa using cap_le (k := (0 : Plane)) hR hn
        exact (mul_le_of_le_one_right hB.le hle).trans
          ((min_le_left _ _).trans (hT start (by dsimp [start]; linarith) y (hgeo y hy))))
  simpa [heq, hlv] using hmove

private def ContractiveAbove (f : ℝ → ℝ) (level μ : ℝ) : Prop :=
  ∀ x y, level ≤ x → x ≤ y → f y - f x ≤ -μ * (y - x)

private theorem reaction_levels {α β S₀ star : ℝ} (hβ : 0 < β) (hS : 0 < S₀)
    (hs : 0 < star) (hz : reaction α β S₀ star = 0) :
    let f := reaction α β S₀
    ∃ level μ r : ℝ, 0 < level ∧ level < star ∧ 0 < μ ∧ 0 < r ∧
      ContractiveAbove f level μ ∧ ∀ y ∈ Icc 0 level, r * y ≤ f y := by
  let f := reaction α β S₀
  let D := fun z : ℝ => S₀ * β * exp (-β * z) - α
  have hD (z : ℝ) : HasDerivAt f (D z) z := reaction_hasDerivAt ..
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hf₀ : f 0 = 0 := by simp [f, reaction]
  have hanti : StrictAnti D := fun x y hxy => sub_lt_sub_right
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hβ)))
      (mul_pos hS hβ)) _
  obtain ⟨z, hzI, hDz⟩ := exists_hasDerivAt_eq_slope f D hs hc.continuousOn (fun x _ => hD x)
  change f star = 0 at hz
  rw [hz, hf₀] at hDz
  have hz' : D z = 0 := by simpa using hDz
  obtain ⟨l, hzl, hls⟩ := exists_between hzI.2
  have hl := hzI.1.trans hzl
  have hDl : D l < 0 := (hanti hzl).trans_eq hz'
  obtain ⟨m, hm, hDm⟩ := exists_hasDerivAt_eq_slope f D hls hc.continuousOn (fun x _ => hD x)
  have hfl : 0 < f l := by
    have hneg := (hanti hm.1).trans hDl
    have h := (eq_div_iff (sub_ne_zero.mpr hls.ne')).mp hDm
    linarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr hls)]
  refine ⟨l, -(D l), f l / l, hl, hls, neg_pos.mpr hDl, div_pos hfl hl, ?_, ?_⟩
  · intro x y hx hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    obtain ⟨m', hm', hDm'⟩ := exists_hasDerivAt_eq_slope f D hxy hc.continuousOn (fun x _ => hD x)
    have heq := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hDm'
    change f y - f x ≤ - -D l * (y - x)
    rw [neg_neg, ← heq]
    exact mul_le_mul_of_nonneg_right (hanti.antitone (hx.trans hm'.1.le)) (sub_nonneg.mpr hxy.le)
  · intro y hy
    let θ := y / l
    have hθ : 0 ≤ θ := div_nonneg hy.1 hl.le
    have hθ' : θ ≤ 1 := (div_le_one hl).mpr hy.2
    have hconc : ConcaveOn ℝ univ f := reaction_concave α hβ hS
    have he := hconc.2 (mem_univ l) (mem_univ 0) hθ (sub_nonneg.mpr hθ') (by ring : θ + (1 - θ) = 1)
    simp only [smul_eq_mul, hf₀, mul_zero, add_zero] at he
    dsimp only [θ] at he
    rw [div_mul_cancel₀ _ hl.ne'] at he
    linarith only [show f l / l * y = y / l * f l by ring, he]

private theorem reaction_small_level {α β S₀ r : ℝ} (hr : r < S₀ * β - α) :
    ∃ l : ℝ, 0 < l ∧ ∀ y ∈ Icc 0 l, r * y ≤ reaction α β S₀ y := by
  let f := reaction α β S₀
  let D := fun z : ℝ => S₀ * β * exp (-β * z) - α
  have hD (z : ℝ) : HasDerivAt f (D z) z := reaction_hasDerivAt ..
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hcD : Continuous D := by dsimp [D]; fun_prop
  have hn := (hcD.tendsto 0).eventually_const_lt (show r < D 0 by simpa [D] using hr)
  obtain ⟨l, hl, hnear⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨l, hl, fun y hy => ?_⟩
  rcases hy.1.eq_or_lt with hzero | hpos
  · simp [← hzero, reaction]
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f D hpos hc.continuousOn (fun x _ => hD x)
  have hDz : r < D z := hnear (by simpa [abs_of_pos hz.1] using hz.2.trans_le hy.2)
  have h := (eq_div_iff (by linarith : y - 0 ≠ 0)).mp he
  have hf₀ : f 0 = 0 := by simp [f, reaction]
  change r * y ≤ f y
  linarith [mul_le_mul_of_nonneg_right hDz.le hpos.le]

private theorem cone_above_level {d α β S₀ s level r : ℝ} {v : ℝ → Plane → ℝ}
    (h : Super d (reaction α β S₀) v) (hd : 0 < d) (hg : 0 < S₀ * β - α)
    (hs : 0 < s) (hsc : s < 2 * sqrt (d * (S₀ * β - α))) (hl : 0 < level)
    (hr : 0 < r) (hf : ∀ y ∈ Icc 0 level, r * y ≤ reaction α β S₀ y) :
    ConeAbove v s level := by
  obtain ⟨s₁, hs₁, hs₁c⟩ := exists_between hsc
  obtain ⟨s₂, hs₂, hs₂c⟩ := exists_between hs₁c
  have hgap : d * (s₂ / (2 * d)) ^ 2 < S₀ * β - α := by
    have hsq := sq_lt_sq' (by linarith [sqrt_nonneg (d * (S₀ * β - α))]) hs₂c
    rw [mul_pow, sq_sqrt (mul_pos hd hg).le] at hsq
    field_simp
    nlinarith [mul_pos hd (by nlinarith : 0 < 4 * (d * (S₀ * β - α)) - s₂ ^ 2)]
  obtain ⟨r', hlow, hhigh⟩ := exists_between hgap
  obtain ⟨l, hl', hf'⟩ := reaction_small_level hhigh
  obtain ⟨A, hA, hseed⟩ := seed_cone h hd (hs.trans hs₁) hs₂ hl' hlow hf'
  exact raise_cone h hd hs₁ hA hseed hl hr hf

/-- A positive absorption rate makes the central value small on a sufficiently large cylinder.
The comparison function decreases linearly in time and is quadratic in the distance from
the center, so it dominates the prescribed bound on the parabolic boundary. -/
private theorem local_decay {d μ M δ : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hM : 0 < M)
    (hδ : 0 < δ) : ∃ R L : ℝ, 0 < R ∧ 0 < L ∧ ∀ (a : ℝ) (X : Plane) (u : ℝ → Plane → ℝ),
    let K := Tube a (a + L) R (fun _ => X)
    ContinuousOn (Function.uncurry u) K →
    (∀ t x, (t, x) ∈ K → u t x ≤ M) →
    (∀ t x, (t, x) ∈ K → a < t → 0 < u t x → ∃ j g,
      HasDerivAt (fun s => u s x) j t ∧ WeakLap (u t) g ∧ j ≤ d * g x - μ * u t x) →
    u (a + L) X ≤ δ := by
  let L := 2 * M / (μ * δ)
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨R, hR, hrad⟩ := exists_radius hd (div_pos (mul_pos hμ hδ) hM)
  let b := M * (R ^ 2)⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbr : b * R ^ 2 = M := by dsimp [b]; field_simp
  have hbal : M / L + 4 * d * b = μ * δ := by
    have h1 := (eq_div_iff hM.ne').mp hrad
    have h2 : M / L = μ * δ / 2 := by dsimp [L]; field_simp
    dsimp only [b]
    linarith
  refine ⟨R, L, hR, hL, fun a X u hc hub hdiff => ?_⟩
  let q := fun x : Plane => ‖x - X‖ ^ 2
  let B := fun (t : ℝ) (x : Plane) => δ + M / L * (a + L - t) + b * q x
  have hq : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hB (t : ℝ) : ContDiff ℝ 2 (B t) := contDiff_const.add (contDiff_const.mul hq)
  have hBc : Continuous (Function.uncurry B) := by
    dsimp [Function.uncurry, B, q]
    fun_prop
  have H := parabolic_comparison (d := d) (L := -μ) continuous_const hd.le
    (u := fun t x => u t x - B t x) (hc.sub hBc.continuousOn) (by
      intro t x hk hpos
      obtain ⟨⟨hat, htb⟩, hx⟩ := hk
      have hnon := mul_nonneg hb (sq_nonneg ‖x - X‖)
      have htime := mul_nonneg (div_nonneg hM.le hL.le) (sub_nonneg.mpr htb)
      have hBδ : δ ≤ B t x := by dsimp [B, q]; linarith
      have hbd := hub t x ⟨⟨hat, htb⟩, hx⟩
      have hux : B t x < u t x := sub_pos.mp hpos
      have hat' : a < t := by
        apply lt_of_le_of_ne hat
        rintro rfl
        have heq : M / L * (a + L - a) = M := by rw [add_sub_cancel_left, div_mul_cancel₀ _ hL.ne']
        dsimp [B, q] at hux
        linarith
      have hx' : dist x X < R := by
        apply lt_of_le_of_ne hx
        intro he
        have hqR : q x = R ^ 2 := congrArg (· ^ 2) (show ‖x - X‖ = R from he)
        dsimp only [B] at hux
        rw [hqR, hbr] at hux
        linarith
      obtain ⟨j, g, hj, hg, hineq⟩ := hdiff t x ⟨⟨hat, htb⟩, hx⟩ hat' ((hδ.trans_le hBδ).trans hux)
      have hBt : HasDerivAt (fun s => B s x) (-(M / L)) t := by
        simpa [B] using (((((hasDerivAt_id t).const_sub (a + L)).const_mul
          (M / L)).const_add δ).add_const (b * q x))
      refine ⟨hat', hx', _, _, hj.sub hBt, hg.sub (WeakLap.of_contDiff (hB t)), ?_⟩
      have heq : Δ (B t) x = b * 4 := by
        change Δ ((fun _ : Plane => δ + M / L * (a + L - t)) + b • q) x = _
        have hsm : ContDiffAt ℝ 2 (b • q) x := contDiffAt_const.smul hq.contDiffAt
        rw [contDiffAt_const.laplacian_add hsm, laplacian_smul b hq.contDiffAt,
          show Δ q x = 4 from quad_lap X x]
        simp [InnerProductSpace.laplacian_const]
      change j - -(M / L) ≤ d * (g x - Δ (B t) x) + -μ * (u t x - B t x)
      rw [heq]
      linarith [mul_le_mul_of_nonneg_left hBδ hμ.le])
  have h := H (a + L) X ⟨⟨by linarith, le_rfl⟩, by simpa using hR.le⟩
  simpa [B, q, sub_nonpos] using h

private theorem tube_in_cone {s s' R L T : ℝ} (hs : 0 < s) (hss : s < s') :
    ∀ᶠ t in atTop, ∀ X : Plane, ‖X‖ ≤ s * t → ∀ u y,
      (u, y) ∈ Tube (t - L) t R (fun _ => X) → T ≤ u ∧ ‖y‖ ≤ s' * u := by
  filter_upwards [eventually_ge_atTop (T + L),
    eventually_ge_atTop ((R + s' * L) / (s' - s))] with t ht ht'
  intro X hX u y hu
  obtain ⟨⟨hlo, _⟩, hy⟩ := hu
  have h := (div_le_iff₀ (sub_pos.mpr hss)).mp ht'
  have htri : ‖y‖ ≤ dist y X + ‖X‖ := by simpa using dist_triangle y X 0
  have hu := mul_le_mul_of_nonneg_left hlo (hs.trans hss).le
  constructor <;> linarith

private theorem time_shift_decay {d α β S₀ level μ M s s' : ℝ} {S I : ℝ → Plane → ℝ}
    (h : IsSpatialSolution d α β S I) (hd : 0 < d) (hs₀ : ∀ x, S 0 x = S₀)
    (hs : 0 < s) (hss : s < s') (hμ : 0 < μ)
    (hdec : ContractiveAbove (reaction α β S₀) level μ) (hM : 0 < M)
    (hb : ∀ t, 0 ≤ t → ∀ x, cumulativeInfection I t x ∈ Icc 0 M)
    (hl : ConeAbove (cumulativeInfection I) s' level) {w : Plane → ℝ}
    (hw : ∀ x, Tendsto (fun t => cumulativeInfection I t x) atTop (𝓝 (w x)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ s * t → |cumulativeInfection I t x - w x| ≤ δ := by
  let v := cumulativeInfection I
  have hc := continuous_cumulative h.2.1
  obtain ⟨T, hT⟩ := eventually_atTop.mp hl
  obtain ⟨R, L, _, _, hlocal⟩ := local_decay hd hμ hM hδ
  filter_upwards [tube_in_cone (T := max T 1) (R := R) (L := L) hs hss,
    eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  intro X hX
  have hmono {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) (x : Plane) : v u x ≤ v (u + τ) x := by
    have hle : u ≤ u + τ := by linarith
    simpa only [max_eq_left hu, max_eq_left (hu.trans hle), v] using
      monotone_cumulative h x hle
  have hlim : Tendsto (fun τ => v (t + τ) X - v t X) atTop (𝓝 (w X - v t X)) :=
    ((hw X).comp (tendsto_atTop_add_const_left atTop t tendsto_id)).sub_const _
  have hnon := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun τ hτ =>
    sub_nonneg.mpr (hmono ht₀ hτ X))
  rw [abs_sub_comm, abs_of_nonneg hnon]
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  let a := t - L
  have he : a + L = t := sub_add_cancel ..
  let u := fun r x => v (r + τ) x - v r x
  have hnear {r y} (hz : (r, y) ∈ Tube a (a + L) R (fun _ => X)) :
      0 < r ∧ level ≤ v r y := by
    rw [he] at hz
    obtain ⟨h₁, h₂⟩ := ht X hX r y hz
    exact ⟨zero_lt_one.trans_le ((le_max_right _ _).trans h₁),
      hT r ((le_max_left _ _).trans h₁) y h₂⟩
  have hest := hlocal a X u (by
    apply ContinuousOn.sub
    · exact hc.comp (f := fun z : ℝ × Plane => (z.1 + τ, z.2))
        ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        (fun z hz => ⟨add_nonneg (hnear hz).1.le hτ, trivial⟩)
    · exact hc.mono (fun z hz => ⟨(hnear hz).1.le, trivial⟩)) (fun r y hy => by
      have hpos := (hnear hy).1.le
      exact (sub_le_self _ (hb r hpos y).1).trans (hb _ (add_nonneg hpos hτ) y).2) (by
    intro r y hy _ _
    have ⟨hr, hlr⟩ := hnear hy
    have hr' := add_pos_of_pos_of_nonneg hr hτ
    have hj := (h.hasDerivAt_cumulativeInfection hr' y).comp r ((hasDerivAt_id r).add_const τ)
    refine ⟨_, _, hj.sub (h.hasDerivAt_cumulativeInfection hr y),
      (cumulative_lap h hd hs₀ hr').sub (cumulative_lap h hd hs₀ hr), ?_⟩
    have hreact := hdec _ _ hlr (hmono hr.le hτ y)
    change I (r + τ) y * 1 - I r y ≤ d * ((_ - _) / d - (_ - _) / d) - μ * (v (r + τ) y - v r y)
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hd.ne',
      mul_div_assoc', mul_div_cancel_left₀ _ hd.ne']
    change reaction α β S₀ (v (r + τ) y) - reaction α β S₀ (v r y) ≤ _ at hreact
    dsimp only [v] at hreact ⊢
    linarith)
  simpa only [he, u] using hest

private theorem stationary_comparison {d level μ : ℝ} {f : ℝ → ℝ} {g j u w : Plane → ℝ}
    (hd : 0 < d) (hf : Continuous f) (hg : Continuous g) (hj : Continuous j)
    (hu : IsStationary d f g u) (hw : IsStationary d f j w)
    (hμ : 0 < μ) (hdec : ContractiveAbove f level μ) (hl : ∀ y, level ≤ w y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ X, (∀ y, dist y X ≤ R → g y ≤ j y) → u X - w X ≤ δ := by
  obtain ⟨C, hC⟩ := (isBounded_iff_bddBelow_bddAbove.mp hu.2.2.1).2
  let M := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hub (x : Plane) : u x - w x ≤ M := (sub_le_self _ (hw.2.1 x).le).trans
    ((hC (mem_range_self x)).trans (le_max_left _ _))
  obtain ⟨R, L, hR, _, hloc⟩ := local_decay hd hμ hM hδ
  refine ⟨R, hR, fun X hX => hloc 0 X (fun _ y => u y - w y)
    ((hu.1.sub hw.1).comp continuous_snd).continuousOn (fun _ y _ => hub y) ?_⟩
  intro t y hy _ hpos
  refine ⟨0, _, hasDerivAt_const _ _, (stationary_lap hu hd hf hg).sub
    (stationary_lap hw hd hf hj), ?_⟩
  have hreact := hdec (w y) (u y) (hl y) (sub_pos.mp hpos).le
  change 0 ≤ d * ((-(f (u y) + g y) / d) - (-(f (w y) + j y) / d)) - μ * (u y - w y)
  rw [show d * ((-(f (u y) + g y) / d) - (-(f (w y) + j y) / d)) =
    -(f (u y) + g y) + (f (w y) + j y) by field_simp; ring]
  linarith [hX y hy.2]

private theorem constant_stationary {d star : ℝ} {f : ℝ → ℝ} (hs : 0 < star) (hz : f star = 0) :
    IsStationary d f (fun _ => 0) (fun _ => star) := by
  refine ⟨continuous_const, fun _ => hs, by simp, fun φ => ?_⟩
  have hl := integrate_laplacian (f := fun _ : Plane => star) (g := (φ : Plane → ℝ)) contDiff_const
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  rw [hl]
  simp [InnerProductSpace.laplacian_const, hz]

private theorem unique_stationary {d level μ : ℝ} {f : ℝ → ℝ} {g : Plane → ℝ}
    (hd : 0 < d) (hf : Continuous f) (hg : Continuous g)
    (hμ : 0 < μ) (hdec : ContractiveAbove f level μ)
    (hl : ∀ u, IsStationary d f g u → ∀ y, level ≤ u y) {u w : Plane → ℝ}
    (hu : IsStationary d f g u) (hw : IsStationary d f g w) : u = w := by
  have hle (v z : Plane → ℝ) (hv : IsStationary d f g v) (hz : IsStationary d f g z) (x : Plane) :
      v x ≤ z x := by
    by_contra! hlt
    obtain ⟨_, _, hbound⟩ := stationary_comparison hd hf hg hg hv hz hμ hdec (hl z hz)
      (half_pos (sub_pos.mpr hlt))
    linarith [hbound x (fun _ _ => le_rfl)]
  exact funext fun x => le_antisymm (hle _ _ hu hw x) (hle _ _ hw hu x)

private theorem stationary_at_infinity {d level μ star : ℝ} {f : ℝ → ℝ} {g w : Plane → ℝ}
    (hd : 0 < d) (hf : Continuous f) (hg : Continuous g) (hk : HasCompactSupport g)
    (hw : IsStationary d f g w) (hμ : 0 < μ) (hdec : ContractiveAbove f level μ)
    (hl : ∀ x, level ≤ w x) (hs : 0 < star) (hls : level ≤ star) (hz : f star = 0) :
    Tendsto w (cocompact Plane) (𝓝 star) := by
  have hstat := constant_stationary (d := d) hs hz
  obtain ⟨B, _, hB⟩ := hk.isBounded.subset_ball_lt 0 (0 : Plane)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨R, _, hR⟩ := stationary_comparison hd hf hg continuous_const hw hstat hμ hdec
    (fun _ => hls) (half_pos hδ)
  obtain ⟨Q, _, hQ⟩ := stationary_comparison hd hf continuous_const hg hstat hw hμ hdec hl
    (half_pos hδ)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (B + max R Q)] with x hx
  have hzero (y : Plane) (hy : dist y x ≤ max R Q) : g y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hnorm : ‖y‖ < B := by simpa using hB hmem
    have htri : ‖x‖ ≤ dist y x + ‖y‖ := by simpa [dist_comm x y] using dist_triangle x y 0
    linarith
  have h₁ := hR x (fun y hy => (hzero y (hy.trans (le_max_left _ _))).le)
  have h₂ := hQ x (fun y hy => (hzero y (hy.trans (le_max_right _ _))).ge)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem continuous_of_cone_convergence {v : ℝ → Plane → ℝ} {w : Plane → ℝ} {s : ℝ}
    (hs : 0 < s) (hc : ∀ t, 0 ≤ t → Continuous (v t))
    (hlim : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ s * t → |v t x - w x| ≤ δ) :
    Continuous w := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro δ hδ
  obtain ⟨t, ⟨ht, htR⟩, hT⟩ := (((eventually_ge_atTop 0).and
    (eventually_ge_atTop ((‖x‖ + 1) / s))).and (hlim (δ / 3) (by positivity))).exists
  have hx : ‖x‖ + 1 ≤ s * t := by linarith [(div_le_iff₀ hs).mp htR]
  obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp (hc t ht).continuousAt (δ / 3) (by positivity)
  refine ⟨min r 1, lt_min hr one_pos, fun y hy => ?_⟩
  have htri : ‖y‖ ≤ dist y x + ‖x‖ := by simpa using dist_triangle y x 0
  have hyR : ‖y‖ ≤ s * t := by linarith [lt_min_iff.mp hy |>.2]
  have hxv : dist (v t x) (w x) ≤ δ / 3 := hT x (by linarith)
  have hyv : dist (w y) (v t y) ≤ δ / 3 := (dist_comm (w y) (v t y)) ▸ hT y hyR
  linarith [dist_triangle (w y) (v t y) (w x), dist_triangle (v t y) (v t x) (w x),
    hcont (lt_min_iff.mp hy).1]

/-- **Spreading speed of the spatial SIR model with immobile susceptibles.**
For positive `d, α, β, S₀`, continuous, nonnegative, nonzero, compactly supported `I₀`,
and a nonnegative classical solution bounded on finite time strips with initial data
`S(0,X) = S₀` and `I(0,X) = I₀(X)`, assume `R₀ = S₀ β / α > 1`.
The cumulative infection reduces the system to a source-driven Fisher–KPP equation with
`f(v) = S₀ (1 - exp(-β v)) - α v`. Its speed is
`c = 2 sqrt(d α (R₀ - 1)) = 2 sqrt(d f'(0))`.
There is a unique positive bounded stationary profile, tending at spatial infinity to the
unique positive zero `v*` of `f`. The cumulative infection converges uniformly to this profile
inside speed `c - ε` and to zero outside speed `c + ε`. Final susceptibles are
`S₀ exp(-β w(X))`; hence the final fraction infected tends to `1 - exp(-β v*)` at infinity.

Continuity of the initial infection and the bounded classical solution class make explicit
the Cauchy-problem interpretation in the source. Spatial equations for the cumulative
infection and stationary profile are stated distributionally, which agrees with the classical
equations whenever these functions are twice continuously differentiable. Uniform error
bounds express the two maximum limits without presupposing an exterior maximum.

Related prerequisites are the one-dimensional logistic front theorem
`MathlibExt.Biology.Dynamics.FisherKPP.exists_isFront_of_le` and homogeneous SIR final-size
relation `MathlibExt.Biology.Epidemiology.SIR.IsSolution.final_size`.

Source: H. Berestycki, J.-M. Roquejoffre and L. Rossi,
"Propagation of Epidemics Along Lines with Fast Diffusion",
Bulletin of Mathematical Biology 83 (2021), 2, Section 3.1,
Equations 3–6 and Theorem 3.3, https://doi.org/10.1007/s11538-020-00826-8. -/
public theorem spreading_speed (d α β S₀ : ℝ) (I₀ : Plane → ℝ)
    (S I : ℝ → Plane → ℝ) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β) (hS₀ : 0 < S₀)
    (hI₀_cont : Continuous I₀) (hI₀_nonneg : ∀ X, 0 ≤ I₀ X)
    (hI₀_compact : HasCompactSupport I₀) (hI₀_nonzero : I₀ ≠ 0)
    (hsol : IsSpatialSolution d α β S I)
    (hS_initial : ∀ X, S 0 X = S₀) (hI_initial : ∀ X, I 0 X = I₀ X)
    (hR₀ : 1 < S₀ * β / α) :
    let R₀ := S₀ * β / α
    let f := fun z : ℝ => S₀ * (1 - exp (-β * z)) - α * z
    let c := 2 * sqrt (d * α * (R₀ - 1))
    let v := cumulativeInfection I
    ConcaveOn ℝ Set.univ f ∧ f 0 = 0 ∧ deriv f 0 = α * (R₀ - 1) ∧
    0 < c ∧ c = 2 * sqrt (d * deriv f 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ X : Plane, S t X = S₀ * exp (-β * v t X)) ∧
    (∀ X : Plane, v 0 X = 0) ∧
    (∀ t : ℝ, 0 < t →
      (∀ X : Plane, HasDerivAt (fun s => v s X) (I t X) t) ∧
      ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
        (∫ X : Plane, I t X * φ X) -
            d * (∫ X : Plane, v t X * Laplacian.laplacian (φ : Plane → ℝ) X) =
          ∫ X : Plane, (f (v t X) + I₀ X) * φ X) ∧
    ∃ (vStar : ℝ) (w : Plane → ℝ),
      0 < vStar ∧ f vStar = 0 ∧ (∀ z : ℝ, 0 < z → f z = 0 → z = vStar) ∧
      IsStationary d f I₀ w ∧
      (∀ u : Plane → ℝ, IsStationary d f I₀ u → u = w) ∧
      Tendsto w (cocompact Plane) (𝓝 vStar) ∧
      SpreadsAtSpeed v w c ∧
      (∀ X : Plane, Tendsto (fun t => S t X) atTop (𝓝 (S₀ * exp (-β * w X)))) ∧
      Tendsto (fun X => 1 - (S₀ * exp (-β * w X)) / S₀)
        (cocompact Plane) (𝓝 (1 - exp (-β * vStar)))
    := by
  let f := reaction α β S₀
  let v := cumulativeInfection I
  let c := 2 * sqrt (d * (S₀ * β - α))
  have hrate : α * (S₀ * β / α - 1) = S₀ * β - α := by field_simp
  have hg : 0 < S₀ * β - α := by linarith [(lt_div_iff₀ hα).mp hR₀]
  have hc : 0 < c := mul_pos (by norm_num) (sqrt_pos.mpr (mul_pos hd hg))
  have hspeed : 2 * sqrt (d * α * (S₀ * β / α - 1)) = c := by
    rw [mul_assoc, hrate]
  have hi : I 0 = I₀ := funext hI_initial
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    (reaction_hasDerivAt α β S₀ z).continuousAt
  have hsuper := cumulative_super hsol hd hβ hS_initial (hi ▸ hI₀_nonzero)
  obtain ⟨C, hC⟩ := hsol.2.2.1 1 one_pos
  have hC₀ (x : Plane) : I 0 x ≤ C := (hC 0 le_rfl zero_le_one x).2.2.2
  let M := (S₀ + C) / α
  have hM : 0 < M := div_pos (add_pos_of_pos_of_nonneg hS₀
    ((hC 0 le_rfl zero_le_one 0).2.2.1.trans (hC₀ 0))) hα
  obtain ⟨w, hwB, hw⟩ := hsol.exists_pointwise_limit hd hα hS₀ hS_initial hC₀
  obtain ⟨star, hstar, hroot, hunique⟩ := positive_reaction_root hα hS₀ hR₀
  obtain ⟨l, μ, r, hl, hls, hμ, hr, hcontract, hflow⟩ :=
    reaction_levels hβ hS₀ hstar hroot
  have hvB (t : ℝ) (ht : 0 ≤ t) (x : Plane) : v t x ∈ Icc 0 M := by
    refine ⟨?_, hsol.cumulative_le hd hα hS₀ hS_initial hC₀ ht x⟩
    rcases ht.eq_or_lt with rfl | ht
    · simp [v, cumulativeInfection]
    · exact (hsuper.pos _ ht x).le
  have hinter (s : ℝ) (hs : 0 < s) (hsc : s < c) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ s * t → |v t x - w x| ≤ δ := by
    obtain ⟨s', hs', hs'c⟩ := exists_between hsc
    exact time_shift_decay hsol hd hS_initial hs hs' hμ hcontract hM hvB
      (cone_above_level hsuper hd hg (hs.trans hs') hs'c hl hr hflow) hw hδ
  have hcont := continuous_of_cone_convergence (half_pos hc)
    (fun t ht => space_slice (continuous_cumulative hsol.2.1) ht)
    (hinter _ (half_pos hc) (half_lt_self hc))
  have hlower {u : ℝ → Plane → ℝ} (hu : Super d f u) (x : Plane) :
      ∀ᶠ t in atTop, l ≤ u t x := by
    have hcone := cone_above_level hu hd hg (half_pos hc) (half_lt_self hc) hl hr hflow
    filter_upwards [hcone, eventually_ge_atTop (‖x‖ / (c / 2))] with t ht ht'
    exact ht x (by linarith [(div_le_iff₀ (half_pos hc)).mp ht'])
  have hwlo (x : Plane) : l ≤ w x := ge_of_tendsto (hw x) (hlower hsuper x)
  have hstat : IsStationary d f I₀ w := by
    refine ⟨hcont, fun x => hl.trans_le (hwlo x), ?_, fun φ => ?_⟩
    · exact (Metric.isBounded_Icc 0 M).subset (range_subset_iff.mpr hwB)
    · rw [← hi]
      exact hsol.weak_limit hd hα hS₀ hS_initial hC₀ hw φ
  have hfar := stationary_at_infinity hd hf hI₀_cont hI₀_compact hstat hμ hcontract hwlo hstar
    hls.le hroot
  dsimp only
  rw [hspeed]
  refine ⟨reaction_concave α hβ hS₀, by simp, reaction_deriv_zero α β S₀ hα, hc, ?_,
    fun t ht x => (hsol.susceptible_eq ht x).trans (by rw [hS_initial]),
    fun x => by simp [cumulativeInfection], fun t ht => ⟨hsol.hasDerivAt_cumulativeInfection ht,
      fun φ => hi ▸ hsol.weak_reduction hd hS_initial ht φ⟩, star, w, hstar, hroot,
    hunique, hstat, ?_, hfar, ?_, ?_, ?_⟩
  · rw [reaction_deriv_zero α β S₀ hα, hrate]
  · intro u hu
    apply unique_stationary hd hf hI₀_cont hμ hcontract _ hu hstat
    intro z hz x
    exact (hlower (stationary_super hz hd hf hI₀_cont hI₀_nonneg) x).exists.choose_spec
  · intro ε hε hεc δ hδ
    obtain ⟨T, hT, houter⟩ := hsol.exterior_decay hd hβ hS₀ hg hS_initial
      (hi ▸ hI₀_cont) (hi ▸ hI₀_compact) ε hε δ hδ
    obtain ⟨U, hU⟩ := eventually_atTop.mp (hinter (c - ε) (sub_pos.mpr hεc) (by linarith)
      (δ / 2) (half_pos hδ))
    refine ⟨max T U, hT.trans (le_max_left _ _), fun t ht => ⟨?_, houter t
      ((le_max_left _ _).trans ht)⟩⟩
    exact fun x hx => (hU t ((le_max_right _ _).trans ht) x hx).trans_lt (half_lt_self hδ)
  · intro x
    have H := (hw x).const_mul (-β)
    exact ((continuous_exp.continuousAt.tendsto.comp H).const_mul S₀).congr'
      ((eventually_ge_atTop 0).mono fun t ht => by
        change S₀ * exp (-β * cumulativeInfection I t x) = S t x
        rw [hsol.susceptible_eq ht x, hS_initial])
  · simpa only [Function.comp_apply, mul_div_cancel_left₀ _ hS₀.ne'] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (continuous_exp.continuousAt.tendsto.comp
        (hfar.const_mul (-β)))

end WantedExt.Biology.SpatialSIRSpreadingWanted
