/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Domains.Biology.Epidemiology.SIR
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-peak dynamics of SIR epidemics with state-dependent contact rates

The threshold dichotomy of Alutto, Como and Fagnani for feedback SIR solutions.

Source: Martina Alutto, Giacomo Como, Fabio Fagnani, "On SIR epidemic models with
feedback-controlled interactions and network effects", arXiv (2021), Section 2,
Proposition 1, Theorem 1, Remark 1, https://doi.org/10.48550/arXiv.2105.01538.
Published in 2021 60th IEEE Conference on Decision and Control (CDC) (2021), 5562–5567,
https://doi.org/10.1109/cdc45484.2021.9683007.
-/

@[expose] public section

namespace WantedExt.Biology.SinglePeakSIRWanted

open Filter Set
open scoped Topology

/-- The projection of the SIR simplex onto the susceptible and infected coordinates. -/
def contactDomain : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- `(x, y, z)` solves the feedback SIR equations `x' = -x y f(x, y)`, `y' = x y f(x, y) - γ y`,
`z' = γ y`, with contact rate `f` and recovery rate `γ`, at every time `t ≥ 0`, with derivatives
taken within `[0, ∞)` (a right derivative at `t = 0`). -/
def IsFeedbackSolution (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt x (-(x t * y t * f (x t, y t))) (Ici 0) t ∧
    HasDerivWithinAt y (x t * y t * f (x t, y t) - γ * y t) (Ici 0) t ∧
    HasDerivWithinAt z (γ * y t) (Ici 0) t

/-- The effective reproduction number `R(t) = x(t) f(x(t), y(t)) / γ`. -/
noncomputable def effectiveR (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t * f (x t, y t) / γ

private theorem state_mem (x y z : ℝ → ℝ)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (t : ℝ) (ht : 0 ≤ t) : (x t, y t) ∈ contactDomain := by
  obtain ⟨hx, hy, hz, hs⟩ := hstate t ht
  exact ⟨hx, hy, by linarith⟩

private theorem susceptible_antitone (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hf : ∀ p ∈ contactDomain, 0 ≤ f p) (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1) :
    AntitoneOn x (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => -(x t * y t * f (x t, y t))) (convex_Ici 0)
    (fun t ht => (hsol t ht).1.continuousWithinAt) ?_ ?_
  · intro t ht
    exact (hsol t (interior_subset ht)).1.mono interior_subset
  · intro t ht
    have hs := hstate t (interior_subset ht)
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hs.1 hs.2.1)
      (hf _ (state_mem x y z hstate t (interior_subset ht))))

private theorem removed_monotone (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ) (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (a : ℝ) (ha : 0 ≤ a) : MonotoneOn z (Ici a) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => γ * y t) (convex_Ici a)
    (fun t ht => (hsol t (ha.trans ht)).2.2.continuousWithinAt.mono
      (Ici_subset_Ici.mpr ha)) ?_ ?_
  · intro t ht
    exact (hsol t (ha.trans (interior_subset ht))).2.2.mono
      (interior_subset.trans (Ici_subset_Ici.mpr ha))
  · intro t ht
    exact mul_nonneg hγ.le (hstate t (ha.trans (interior_subset ht))).2.1

private theorem infected_positive (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hf : ∀ p ∈ contactDomain, 0 ≤ f p) (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hy : 0 < y 0) (t : ℝ) (ht : 0 ≤ t) : 0 < y t := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun r => y r * Real.exp (γ * r))
      (x s * y s * f (x s, y s) * Real.exp (γ * s)) (Ici 0) s := by
    intro s hs
    convert (hsol s hs).2.1.mul
      ((((hasDerivAt_id' s).hasDerivWithinAt (s := Ici 0)).const_mul γ).exp) using 1
    ring
  have hm : MonotoneOn (fun r => y r * Real.exp (γ * r)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset) ?_
    intro s hs
    have hp := hf _ (state_mem x y z hstate s (interior_subset hs))
    have hst := hstate s (interior_subset hs)
    exact mul_nonneg (mul_nonneg (mul_nonneg hst.1 hst.2.1) hp) (Real.exp_pos _).le
  have h := hm (self_mem_Ici) ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (hy.trans_le h)

private theorem feedback_extinction (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ) (hf : ∀ p ∈ contactDomain, 0 ≤ f p)
    (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1) :
    Tendsto y atTop (𝓝 0) := by
  have hx := susceptible_antitone f γ x y z hf hsol hstate
  have hz := removed_monotone f γ x y z hγ hsol hstate 0 le_rfl
  have hmax : ∀ t : ℝ, 0 ≤ max t 0 := fun t => le_max_right t 0
  have hev : ∀ F : ℝ → ℝ, (fun t => F (max t 0)) =ᶠ[atTop] F :=
    fun F => eventually_atTop.2 ⟨0, fun t ht => by simp only [max_eq_left ht]⟩
  have hxl := (tendsto_atTop_ciInf (f := fun t => x (max t 0))
    (fun a b hab => hx (hmax a) (hmax b) (max_le_max hab le_rfl))
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hstate _ (hmax t)).1⟩).congr' (hev x)
  have hzl := (tendsto_atTop_ciSup (f := fun t => z (max t 0))
    (fun a b hab => hz (hmax a) (hmax b) (max_le_max hab le_rfl))
    ⟨1, by rintro _ ⟨t, rfl⟩; have := hstate _ (hmax t); linarith⟩).congr' (hev z)
  let L := 1 - (⨅ t, x (max t 0)) - (⨆ t, z (max t 0))
  have hyl : Tendsto y atTop (𝓝 L) :=
    ((tendsto_const_nhds.sub hxl).sub hzl).congr' (eventually_atTop.2 ⟨0, fun t ht => by
      have := hstate t ht
      linarith⟩)
  have hL : 0 ≤ L := ge_of_tendsto hyl (eventually_atTop.2 ⟨0, fun t ht => (hstate t ht).2.1⟩)
  have hzero : L = 0 := by
    by_contra hne
    have hp : 0 < L := lt_of_le_of_ne hL (Ne.symm hne)
    obtain ⟨b, hb⟩ := eventually_atTop.1 (hyl.eventually_const_lt (half_lt_self hp))
    let a := max b 0
    have ha : 0 ≤ a := le_max_right _ _
    have hd : ∀ t, a ≤ t → HasDerivWithinAt (fun s => z s - γ * (L / 2) * s)
        (γ * y t - γ * (L / 2)) (Ici a) t := by
      intro t ht
      convert ((hsol t (ha.trans ht)).2.2.mono (Ici_subset_Ici.mpr ha)).sub
        (((hasDerivAt_id' t).hasDerivWithinAt (s := Ici a)).const_mul (γ * (L / 2))) using 1
      ring
    have hm : MonotoneOn (fun s => z s - γ * (L / 2) * s) (Ici a) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).mono interior_subset) ?_
      intro t ht
      have := hb t ((le_max_left _ _).trans (interior_subset ht))
      nlinarith
    let t := a + 4 / (γ * L)
    have hat : a ≤ t := le_add_of_nonneg_right (by positivity)
    have h1 := hm self_mem_Ici hat hat
    have h2 : γ * (L / 2) * (t - a) = 2 := by
      dsimp [t]
      field_simp
      ring
    have h3 := hstate t (ha.trans hat)
    have h4 := hstate a ha
    dsimp only at h1
    nlinarith
  simpa only [hzero] using hyl

private noncomputable def thresholdDeriv (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  -(x t * y t * f (x t, y t)) * f (x t, y t) +
    x t * fderivWithin ℝ f contactDomain (x t, y t)
      (-(x t * y t * f (x t, y t)), x t * y t * f (x t, y t) - γ * y t)

private theorem threshold_hasDeriv (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f contactDomain) (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s * f (x s, y s) - γ)
      (thresholdDeriv f γ x y t) (Ici 0) t := by
  have hd := (hf.differentiableOn_one _ (state_mem x y z hstate t ht)).hasFDerivWithinAt
  have hc := hd.comp_hasDerivWithinAt t ((hsol t ht).1.prodMk (hsol t ht).2.1)
    (fun s hs => state_mem x y z hstate s hs)
  exact ((hsol t ht).1.mul hc).sub_const γ

private theorem threshold_deriv_neg (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ)
    (hf_x : ∀ p ∈ contactDomain, 0 ≤ fderivWithin ℝ f contactDomain p (1, 0))
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (t : ℝ) (ht : 0 ≤ t) (hy : 0 < y t) (hroot : x t * f (x t, y t) - γ = 0) :
    thresholdDeriv f γ x y t < 0 := by
  have hs := hstate t ht
  have hp := hf_x _ (state_mem x y z hstate t ht)
  have hfpos : 0 < f (x t, y t) := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_gt hn)
    linarith
  have hxy : x t * y t * f (x t, y t) = γ * y t := by nlinarith [hroot]
  have hv : (-(γ * y t), γ * y t - γ * y t) = (-(γ * y t)) • ((1, 0) : ℝ × ℝ) := by
    ext <;> simp
  rw [thresholdDeriv, hxy, hv, map_smul]
  simp only [smul_eq_mul]
  convert neg_lt_zero.mpr (mul_pos (mul_pos hγ hy)
    (add_pos_of_pos_of_nonneg hfpos (mul_nonneg hs.1 hp))) using 1
  ring

private theorem threshold_nonpos (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ) (hf : ContDiffOn ℝ 1 f contactDomain)
    (hf_nonneg : ∀ p ∈ contactDomain, 0 ≤ f p)
    (hf_x : ∀ p ∈ contactDomain, 0 ≤ fderivWithin ℝ f contactDomain p (1, 0))
    (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hy : 0 < y 0) (a : ℝ) (ha : 0 ≤ a) (hq : x a * f (x a, y a) - γ ≤ 0)
    (t : ℝ) (ht : a ≤ t) : x t * f (x t, y t) - γ ≤ 0 := by
  have hd := threshold_hasDeriv f γ x y z hf hsol hstate
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s => x s * f (x s, y s) - γ) (f' := thresholdDeriv f γ x y)
    (B := fun _ => 0) (B' := fun _ => 0)
    (fun s hs => (hd s (ha.trans hs.1)).continuousWithinAt.mono
      (fun r hr => ha.trans hr.1))
    (fun s hs => (hd s (ha.trans hs.1)).mono (Ici_subset_Ici.mpr (ha.trans hs.1)))
    hq (fun s => hasDerivAt_const s 0) ?_ ⟨ht, le_rfl⟩
  intro s hs hroot
  exact threshold_deriv_neg f γ x y z hγ hf_x hstate s (ha.trans hs.1)
    (infected_positive f γ x y z hf_nonneg hsol hstate hy s (ha.trans hs.1)) hroot

private theorem threshold_strict (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ) (hf : ContDiffOn ℝ 1 f contactDomain)
    (hf_nonneg : ∀ p ∈ contactDomain, 0 ≤ f p)
    (hf_x : ∀ p ∈ contactDomain, 0 ≤ fderivWithin ℝ f contactDomain p (1, 0))
    (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hy : 0 < y 0) (a : ℝ) (ha : 0 ≤ a) (hq : x a * f (x a, y a) - γ ≤ 0)
    (t : ℝ) (ht : a < t) : x t * f (x t, y t) - γ < 0 := by
  have hle := threshold_nonpos f γ x y z hγ hf hf_nonneg hf_x hsol hstate hy a ha hq
  have hn := hle t ht.le
  rcases hn.lt_or_eq with hn | hn
  · exact hn
  have hm : IsLocalMax (fun s => x s * f (x s, y s) - γ) t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hn]
    exact hle s hs.le
  have hd := threshold_hasDeriv f γ x y z hf hsol hstate t (ha.trans ht.le)
  have heq := hm.hasDerivAt_eq_zero (hd.hasDerivAt (Ici_mem_nhds (ha.trans_lt ht)))
  have hneg := threshold_deriv_neg f γ x y z hγ hf_x hstate t (ha.trans ht.le)
    (infected_positive f γ x y z hf_nonneg hsol hstate hy t (ha.trans ht.le)) hn
  linarith

private theorem infected_zero (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f contactDomain) (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hy : y 0 = 0) (t : ℝ) (ht : 0 ≤ t) : y t = 0 := by
  have hx : ContinuousOn x (Ici 0) := fun s hs => (hsol s hs).1.continuousWithinAt
  have hyc : ContinuousOn y (Ici 0) := fun s hs => (hsol s hs).2.1.continuousWithinAt
  have hc : ContinuousOn (fun s => x s * f (x s, y s) - γ) (Ici 0) :=
    (hx.mul (hf.continuousOn.comp (hx.prodMk hyc)
      (fun s hs => state_mem x y z hstate s hs))).sub continuousOn_const
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (continuous_norm.comp_continuousOn (hc.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)))
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := fun s => x s * y s * f (x s, y s) - γ * y s) (K := K)
    (hyc.mono Icc_subset_Ici_self)
    (fun s hs => (hsol s hs.1).2.1.mono (Ici_subset_Ici.mpr hs.1)) hy ?_ t ⟨ht, le_rfl⟩
  intro s hs
  have hk := hK (mem_image_of_mem _ (Ico_subset_Icc_self hs))
  calc ‖x s * y s * f (x s, y s) - γ * y s‖
    _ = ‖x s * f (x s, y s) - γ‖ * ‖y s‖ := by rw [← norm_mul]; congr 1; ring
    _ ≤ K * ‖y s‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

private theorem infection_monotone (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (D : Set ℝ) (hD : Convex ℝ D) (hsub : D ⊆ Ici 0)
    (hq : ∀ t ∈ D, 0 ≤ x t * f (x t, y t) - γ) : MonotoneOn y D := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => x t * y t * f (x t, y t) - γ * y t) hD
    (fun t ht => (hsol t (hsub ht)).2.1.continuousWithinAt.mono hsub)
    (fun t ht => (hsol t (hsub (interior_subset ht))).2.1.mono
      (interior_subset.trans hsub)) ?_
  intro t ht
  convert mul_nonneg (hstate t (hsub (interior_subset ht))).2.1
    (hq t (interior_subset ht)) using 1
  ring

private theorem infection_antitone (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (D : Set ℝ) (hD : Convex ℝ D) (hsub : D ⊆ Ici 0)
    (hq : ∀ t ∈ D, x t * f (x t, y t) - γ ≤ 0) : AntitoneOn y D := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => x t * y t * f (x t, y t) - γ * y t) hD
    (fun t ht => (hsol t (hsub ht)).2.1.continuousWithinAt.mono hsub)
    (fun t ht => (hsol t (hsub (interior_subset ht))).2.1.mono
      (interior_subset.trans hsub)) ?_
  intro t ht
  convert mul_nonpos_of_nonneg_of_nonpos (hstate t (hsub (interior_subset ht))).2.1
    (hq t (interior_subset ht)) using 1
  ring

private theorem feedback_peak (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ) (hf : ContDiffOn ℝ 1 f contactDomain)
    (hf_nonneg : ∀ p ∈ contactDomain, 0 ≤ f p)
    (hf_x : ∀ p ∈ contactDomain, 0 ≤ fderivWithin ℝ f contactDomain p (1, 0))
    (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hq0 : 0 < x 0 * f (x 0, y 0) - γ) (hy : 0 < y 0) :
    ∃ p : ℝ, 0 < p ∧ x p * f (x p, y p) - γ = 0 ∧
      MonotoneOn y (Icc 0 p) ∧ AntitoneOn y (Ici p) := by
  have hext := feedback_extinction f γ x y z hγ hf_nonneg hsol hstate
  have hn : ∃ t, 0 ≤ t ∧ x t * f (x t, y t) - γ < 0 := by
    by_contra hn
    have hq : ∀ t ∈ Ici 0, 0 ≤ x t * f (x t, y t) - γ :=
      fun t ht => not_lt.mp (fun h => hn ⟨t, ht, h⟩)
    have hm := infection_monotone f γ x y z hsol hstate (Ici 0) (convex_Ici 0)
      Subset.rfl hq
    have hlim : y 0 ≤ (0 : ℝ) := ge_of_tendsto hext
      (eventually_atTop.2 ⟨0, fun t ht => hm self_mem_Ici ht ht⟩)
    linarith
  obtain ⟨t, ht, hqt⟩ := hn
  obtain ⟨p, hp, hroot⟩ := intermediate_value_Icc' ht
    (fun s hs => (threshold_hasDeriv f γ x y z hf hsol hstate s hs.1).continuousWithinAt.mono
      Icc_subset_Ici_self) ⟨hqt.le, hq0.le⟩
  have hp0 : 0 < p := by
    by_contra hn
    have heq : p = 0 := le_antisymm (le_of_not_gt hn) hp.1
    rw [heq] at hroot
    linarith
  have hafter := threshold_nonpos f γ x y z hγ hf hf_nonneg hf_x hsol hstate hy p hp0.le
    hroot.le
  have hbefore : ∀ s ∈ Icc 0 p, 0 ≤ x s * f (x s, y s) - γ := by
    intro s hs
    rcases hs.2.lt_or_eq with hsp | hsp
    · by_contra hn
      have hneg := threshold_strict f γ x y z hγ hf hf_nonneg hf_x hsol hstate hy s hs.1
        (le_of_lt (lt_of_not_ge hn)) p hsp
      linarith
    · simpa only [hsp, hroot] using (le_rfl : (0 : ℝ) ≤ 0)
  exact ⟨p, hp0, hroot,
    infection_monotone f γ x y z hsol hstate (Icc 0 p) (convex_Icc 0 p)
      Icc_subset_Ici_self hbefore,
    infection_antitone f γ x y z hsol hstate (Ici p) (convex_Ici p)
      (Ici_subset_Ici.mpr hp0.le) hafter⟩

private theorem zero_infection_susceptible (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f contactDomain) (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hy : y 0 = 0) (t : ℝ) (ht : 0 ≤ t) : x t = x 0 := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt x 0 (Ici 0) s := by
    intro s hs
    simpa only [infected_zero f γ x y z hf hsol hstate hy s hs, mul_zero, zero_mul, neg_zero]
      using (hsol s hs).1
  exact constant_of_has_deriv_right_zero (b := t)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩

private theorem constant_contact_invariant (β γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ) (hsol : IsFeedbackSolution (fun _ => β) γ x y z)
    (t : ℝ) (ht : 0 ≤ t) :
    x t * Real.exp (β / γ * z t) = x 0 * Real.exp (β / γ * z 0) := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun r => x r * Real.exp (β / γ * z r))
      0 (Ici 0) s := by
    intro s hs
    convert (hsol s hs).1.mul (((hsol s hs).2.2.const_mul (β / γ)).exp) using 1
    · field_simp
      ring
  exact constant_of_has_deriv_right_zero (b := t)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩

/-- **Single-peak dynamics of feedback SIR epidemics.** For a recovery rate `γ > 0` and a
nonnegative `C¹` contact rate whose susceptible-coordinate partial derivative is
nonnegative, a solution in the simplex
with `R(0) < 1` stays subcritical and its infected fraction decreases monotonically to zero.
If `R(0) > 1` and the initial infected fraction is positive, there is a positive peak time:
the infected fraction increases on the closed interval up to the peak and decreases on the
closed half-line thereafter, tending to zero.

For constant contact rate `β > 0`, initial state `(1 - ε, ε, 0)` with `ε > 0` and
`ρ = γ / β < 1 - ε`, the maximum infected fraction is
`1 - ρ + ρ * Real.log ρ - ρ * Real.log (1 - ε)`: it bounds infection at all nonnegative
times and is attained at a positive time. The condition `ε > 0` is the positive initial
infection assumption of Theorem 1(ii), specialized in Remark 1.

Regularity is expressed within the projected simplex `contactDomain`; the partial derivative
is correspondingly `fderivWithin ℝ f contactDomain p (1, 0)`, including at its boundary.
Monotonicity is non-strict, allowing zero initial infection in the subcritical branch.

Source: M. Alutto, G. Como and F. Fagnani, "On SIR epidemic models with feedback-controlled
interactions and network effects", arXiv:2105.01538, Section 2, Proposition 1, Theorem 1 and
Remark 1, https://doi.org/10.48550/arXiv.2105.01538; published in CDC 2021, pp. 5562–5567,
https://doi.org/10.1109/CDC45484.2021.9683007. -/
public theorem single_peak_dynamics (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ)
    (hf : ContDiffOn ℝ 1 f contactDomain)
    (hf_nonneg : ∀ p ∈ contactDomain, 0 ≤ f p)
    (hf_x : ∀ p ∈ contactDomain, 0 ≤ fderivWithin ℝ f contactDomain p (1, 0))
    (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1) :
    (effectiveR f γ x y 0 < 1 →
      (∀ t, 0 ≤ t → effectiveR f γ x y t < 1) ∧
        AntitoneOn y (Ici 0) ∧ Tendsto y atTop (𝓝 0)) ∧
    (1 < effectiveR f γ x y 0 → 0 < y 0 →
      ∃ tPeak : ℝ, 0 < tPeak ∧ MonotoneOn y (Icc 0 tPeak) ∧
        AntitoneOn y (Ici tPeak) ∧ Tendsto y atTop (𝓝 0)) ∧
    (∀ β ε : ℝ, f = (fun _ => β) → 0 < β →
      x 0 = 1 - ε → y 0 = ε → z 0 = 0 → 0 < ε → γ / β < 1 - ε →
      ∃ tPeak : ℝ, 0 < tPeak ∧
        (∀ t, 0 ≤ t → y t ≤
          1 - γ / β + (γ / β) * Real.log (γ / β) - (γ / β) * Real.log (1 - ε)) ∧
        y tPeak =
          1 - γ / β + (γ / β) * Real.log (γ / β) - (γ / β) * Real.log (1 - ε))
    := by
  have hext := feedback_extinction f γ x y z hγ hf_nonneg hsol hstate
  constructor
  · intro hR
    have hq0 : x 0 * f (x 0, y 0) - γ < 0 := by
      change x 0 * f (x 0, y 0) / γ < 1 at hR
      have := (div_lt_one hγ).1 hR
      linarith
    rcases (hstate 0 le_rfl).2.1.eq_or_lt with hy | hy
    · have hyzero := infected_zero f γ x y z hf hsol hstate hy.symm
      refine ⟨?_, ?_, hext⟩
      · intro t ht
        simpa only [effectiveR, zero_infection_susceptible f γ x y z hf hsol hstate hy.symm t ht,
          hyzero t ht, ← hy] using hR
      · intro a ha b hb hab
        rw [hyzero a ha, hyzero b hb]
    · have hq : ∀ t, 0 ≤ t → x t * f (x t, y t) - γ < 0 := by
        intro t ht
        rcases ht.eq_or_lt with heq | ht
        · simpa only [← heq] using hq0
        · exact threshold_strict f γ x y z hγ hf hf_nonneg hf_x hsol hstate hy 0 le_rfl
            hq0.le t ht
      refine ⟨?_, infection_antitone f γ x y z hsol hstate (Ici 0) (convex_Ici 0)
        Subset.rfl (fun t ht => (hq t ht).le), hext⟩
      intro t ht
      apply (div_lt_one hγ).2
      linarith [hq t ht]
  constructor
  · intro hR hy
    have hq0 : 0 < x 0 * f (x 0, y 0) - γ := by
      change 1 < x 0 * f (x 0, y 0) / γ at hR
      have := (one_lt_div hγ).1 hR
      linarith
    obtain ⟨p, hp, _, hm, ha⟩ := feedback_peak f γ x y z hγ hf hf_nonneg hf_x hsol hstate hq0 hy
    exact ⟨p, hp, hm, ha, hext⟩
  · intro β ε hconst hβ hx0 hy0 hz0 hε hbound
    subst f
    have hq0 : 0 < x 0 * β - γ := by
      have := (div_lt_iff₀ hβ).1 hbound
      rw [hx0]
      nlinarith
    obtain ⟨p, hp, hroot, hm, ha⟩ := feedback_peak (fun _ => β) γ x y z hγ hf hf_nonneg hf_x
      hsol hstate hq0 (hy0.symm ▸ hε)
    have hxp : x p = γ / β := (eq_div_iff hβ.ne').2 (by linarith)
    have hinv := constant_contact_invariant β γ x y z hγ hsol p hp.le
    rw [hz0, mul_zero, Real.exp_zero, mul_one, hx0] at hinv
    have hlog : Real.log (γ / β) + β / γ * z p = Real.log (1 - ε) := by
      simpa only [hxp, Real.log_mul (div_pos hγ hβ).ne' (Real.exp_pos _).ne', Real.log_exp]
        using congrArg Real.log hinv
    have hscale : γ / β * (β / γ) = 1 := by field_simp
    have hzp : z p = γ / β * (Real.log (1 - ε) - Real.log (γ / β)) := by
      calc z p = γ / β * (β / γ * z p) := by rw [← mul_assoc, hscale, one_mul]
        _ = γ / β * (Real.log (1 - ε) - Real.log (γ / β)) := by congr 1; linarith
    have hvalue : y p = 1 - γ / β + (γ / β) * Real.log (γ / β) -
        (γ / β) * Real.log (1 - ε) := by
      have hs := (hstate p hp.le).2.2.2
      rw [hxp, hzp] at hs
      linarith
    refine ⟨p, hp, ?_, hvalue⟩
    intro t ht
    rw [← hvalue]
    by_cases htp : t ≤ p
    · exact hm ⟨ht, htp⟩ ⟨hp.le, le_rfl⟩ htp
    · exact ha self_mem_Ici (le_of_not_ge htp) (le_of_not_ge htp)

/-- A normalized constant-contact SIR solution also solves the feedback equations. -/
theorem isFeedbackSolution_of_isSolution (β γ : ℝ) (x y z : ℝ → ℝ)
    (h : MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1 x y z) :
    IsFeedbackSolution (fun _ => β) γ x y z := by
  intro t ht
  refine ⟨?_, ?_, (h.hasDerivAt_removed t ht).hasDerivWithinAt⟩
  · simpa only [div_one, mul_comm, mul_left_comm, mul_assoc] using
      (h.hasDerivAt_susceptible t ht).hasDerivWithinAt (s := Ici 0)
  · simpa only [div_one, mul_comm, mul_left_comm, mul_assoc] using
      (h.hasDerivAt_infected t ht).hasDerivWithinAt (s := Ici 0)

end WantedExt.Biology.SinglePeakSIRWanted
