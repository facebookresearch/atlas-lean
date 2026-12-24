/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SISRecruitmentFreeBoundary
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import MathlibExt.Topology.ContinuousMap.ArzelaAscoliSequences

/-!
# Free-boundary limit for the SIS model with recruitment

On a Neumann interval, fix positive susceptible diffusion, positive Hölder coefficients and constant
recruitment strictly above the risk function. As infected diffusion tends to zero through
positive values, endemic equilibria have a subsequential weak free-boundary limit.

## References

* [R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, *Novel spatial profiles of some diffusive SIS epidemic
  models* (Theorems 1.2 and 2.2, (2.3)–(2.8)) (not read; unverified)][peng2023sisprofiles].
* [R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, *Novel spatial profiles of population distribution of
  two diffusive SIS epidemic models with mass action infection mechanism and small movement rate for
  the infected individuals* (arXiv:2301.01012v1, Theorems 1.2 and 2.2, (1.4)–(1.6),
  (2.9)–(2.14), (3.24))][peng2023sisprofiles].
-/

open MeasureTheory Filter Set Topology
open scoped ContDiff NNReal BoundedContinuousFunction

public section

namespace WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted

-- The Neumann fluxes give the mass balance and uniform bounds on the susceptible gradients.
private theorem integrate_flux {L d x : ℝ} {u q : ℝ → ℝ} (hL : 0 < L)
    (hu : ContDiffOn ℝ 2 u (Icc 0 L)) (hx : x ∈ Icc 0 L)
    (h₀ : derivWithin u (Icc 0 L) 0 = 0) (hq : ContinuousOn q (Icc 0 L))
    (he : ∀ t ∈ Ioo 0 L, d * deriv (deriv u) t = q t) :
    (∫ t in 0..x, q t) = d * derivWithin u (Icc 0 L) x := by
  let g := derivWithin u (Icc 0 L)
  have hg : ContDiffOn ℝ 1 g (Icc 0 L) := hu.derivWithin (uniqueDiffOn_Icc hL) (by decide)
  have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  have ht (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt (fun s => d * g s) (q t) t := by
    have hi : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans_le hx.2⟩
    have hloc : g =ᶠ[𝓝 t] deriv u := by
      filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hd := (hg.differentiableOn (by decide) t (Ioo_subset_Icc_self hi)).differentiableAt
      (Icc_mem_nhds hi.1 hi.2)
    rw [← he t hi, ← hloc.deriv_eq]
    exact hd.hasDerivAt.const_mul d
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    ((continuousOn_const.mul hg.continuousOn).mono hsub) ht
    ((hq.mono hsub).intervalIntegrable_of_Icc hx.1)
  simpa [g, h₀] using h

private theorem equilibrium_fluxes {L dS dI Λ x : ℝ} {β γ η S I : ℝ → ℝ}
    (hL : 0 < L) (he : IsEndemicEquilibrium L dS dI Λ β γ η S I)
    (hb : ContinuousOn β (Icc 0 L)) (hg : ContinuousOn γ (Icc 0 L))
    (hh : ContinuousOn η (Icc 0 L)) (hx : x ∈ Icc 0 L) :
    (∫ t in 0..x, Λ + γ t * I t) - (∫ t in 0..x, S t + β t * S t * I t) =
        -dS * derivWithin S (Icc 0 L) x ∧
      (∫ t in 0..x, β t * S t * I t) - (∫ t in 0..x, (γ t + η t) * I t) =
        -dI * derivWithin I (Icc 0 L) x := by
  obtain ⟨hS, hI, hS₀, -, hI₀, -, hSeq, hIeq, -⟩ := he
  have hs := hS.continuousOn
  have hi := hI.continuousOn
  have intg {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) : IntervalIntegrable f volume 0 x :=
    (hf.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  constructor
  · have ha : ContinuousOn (fun t => Λ + γ t * I t) (Icc 0 L) :=
      continuousOn_const.add (hg.mul hi)
    have hb' : ContinuousOn (fun t => S t + β t * S t * I t) (Icc 0 L) :=
      hs.add ((hb.mul hs).mul hi)
    rw [← intervalIntegral.integral_sub (intg ha) (intg hb')]
    apply integrate_flux hL hS hx hS₀ (ha.sub hb')
    intro t ht
    simp only [Pi.sub_apply, hSeq t ht]
    ring
  · have ha : ContinuousOn (fun t => β t * S t * I t) (Icc 0 L) := (hb.mul hs).mul hi
    have hc : ContinuousOn (fun t => (γ t + η t) * I t) (Icc 0 L) := (hg.add hh).mul hi
    rw [← intervalIntegral.integral_sub (intg ha) (intg hc)]
    exact integrate_flux hL hI hx hI₀ (ha.sub hc) hIeq

private theorem mass_balance {L dS dI Λ : ℝ} {β γ η S I : ℝ → ℝ}
    (hL : 0 < L) (he : IsEndemicEquilibrium L dS dI Λ β γ η S I)
    (hb : ContinuousOn β (Icc 0 L)) (hg : ContinuousOn γ (Icc 0 L))
    (hh : ContinuousOn η (Icc 0 L)) :
    (∫ t in 0..L, S t) + (∫ t in 0..L, η t * I t) = Λ * L := by
  obtain ⟨h₁, h₂⟩ := equilibrium_fluxes hL he hb hg hh (right_mem_Icc.mpr hL.le)
  obtain ⟨hS, hI, -, hSL, -, hIL, -⟩ := he
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) : IntervalIntegrable f volume 0 L :=
    hf.intervalIntegrable_of_Icc hL.le
  have hγI : IntervalIntegrable (fun t => γ t * I t) volume 0 L :=
    hint (hg.mul hI.continuousOn)
  have hηI : IntervalIntegrable (fun t => η t * I t) volume 0 L :=
    hint (hh.mul hI.continuousOn)
  have hβSI : IntervalIntegrable (fun t => β t * S t * I t) volume 0 L :=
    hint ((hb.mul hS.continuousOn).mul hI.continuousOn)
  rw [hSL, mul_zero, intervalIntegral.integral_add intervalIntegrable_const hγI,
    intervalIntegral.integral_add (hint hS.continuousOn) hβSI, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h₁
  simp only [add_mul, hIL, mul_zero, intervalIntegral.integral_add hγI hηI] at h₂
  linarith

private theorem mass_bounds {L dS dI Λ m : ℝ} {β γ η S I : ℝ → ℝ}
    (hL : 0 < L) (hm : 0 < m) (hmη : ∀ x ∈ Icc 0 L, m ≤ η x)
    (he : IsEndemicEquilibrium L dS dI Λ β γ η S I)
    (hb : ContinuousOn β (Icc 0 L)) (hg : ContinuousOn γ (Icc 0 L))
    (hh : ContinuousOn η (Icc 0 L)) :
    (∫ x in 0..L, S x) ≤ Λ * L ∧ (∫ x in 0..L, I x) ≤ Λ * L / m := by
  have hbalance := mass_balance hL he hb hg hh
  obtain ⟨hS, hI, -, -, -, -, -, -, hp⟩ := he
  have hs := intervalIntegral.integral_nonneg (μ := volume) hL.le fun x hx => (hp x hx).1.le
  have hi := intervalIntegral.integral_nonneg (μ := volume) hL.le fun x hx => (hp x hx).2.le
  have hmono : (∫ x in 0..L, m * I x) ≤ ∫ x in 0..L, η x * I x :=
    intervalIntegral.integral_mono_on hL.le
      ((continuousOn_const.mul hI.continuousOn).intervalIntegrable_of_Icc hL.le)
      ((hh.mul hI.continuousOn).intervalIntegrable_of_Icc hL.le)
      fun x hx => mul_le_mul_of_nonneg_right (hmη x hx) (hp x hx).2.le
  rw [intervalIntegral.integral_const_mul] at hmono
  exact ⟨by linarith [mul_nonneg hm.le hi], (le_div_iff₀ hm).mpr (by linarith)⟩

private theorem primitive_sub_bound {L x : ℝ} {f g : ℝ → ℝ} (hx : x ∈ Icc 0 L)
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hf₀ : ∀ t ∈ Icc 0 L, 0 ≤ f t) (hg₀ : ∀ t ∈ Icc 0 L, 0 ≤ g t)
    (heq : (∫ t in 0..L, f t) = ∫ t in 0..L, g t) :
    |(∫ t in 0..x, f t) - (∫ t in 0..x, g t)| ≤ ∫ t in 0..L, f t := by
  have bounds (v : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 L)) (hp : ∀ t ∈ Icc 0 L, 0 ≤ v t) :
      0 ≤ (∫ t in 0..x, v t) ∧ (∫ t in 0..x, v t) ≤ ∫ t in 0..L, v t := by
    refine ⟨intervalIntegral.integral_nonneg hx.1 (fun t ht => hp t ⟨ht.1, ht.2.trans hx.2⟩),
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 ?_
        (hv.intervalIntegrable_of_Icc (hx.1.trans hx.2))⟩
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hp t (Ioc_subset_Icc_self ht)
  obtain ⟨hf₁, hf₂⟩ := bounds f hf hf₀
  obtain ⟨hg₁, hg₂⟩ := bounds g hg hg₀
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem susceptible_deriv_bound {L dS dI Λ M G x : ℝ} {β γ η S I : ℝ → ℝ}
    (hL : 0 < L) (hdS : 0 < dS) (hΛ : 0 ≤ Λ) (hG : 0 ≤ G)
    (hb₀ : ∀ t ∈ Icc 0 L, 0 ≤ β t) (hg₀ : ∀ t ∈ Icc 0 L, 0 ≤ γ t)
    (hgG : ∀ t ∈ Icc 0 L, γ t ≤ G) (hM : (∫ t in 0..L, I t) ≤ M)
    (he : IsEndemicEquilibrium L dS dI Λ β γ η S I)
    (hb : ContinuousOn β (Icc 0 L)) (hg : ContinuousOn γ (Icc 0 L))
    (hh : ContinuousOn η (Icc 0 L)) (hx : x ∈ Icc 0 L) :
    ‖derivWithin S (Icc 0 L) x‖ ≤ (Λ * L + G * M) / dS := by
  let A t := Λ + γ t * I t
  let B t := S t + β t * S t * I t
  have hA : ContinuousOn A (Icc 0 L) := continuousOn_const.add (hg.mul he.2.1.continuousOn)
  have hB : ContinuousOn B (Icc 0 L) :=
    he.1.continuousOn.add ((hb.mul he.1.continuousOn).mul he.2.1.continuousOn)
  have flux := fun {y} (hy : y ∈ Icc 0 L) => (equilibrium_fluxes hL he hb hg hh hy).1
  have total := flux (right_mem_Icc.mpr hL.le)
  have hi := he.2.1.continuousOn
  obtain ⟨-, -, -, hSL, -, -, -, -, hp⟩ := he
  rw [hSL, mul_zero, sub_eq_zero] at total
  have b := primitive_sub_bound (f := A) (g := B) hx hA hB
    (fun t ht => add_nonneg hΛ (mul_nonneg (hg₀ t ht) (hp t ht).2.le))
    (fun t ht => add_nonneg (hp t ht).1.le (mul_nonneg (mul_nonneg (hb₀ t ht) (hp t ht).1.le)
      (hp t ht).2.le)) total
  change |(∫ t in 0..x, Λ + γ t * I t) - ∫ t in 0..x, S t + β t * S t * I t| ≤ _ at b
  rw [flux hx, abs_mul, abs_neg, abs_of_pos hdS] at b
  have hγI : IntervalIntegrable (fun t => γ t * I t) volume 0 L :=
    (hg.mul hi).intervalIntegrable_of_Icc hL.le
  have hmono : (∫ t in 0..L, γ t * I t) ≤ ∫ t in 0..L, G * I t :=
    intervalIntegral.integral_mono_on hL.le hγI
      ((continuousOn_const.mul hi).intervalIntegrable_of_Icc hL.le)
      (fun t ht => mul_le_mul_of_nonneg_right (hgG t ht) (hp t ht).2.le)
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [A, intervalIntegral.integral_add intervalIntegrable_const hγI,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at b
  rw [Real.norm_eq_abs, le_div_iff₀ hdS]
  linarith [mul_le_mul_of_nonneg_left hM hG]

private theorem susceptible_subsequence {L dS Λ : ℝ} {dI : ℕ → ℝ} {β γ η : ℝ → ℝ}
    {S I : ℕ → ℝ → ℝ} (hL : 0 < L) (hdS : 0 < dS) (hΛ : 0 ≤ Λ)
    (hb₀ : ∀ x ∈ Icc 0 L, 0 ≤ β x) (hg₀ : ∀ x ∈ Icc 0 L, 0 ≤ γ x)
    (hh₀ : ∀ x ∈ Icc 0 L, 0 < η x) (hb : ContinuousOn β (Icc 0 L))
    (hg : ContinuousOn γ (Icc 0 L)) (hh : ContinuousOn η (Icc 0 L))
    (he : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → ℝ,
      TendstoUniformlyOn (fun n => S (φ n)) u atTop (Icc 0 L) ∧
      ∃ C : NNReal, LipschitzOnWith C u (Icc 0 L) := by
  have hne := nonempty_Icc.mpr hL.le
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn hne hh
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg
  let M := Λ * L / η y
  let K := (Λ * L + γ z * M) / dS
  have bound := fun n => mass_bounds hL (hh₀ y hy) (fun _ ht => hmin ht) (he n) hb hg hh
  have hd (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 L) : ‖derivWithin (S n) (Icc 0 L) x‖ ≤ K :=
    susceptible_deriv_bound hL hdS hΛ (hg₀ z hz) hb₀ hg₀ (fun _ ht => hmax ht)
      (bound n).2 (he n) hb hg hh hx
  have hD (n : ℕ) := ((he n).1.differentiableOn (by decide : 2 ≠ (0 : WithTop ℕ∞)))
  have hzero := left_mem_Icc.mpr hL.le
  suffices hbase : ∀ n, ‖S n 0‖ ≤ Λ + K * L by
    obtain ⟨φ, hφ, u, hu⟩ :=
      MathlibExt.ArzelaAscoliSequences.exists_subseq_tendstoUniformlyOn_of_hasDerivWithinAt
        S (fun n => derivWithin (S n) (Icc 0 L)) (fun n x hx => (hD n x hx).hasDerivWithinAt)
        ⟨K, hd⟩ 0 hzero ⟨_, hbase⟩
    refine ⟨φ, hφ, u, hu, K.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    apply le_of_tendsto ((hu.tendsto_at hx).dist (hu.tendsto_at hy))
    apply Eventually.of_forall
    intro n
    have hlip := (convex_Icc 0 L).lipschitzOnWith_of_nnNorm_derivWithin_le (C := K.toNNReal)
      (hD (φ n)) (fun t ht => NNReal.coe_le_coe.mp ((hd (φ n) t ht).trans (Real.le_coe_toNNReal K)))
    exact hlip.dist_le_mul x hx y hy
  intro n
  have hs := (he n).1.continuousOn
  obtain ⟨p, hp, hlow⟩ := isCompact_Icc.exists_isMinOn hne hs
  have hav : (∫ _t in 0..L, S n p) ≤ ∫ t in 0..L, S n t :=
    intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
      (hs.intervalIntegrable_of_Icc hL.le) (fun _ ht => hlow ht)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hav
  have hpΛ : S n p ≤ Λ := by nlinarith [(bound n).1]
  have diff := (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hD n x hx).hasDerivWithinAt) (hd n) hp hzero
  have hK := (norm_nonneg _).trans (hd n 0 hzero)
  have hS₀ := ((he n).2.2.2.2.2.2.2.2 0 hzero).1
  rw [Real.norm_eq_abs, abs_of_pos hS₀]
  simp only [Real.norm_eq_abs, zero_sub, abs_neg, abs_of_nonneg hp.1] at diff
  linarith [le_abs_self (S n 0 - S n p), mul_le_mul_of_nonneg_left hp.2 hK]

-- Any lower bound for the potential on [a,b] is at most the first Dirichlet eigenvalue times d.
private theorem interval_eigenvalue_bound {a b d k : ℝ} {v : ℝ → ℝ} (hab : a < b)
    (hd : 0 < d) (hv : ContDiffOn ℝ 2 v (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < v x)
    (hode : ∀ x ∈ Ioo a b, k * v x ≤ -d * deriv (deriv v) x) :
    k ≤ d * (Real.pi / (b - a)) ^ 2 := by
  let w := Real.pi / (b - a)
  have hw : 0 < w := div_pos Real.pi_pos (sub_pos.mpr hab)
  let θ (x : ℝ) := w * (x - a)
  have hθ (x : ℝ) : HasDerivAt θ w x := by
    simpa [θ] using (((hasDerivAt_id x).sub_const a).const_mul w)
  let g := derivWithin v (Icc a b)
  have hg : ContDiffOn ℝ 1 g (Icc a b) := hv.derivWithin (uniqueDiffOn_Icc hab) (by decide)
  let W x := g x * Real.sin (θ x) - v x * (w * Real.cos (θ x))
  have hW : ContinuousOn W (Icc a b) := by
    have ht : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hθ x).continuousAt
    exact (hg.continuousOn.mul (Real.continuous_sin.comp ht).continuousOn).sub
      (hv.continuousOn.mul (continuousOn_const.mul (Real.continuous_cos.comp ht).continuousOn))
  have hdiff (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt W
      ((deriv (deriv v) x + w ^ 2 * v x) * Real.sin (θ x)) x := by
    have hne := Icc_mem_nhds hx.1 hx.2
    have hx' := Ioo_subset_Icc_self hx
    have hloc : g =ᶠ[𝓝 x] deriv v := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have h1 := ((hv.differentiableOn (by decide) x hx').hasDerivWithinAt.hasDerivAt hne)
    have h2 := ((hg.differentiableOn (by decide) x hx').differentiableAt hne).hasDerivAt
    rw [← hloc.deriv_eq]
    convert (h2.mul (hθ x).sin).sub (h1.mul ((hθ x).cos.const_mul w)) using 1
    dsimp [W, g]
    ring
  by_contra! hbad
  have hh : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hW
      (f' := fun x => (deriv (deriv v) x + w ^ 2 * v x) * Real.sin (θ x))
    · simpa only [interior_Icc] using fun x hx => (hdiff x hx).hasDerivWithinAt (s := Ioo a b)
    rw [interior_Icc]
    intro x hx
    have hθb : w * (b - a) = Real.pi := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hw.le (sub_nonneg.mpr hx.1.le))
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.le a) hw.le).trans hθb.le)
    apply mul_nonpos_of_nonpos_of_nonneg _ hsin
    by_contra! hpos
    change d * w ^ 2 < k at hbad
    nlinarith [mul_lt_mul_of_pos_right hbad (hp x (Ioo_subset_Icc_self hx)), hode x hx,
      mul_pos hd hpos]
  have hend := hh (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hθb : θ b = Real.pi := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  simp [W, hθb, θ] at hend
  nlinarith [mul_pos (hp a (left_mem_Icc.mpr hab.le)) hw,
    mul_pos (hp b (right_mem_Icc.mpr hab.le)) hw]

private theorem limit_le_risk {L dS Λ : ℝ} {dI : ℕ → ℝ} {β γ η u : ℝ → ℝ}
    {S I : ℕ → ℝ → ℝ} (hL : 0 < L) (hd : ∀ n, 0 < dI n) (hdlim : Tendsto dI atTop (𝓝 0))
    (hb₀ : ∀ x ∈ Icc 0 L, 0 < β x) (hb : ContinuousOn β (Icc 0 L))
    (hg : ContinuousOn γ (Icc 0 L)) (hh : ContinuousOn η (Icc 0 L))
    (he : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n))
    (hu : TendstoUniformlyOn S u atTop (Icc 0 L)) : ∀ x ∈ Icc 0 L, u x ≤ riskFunction β γ η x := by
  have hc := hu.continuousOn (Frequently.of_forall fun n => (he n).1.continuousOn)
  let h := riskFunction β γ η
  have hhc : ContinuousOn h (Icc 0 L) := (hg.add hh).div hb fun x hx => (hb₀ x hx).ne'
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hb
  suffices hinner : ∀ x ∈ Ioo 0 L, u x ≤ h x by
    simpa only [closure_Ioo hL.ne] using
      (le_on_closure hinner (by simpa [closure_Ioo hL.ne] using hc)
        (by simpa [closure_Ioo hL.ne] using hhc) : ∀ x ∈ closure (Ioo 0 L), u x ≤ h x)
  intro x hx
  by_contra! hn
  let ε := (u x - h x) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hn) (by norm_num)
  have heps : 2 * ε < u x - h x := by dsimp [ε]; linarith
  have hnb : {t | 2 * ε < u t - h t} ∈ 𝓝 x :=
    ((hc.sub hhc).continuousAt (Icc_mem_nhds hx.1 hx.2)).tendsto (Ioi_mem_nhds heps)
  obtain ⟨a, b, hxab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hx) hnb)
  have hab := hxab.1.trans hxab.2
  have hi : Ioo a b ⊆ Ioo 0 L := fun t ht => (hsub ht).1
  have hcc : Icc a b ⊆ Icc 0 L := by
    simpa [closure_Ioo hab.ne, closure_Ioo hL.ne] using closure_mono hi
  have hpos := mul_pos (hb₀ p hp) hε
  have ht : Tendsto (fun n => dI n * (Real.pi / (b - a)) ^ 2) atTop (𝓝 0) := by
    simpa using hdlim.mul_const ((Real.pi / (b - a)) ^ 2)
  have hsmall' : ∀ᶠ n in atTop, dI n * (Real.pi / (b - a)) ^ 2 < β p * ε :=
    ht (Iio_mem_nhds hpos)
  obtain ⟨n, hsmall, hnear⟩ := (hsmall'.and
    (Metric.tendstoUniformlyOn_iff.mp hu ε hε)).exists
  have test := interval_eigenvalue_bound (d := dI n) (k := β p * ε) hab (hd n)
    ((he n).2.1.mono hcc) (fun t ht => ((he n).2.2.2.2.2.2.2.2 t (hcc ht)).2)
  apply (not_le.mpr hsmall) (test ?_)
  intro t hti
  have htcc := hcc (Ioo_subset_Icc_self hti)
  have h1 := (hsub hti).2
  change 2 * ε < u t - h t at h1
  have h2 := hnear t htcc
  rw [Real.dist_eq, abs_lt] at h2
  have h3 : ε ≤ S n t - h t := by linarith [h2.1, h2.2]
  have heq := (he n).2.2.2.2.2.2.2.1 t (hi hti)
  have hhβ : h t * β t = γ t + η t := div_mul_cancel₀ _ (hb₀ t htcc).ne'
  rw [heq]
  have hcoef : β p * ε ≤ β t * (S n t - h t) := mul_le_mul (hmin htcc) h3 hε.le (hb₀ t htcc).le
  have hi₀ := ((he n).2.2.2.2.2.2.2.2 t htcc).2
  calc β p * ε * I n t ≤ (β t * (S n t - h t)) * I n t :=
        mul_le_mul_of_nonneg_right hcoef hi₀.le
    _ = _ := by rw [← hhβ]; ring

private theorem signed_pairing_error {L M : ℝ} {S I : ℕ → ℝ → ℝ} {u g : ℝ → ℝ}
    (hL : 0 < L) (hu : TendstoUniformlyOn S u atTop (Icc 0 L))
    (hS : ∀ n, ContinuousOn (S n) (Icc 0 L)) (hI : ∀ n, ContinuousOn (I n) (Icc 0 L))
    (hI₀ : ∀ n x, x ∈ Icc 0 L → 0 ≤ I n x) (hM : ∀ n, (∫ t in 0..L, I n t) ≤ M)
    (hg : ContinuousOn g (Icc 0 L)) :
    Tendsto (fun n => ∫ x in Ioo 0 L, I n x * g x * (S n x - u x)) atTop (𝓝 0) := by
  have hM₀ := (intervalIntegral.integral_nonneg hL.le (hI₀ 0)).trans (hM 0)
  have hc := hu.continuousOn (Frequently.of_forall hS)
  obtain ⟨y, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hg.abs
  let C := |g y| + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) :=
    hf.intervalIntegrable_of_Icc (μ := volume) hL.le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (C * (M + 1))
  have hδ : 0 < δ := div_pos hε (mul_pos hC (by linarith))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
  rw [Real.dist_eq, sub_zero, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le]
  apply (intervalIntegral.abs_integral_le_integral_abs hL.le).trans_lt
  have hmono : (∫ x in 0..L, |I n x * g x * (S n x - u x)|) ≤ ∫ x in 0..L, (δ * C) * I n x := by
    apply intervalIntegral.integral_mono_on hL.le (hint ((((hI n).mul hg).mul ((hS n).sub hc)).abs))
      (hint (continuousOn_const.mul (hI n)))
    intro x hx
    change |I n x * g x * (S n x - u x)| ≤ (δ * C) * I n x
    rw [abs_mul, abs_mul, abs_of_nonneg (hI₀ n x hx), mul_comm (δ * C), mul_assoc, mul_comm δ]
    have hg' : |g x| ≤ C := (show |g x| ≤ |g y| from hmax hx).trans (by dsimp [C]; linarith)
    have he : |S n x - u x| ≤ δ := by simpa [Real.dist_eq, abs_sub_comm] using (hn x hx).le
    exact mul_le_mul_of_nonneg_left (mul_le_mul hg' he (abs_nonneg _) hC.le) (hI₀ n x hx)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hδM : δ * (C * (M + 1)) = ε := div_mul_cancel₀ _ (mul_pos hC (by linarith)).ne'
  apply hmono.trans_lt
  nlinarith [mul_le_mul_of_nonneg_left (hM n) (mul_nonneg hδ.le hC.le), mul_pos hδ hC]

private theorem contact_integral {L dS Λ M : ℝ} {dI : ℕ → ℝ} {β γ η u : ℝ → ℝ}
    {S I : ℕ → ℝ → ℝ} {μ : Measure ℝ} (hL : 0 < L)
    (hb : ContinuousOn β (Icc 0 L)) (hg : ContinuousOn γ (Icc 0 L))
    (hh : ContinuousOn η (Icc 0 L))
    (he : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n))
    (hu : TendstoUniformlyOn S u atTop (Icc 0 L)) (hM : ∀ n, (∫ t in 0..L, I n t) ≤ M)
    (hμ : ∀ ζ : ℝ → ℝ, ContinuousOn ζ (Icc 0 L) → Tendsto
      (fun n => ∫ x in Ioo 0 L, I n x * ζ x) atTop (𝓝 (∫ x in Icc 0 L, ζ x ∂μ))) :
    (∫ x in Icc 0 L, (γ x + η x - β x * u x) ∂μ) = 0 := by
  let q x := γ x + η x - β x * u x
  have hS n := (he n).1.continuousOn
  have hI n := (he n).2.1.continuousOn
  have hc := hu.continuousOn (Frequently.of_forall hS)
  have hq : ContinuousOn q (Icc 0 L) := (hg.add hh).sub (hb.mul hc)
  have herr := signed_pairing_error hL hu hS hI
    (fun n x hx => ((he n).2.2.2.2.2.2.2.2 x hx).2.le) hM hb
  apply tendsto_nhds_unique (hμ q hq) (herr.congr fun n => ?_)
  simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have heq := (equilibrium_fluxes hL (he n) hb hg hh (right_mem_Icc.mpr hL.le)).2
  rw [(he n).2.2.2.2.2.1, mul_zero] at heq
  have hA : IntervalIntegrable (fun x => β x * S n x * I n x) volume 0 L :=
    (((hb.mul (hS n)).mul (hI n))).intervalIntegrable_of_Icc hL.le
  have hB : IntervalIntegrable (fun x => (γ x + η x) * I n x) volume 0 L :=
    ((hg.add hh).mul (hI n)).intervalIntegrable_of_Icc hL.le
  have hC : IntervalIntegrable (fun x => β x * u x * I n x) volume 0 L :=
    (((hb.mul hc).mul (hI n))).intervalIntegrable_of_Icc hL.le
  calc (∫ x in 0..L, I n x * β x * (S n x - u x)) =
      (∫ x in 0..L, β x * S n x * I n x) - ∫ x in 0..L, β x * u x * I n x := by
        rw [← intervalIntegral.integral_sub hA hC]
        apply intervalIntegral.integral_congr
        intro x _
        ring
    _ = (∫ x in 0..L, (γ x + η x) * I n x) - ∫ x in 0..L, β x * u x * I n x := by linarith
    _ = _ := by
      rw [← intervalIntegral.integral_sub hB hC]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [q]
      ring

private theorem contact_support {L : ℝ} {β γ η u : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hb : ContinuousOn β (Icc 0 L)) (hg : ContinuousOn γ (Icc 0 L))
    (hh : ContinuousOn η (Icc 0 L)) (hu : ContinuousOn u (Icc 0 L)) (hb₀ : ∀ x ∈ Icc 0 L, 0 < β x)
    (hle : ∀ x ∈ Icc 0 L, u x ≤ riskFunction β γ η x)
    (hz : (∫ x in Icc 0 L, (γ x + η x - β x * u x) ∂μ) = 0) :
    μ {x ∈ Icc 0 L | u x ≠ riskFunction β γ η x} = 0 := by
  let q x := γ x + η x - β x * u x
  have hq : ContinuousOn q (Icc 0 L) := (hg.add hh).sub (hb.mul hu)
  have hn : 0 ≤ᵐ[μ.restrict (Icc 0 L)] q := by
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Icc] with x hx
    have hx' := (le_div_iff₀ (hb₀ x hx)).mp (hle x hx)
    change 0 ≤ γ x + η x - β x * u x
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn (hq.integrableOn_compact isCompact_Icc)).mp hz
  have ht : ∀ᵐ x ∂μ, ¬(x ∈ Icc 0 L ∧ u x ≠ riskFunction β γ η x) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with x hx
    rintro ⟨hx', hne⟩
    apply hne ((eq_div_iff (hb₀ x hx').ne').mpr ?_)
    have : γ x + η x - β x * u x = 0 := hx hx'
    linarith
  simpa only [ae_iff, not_not] using ht

private theorem positive_contact_mass {L dS Λ : ℝ} {dI : ℕ → ℝ} {β γ η u : ℝ → ℝ}
    {S I : ℕ → ℝ → ℝ} {μ : Measure ℝ} (hL : 0 < L) (hb : ContinuousOn β (Icc 0 L))
    (hg : ContinuousOn γ (Icc 0 L)) (hh : ContinuousOn η (Icc 0 L))
    (he : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n))
    (hu : TendstoUniformlyOn S u atTop (Icc 0 L)) (hc₀ : ∀ x ∈ Icc 0 L, u x < Λ)
    (hsupp : μ {x ∈ Icc 0 L | u x ≠ riskFunction β γ η x} = 0)
    (hμ : Tendsto (fun n => ∫ x in Ioo 0 L, I n x * η x) atTop (𝓝 (∫ x in Icc 0 L, η x ∂μ))) :
    0 < μ {x ∈ Icc 0 L | u x = riskFunction β γ η x} := by
  have hc := hu.continuousOn (Frequently.of_forall fun n => (he n).1.continuousOn)
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hc
  let δ := (Λ - u y) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr (hc₀ y hy)) (by norm_num)
  have hpos : δ * L ≤ ∫ x in Icc 0 L, η x ∂μ := by
    apply ge_of_tendsto hμ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
    have htotal := mass_balance hL (he n) hb hg hh
    have hint : (∫ x in 0..L, S n x) ≤ ∫ _x in 0..L, u y + δ := by
      apply intervalIntegral.integral_mono_on hL.le ((he n).1.continuousOn.intervalIntegrable_of_Icc
        hL.le) intervalIntegrable_const
      intro t ht
      have hclose := hn t ht
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [hclose.1, (show u t ≤ u y from hmax ht)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
    simp_rw [mul_comm (I n _) (η _)]
    dsimp [δ] at hint ⊢
    linarith
  by_contra! hempty
  have hnull : μ (Icc 0 L) = 0 := by
    apply measure_mono_null (t := {x ∈ Icc 0 L | u x = riskFunction β γ η x} ∪
      {x ∈ Icc 0 L | u x ≠ riskFunction β γ η x}) (fun x hx => ?_)
      (measure_union_null (nonpos_iff_eq_zero.mp hempty) hsupp)
    by_cases h : u x = riskFunction β γ η x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  rw [setIntegral_measure_zero _ hnull] at hpos
  exact (mul_pos hδ hL).not_ge hpos

private theorem weakDeriv_of_ac {L : ℝ} {u : ℝ → ℝ} (hL : 0 ≤ L)
    (hu : AbsolutelyContinuousOnInterval u 0 L) : IsWeakDeriv1D L u (deriv u) := by
  intro ζ hζ _ hs
  have hz (x : ℝ) (hx : x ∉ Ioo 0 L) : ζ x = 0 := by
    by_contra hn
    exact hx (hs (subset_tsupport ζ (show x ∈ Function.support ζ from hn)))
  have ha : AbsolutelyContinuousOnInterval ζ 0 L :=
    (hζ.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have h := hu.integral_mul_deriv_eq_deriv_mul ha
  rw [hz L (by simp), hz 0 (by simp)] at h
  simpa only [mul_zero, sub_self, zero_sub, intervalIntegral.integral_of_le hL,
    integral_Ioc_eq_integral_Ioo] using h

private theorem memW12_of_lipschitz {L : ℝ} {u : ℝ → ℝ} {K : NNReal} (hL : 0 < L)
    (hu : LipschitzOnWith K u (Icc 0 L)) : MemW12 L u := by
  have hc := hu.continuousOn
  obtain ⟨y, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hc.norm
  have hmem : ∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 L), x ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
  refine ⟨MemLp.of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ‖u y‖ (hmem.mono fun x hx => hmax (Ioo_subset_Icc_self hx)), deriv u, ?_, ?_⟩
  · apply MemLp.of_bound (measurable_deriv u).aestronglyMeasurable (K : ℝ)
    exact hmem.mono fun x hx => norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hu
  · apply weakDeriv_of_ac hL.le
    exact (uIcc_of_le hL.le ▸ hu : LipschitzOnWith K u (uIcc 0 L)).absolutelyContinuousOnInterval

private theorem finiteMeasure_subsequence {L : ℝ} (hL : 0 ≤ L) (ν : ℕ → FiniteMeasure (Icc 0 L))
    (M : ℝ≥0) (hm : ∀ n, (ν n).mass ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : FiniteMeasure (Icc 0 L),
      Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  let instNonemptyIcc : Nonempty (Icc 0 L) := ⟨⟨0, left_mem_Icc.mpr hL⟩⟩
  obtain ⟨m, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := 0) (b := M)).tendsto_subseq
    (x := fun n => (ν n).mass) (fun n => ⟨zero_le, hm n⟩)
  obtain ⟨ρ, -, ψ, hψ, hρ⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (ν (φ k)).normalize) (fun _ => mem_univ _)
  refine ⟨φ ∘ ψ, hφ.comp hψ, m • ρ.toFiniteMeasure, ?_⟩
  have ht := (hlim.comp hψ.tendsto_atTop).smul
    (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hρ)
  exact ht.congr fun k => (ν (φ (ψ k))).self_eq_mass_smul_normalize.symm

private theorem density_on_interval {L : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 L))
    (hp : ∀ x ∈ Icc 0 L, 0 ≤ f x) :
    ∃ ν : FiniteMeasure (Icc 0 L), (ν.mass : ENNReal) = ENNReal.ofReal (∫ x in Icc 0 L, f x) ∧
      ∀ ζ : ℝ → ℝ, (∫ x : Icc 0 L, ζ x ∂(ν : Measure (Icc 0 L))) =
        ∫ x in Ioo 0 L, f x * ζ x := by
  let base := Measure.comap ((↑) : Icc 0 L → ℝ) volume
  let F (x : Icc 0 L) := f x
  have hc' : Continuous F := hc.domRestrict
  have hnn : ∀ x, 0 ≤ F x := fun x => hp _ x.2
  have hint : Integrable F base := (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
    (hc.integrableOn_compact isCompact_Icc)
  have hmass := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  have htop : (∫⁻ x, ENNReal.ofReal (F x) ∂base) ≠ ⊤ := by rw [← hmass]; exact ENNReal.ofReal_ne_top
  let ν : FiniteMeasure (Icc 0 L) := ⟨base.withDensity (fun x => .ofReal (F x)),
    isFiniteMeasure_withDensity htop⟩
  refine ⟨ν, ?_, fun ζ => ?_⟩
  · rw [FiniteMeasure.ennreal_mass]
    change base.withDensity _ univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hmass]
    exact congrArg ENNReal.ofReal (integral_subtype_comap measurableSet_Icc f)
  · change (∫ x, ζ x.val ∂base.withDensity (fun x => .ofReal (F x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (hc'.measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
    exact (integral_subtype_comap measurableSet_Icc (fun x => f x * ζ x)).trans
      integral_Icc_eq_integral_Ioo

private theorem measure_subsequence {L M : ℝ} {f : ℕ → ℝ → ℝ} (hL : 0 ≤ L)
    (hc : ∀ n, ContinuousOn (f n) (Icc 0 L)) (hp : ∀ n x, x ∈ Icc 0 L → 0 ≤ f n x)
    (hm : ∀ n, (∫ x in 0..L, f n x) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Icc 0 L)ᶜ = 0 ∧
      ∀ ζ : ℝ → ℝ, ContinuousOn ζ (Icc 0 L) → Tendsto
        (fun n => ∫ x in Ioo 0 L, f (φ n) x * ζ x) atTop (𝓝 (∫ x in Icc 0 L, ζ x ∂μ)) := by
  choose ν hmass ht using fun n => density_on_interval (hc n) (hp n)
  have hb (n : ℕ) : (ν n).mass ≤ M.toNNReal := by
    apply ENNReal.coe_le_coe.mp
    rw [hmass]
    apply ENNReal.ofReal_le_ofReal (q := M)
    simpa only [intervalIntegral.integral_of_le hL, integral_Icc_eq_integral_Ioc] using hm n
  obtain ⟨φ, hφ, m, hlim⟩ := finiteMeasure_subsequence hL ν _ hb
  let μ := Measure.map ((↑) : Icc 0 L → ℝ) (m : Measure (Icc 0 L))
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := 0) (b := L))
  have hs : μ (Icc 0 L)ᶜ = 0 := by simp [μ, hemb.map_apply]
  refine ⟨φ, hφ, μ, inferInstanceAs (IsFiniteMeasure (Measure.map _ _)), hs, fun ζ hζ => ?_⟩
  have hrest : μ.restrict (Icc 0 L) = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
  rw [hrest, hemb.integral_map]
  let Z : Icc 0 L →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hζ.domRestrict⟩
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim Z).congr fun n => ht (φ n) ζ

private theorem compact_contact_limit {L dS Λ : ℝ} {dI : ℕ → ℝ} {β γ η : ℝ → ℝ}
    {S I : ℕ → ℝ → ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (hdS : 0 < dS)
    (hβpos : ∀ x ∈ Icc 0 L, 0 < β x) (hγpos : ∀ x ∈ Icc 0 L, 0 < γ x)
    (hηpos : ∀ x ∈ Icc 0 L, 0 < η x) (hb : ContinuousOn β (Icc 0 L))
    (hg : ContinuousOn γ (Icc 0 L)) (hh : ContinuousOn η (Icc 0 L))
    (hΛh : ∀ x ∈ Icc 0 L, riskFunction β γ η x < Λ) (hd : ∀ n, 0 < dI n)
    (hdlim : Tendsto dI atTop (𝓝 0))
    (he : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (u : ℝ → ℝ) (μ : Measure ℝ),
      IsFiniteMeasure μ ∧ μ (Icc 0 L)ᶜ = 0 ∧ MemW12 L u ∧
      TendstoUniformlyOn (S ∘ φ) u atTop (Icc 0 L) ∧
      (∀ ζ : ℝ → ℝ, ContinuousOn ζ (Icc 0 L) →
        Tendsto (fun n => ∫ x in Ioo 0 L, I (φ n) x * ζ x) atTop (𝓝 (∫ x in Icc 0 L, ζ x ∂μ))) ∧
      μ {x ∈ Icc 0 L | u x ≠ riskFunction β γ η x} = 0 ∧
      0 < μ {x ∈ Icc 0 L | u x = riskFunction β γ η x} ∧
      ContinuousOn u (Icc 0 L) ∧ (∀ x ∈ Icc 0 L, u x ≤ riskFunction β γ η x) ∧
      ∃ K : NNReal, LipschitzOnWith K u (Icc 0 L) := by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hh
  have bound n := (mass_bounds hL (hηpos y hy) (fun _ ht => hmin ht) (he n) hb hg hh).2
  obtain ⟨ρ, hρ, u, hu, K, hK⟩ := susceptible_subsequence hL hdS hΛ.le
    (fun x hx => (hβpos x hx).le) (fun x hx => (hγpos x hx).le) hηpos hb hg hh he
  obtain ⟨ψ, hψ, μ, hm, hs, hμ⟩ := measure_subsequence (f := I ∘ ρ) hL.le
    (fun n => (he (ρ n)).2.1.continuousOn) (fun n x hx => ((he (ρ n)).2.2.2.2.2.2.2.2 x hx).2.le)
    (fun n => bound (ρ n))
  let φ := ρ ∘ ψ
  have hφ := hρ.comp hψ
  have he' (n : ℕ) := he (φ n)
  have hu' : TendstoUniformlyOn (S ∘ φ) u atTop (Icc 0 L) :=
    fun V hV => hψ.tendsto_atTop.eventually (hu V hV)
  have hle := limit_le_risk hL (fun n => hd (φ n)) (hdlim.comp hφ.tendsto_atTop) hβpos hb hg hh
    (I := I ∘ φ) he' hu'
  have hz := contact_integral hL hb hg hh (I := I ∘ φ) he' hu' (fun n => bound (φ n)) hμ
  have hsupport := contact_support hb hg hh hK.continuousOn hβpos hle hz
  exact ⟨φ, hφ, u, μ, hm, hs, memW12_of_lipschitz hL hK, hu', hμ, hsupport,
    positive_contact_mass hL hb hg hh (I := I ∘ φ) he' hu'
      (fun x hx => (hle x hx).trans_lt (hΛh x hx))
      hsupport (hμ η hh), hK.continuousOn, hle, K, hK⟩

-- A smooth test of integral zero has a primitive supported strictly inside the same interval.
private theorem integrate_zero_mean_test {L : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport f) (hs : tsupport f ⊆ Ioo 0 L) (hz : (∫ t, f t) = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ioo 0 L ∧ deriv F = f := by
  by_cases hn : (tsupport f).Nonempty
  · obtain ⟨a, ha⟩ := hcomp.exists_isLeast hn
    obtain ⟨b, hb⟩ := hcomp.exists_isGreatest hn
    have ha₀ := (hs ha.1).1
    have hbL := (hs hb.1).2
    have hbound : Function.support f ⊆ Icc a b := fun t ht =>
      ⟨ha.2 (subset_tsupport _ ht), hb.2 (subset_tsupport _ ht)⟩
    let F x := ∫ t in 0..x, f t
    have hD (t : ℝ) : HasDerivAt F (f t) t :=
      (hf.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hder : deriv F = f := funext fun t => (hD t).deriv
    have hsc : Function.support F ⊆ Icc a b := by
      intro x hx
      by_contra hnot
      apply hx
      change (∫ t in 0..x, f t) = 0
      rcases not_and_or.mp hnot with h | h
      · apply intervalIntegral.integral_zero_ae
        apply Eventually.of_forall
        intro t ht
        apply Function.notMem_support.mp
        intro hmem
        exact (not_lt_of_ge (hbound hmem).1) (lt_of_le_of_lt ht.2 (max_lt ha₀ (lt_of_not_ge h)))
      · have hbx : b < x := lt_of_not_ge h
        have hx₀ : 0 ≤ x := (ha₀.trans_le (hb.2 ha.1)).le.trans hbx.le
        rw [intervalIntegral.integral_of_le hx₀,
          setIntegral_eq_integral_of_forall_compl_eq_zero, hz]
        intro t ht
        exact Function.notMem_support.mp (fun hmem => ht
          ⟨ha₀.trans_le (hbound hmem).1, (hbound hmem).2.trans hbx.le⟩)
    have hcl : tsupport F ⊆ Icc a b := closure_minimal hsc isClosed_Icc
    refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, hder ▸ hf⟩,
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hcl,
      fun t ht => ⟨ha₀.trans_le (hcl ht).1, (hcl ht).2.trans_lt hbL⟩, hder⟩
  · have heq : f = 0 := funext fun t =>
      Function.notMem_support.mp (fun ht => hn ⟨t, subset_tsupport _ ht⟩)
    subst f
    exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp⟩

private theorem constant_of_weakDeriv_zero {L : ℝ} {v : ℝ → ℝ} (hL : 0 < L)
    (hc : ContinuousOn v (Icc 0 L)) (hv : IsWeakDeriv1D L v 0) :
    ∃ c : ℝ, ∀ x ∈ Icc 0 L, v x = c := by
  let bump : ContDiffBump (L / 2) := ⟨L / 8, L / 4, by positivity, by linarith⟩
  let B := bump.normed volume
  have hB : ContDiff ℝ ∞ B := bump.contDiff_normed
  have hsB : tsupport B ⊆ Ioo 0 L := by
    rw [show tsupport B = _ from bump.tsupport_normed_eq]
    intro x hx
    change dist x (L / 2) ≤ L / 4 at hx
    rw [Real.dist_eq, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let c := ∫ x in Ioo 0 L, v x * B x
  let m := volume.restrict (Ioo 0 L)
  have hint {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 L)) : Integrable f m :=
    (h.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ho : ContinuousOn (fun x => v x - c) (Icc 0 L) := hc.sub continuousOn_const
  have he : ∀ᵐ x ∂m, x ∈ Ioo 0 L → v x - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hint ho).locallyIntegrable.locallyIntegrableOn _)
    intro f hf hfc hfs
    let k := ∫ x, f x
    let g x := f x - k * B x
    have hg : ContDiff ℝ ∞ g := hf.sub (contDiff_const.mul hB)
    have hsub : tsupport g ⊆ tsupport f ∪ tsupport B :=
      (tsupport_sub f (fun x => k * B x)).trans
        (union_subset_union_right _ tsupport_mul_subset_right)
    have hgc : HasCompactSupport g := (hfc.union bump.hasCompactSupport_normed).of_isClosed_subset
      (isClosed_tsupport _) hsub
    have hgs := hsub.trans (union_subset hfs hsB)
    have hgi : (∫ x, g x) = 0 := by
      rw [show (∫ x, g x) = _ from integral_sub (hf.continuous.integrable_of_hasCompactSupport hfc)
        (bump.integrable_normed.const_mul k), integral_const_mul, bump.integral_normed, mul_one]
      exact sub_self _
    obtain ⟨F, hF, hFc, hFs, hD⟩ := integrate_zero_mean_test hg hgc hgs hgi
    have H := hv F hF hFc hFs
    simp only [hD, Pi.zero_apply, zero_mul, integral_zero, neg_zero] at H
    have hfk : (∫ x, f x ∂m) = k := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hfs h)))
    have hVF : Integrable (fun x => v x * f x) m := hint (hc.mul hf.continuous.continuousOn)
    have hKB : Integrable (fun x => k * (v x * B x)) m :=
      hint (continuousOn_const.mul (hc.mul hB.continuous.continuousOn))
    have hCF : Integrable (fun x => c * f x) m :=
      hint (continuousOn_const.mul hf.continuous.continuousOn)
    have hprod : (∫ x, v x * f x ∂m) - k * c = 0 := by
      rw [← H, ← integral_const_mul]
      change (∫ x, v x * f x ∂m) - (∫ x, k * (v x * B x) ∂m) = _
      rw [← integral_sub hVF hKB]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp [g]
      ring
    calc (∫ x, f x • (v x - c) ∂m) = (∫ x, v x * f x ∂m) - (∫ x, c * f x ∂m) := by
          rw [← integral_sub hVF hCF]
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring
      _ = 0 := by rw [integral_const_mul, hfk]; linarith
  have hae : v =ᵐ[m] (fun _ => c) := by
    filter_upwards [he, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := L))]
      with t ht ht' using sub_eq_zero.mp (ht ht')
  have heq : EqOn v (fun _ => c) (Icc 0 L) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ := volume) hL.ne _ hc continuousOn_const
    change v =ᵐ[volume.restrict (Ioo 0 L)] _ at hae
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae
  exact ⟨c, fun _ hx => heq hx⟩

-- Subtract the primitive of the weak derivative to identify the continuous representative.
private theorem ac_of_continuous_weakDeriv {L : ℝ} {u g : ℝ → ℝ} (hL : 0 < L)
    (hc : ContinuousOn u (Icc 0 L)) (hg : MemLp g 2 (volume.restrict (Ioo 0 L)))
    (hw : IsWeakDeriv1D L u g) : AbsolutelyContinuousOnInterval u 0 L ∧
      deriv u =ᵐ[volume.restrict (Ioo 0 L)] g := by
  let P x := ∫ t in 0..x, g t
  have hi : IntervalIntegrable g volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
    (hg.integrable (by norm_num))
  have h0 : 0 ∈ uIcc 0 L := left_mem_uIcc
  have hP : AbsolutelyContinuousOnInterval P 0 L :=
    hi.absolutelyContinuousOnInterval_intervalIntegral h0
  have hPc : ContinuousOn P (Icc 0 L) := by simpa [uIcc_of_le hL.le] using hP.continuousOn
  have hD : ∀ᵐ x ∂volume.restrict (Ioo 0 L), HasDerivAt P (g x) x := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx ht
    exact hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self ht) 0 h0
  have hweak : IsWeakDeriv1D L (u - P) 0 := by
    intro f hf _ hs
    have hf₀ (x : ℝ) (hx : x ∉ Ioo 0 L) : f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    have haf :=
      (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
      (a := (0 : ℝ)) (b := L)
    have integ := hP.integral_mul_deriv_eq_deriv_mul haf
    simp only [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
      hf₀ 0 (by simp), hf₀ L (by simp), mul_zero, sub_self, zero_sub] at integ
    have hdint : (∫ x in Ioo 0 L, deriv P x * f x) = ∫ x in Ioo 0 L, g x * f x :=
      integral_congr_ae (hD.mono fun x hx => congrArg (· * f x) hx.deriv)
    have hf' : Continuous (deriv f) := hf.continuous_deriv (by decide)
    have hInt (v : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 L)) :
        IntegrableOn (fun x => v x * deriv f x) (Ioo 0 L) :=
      ((hv.mul hf'.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    simp only [Pi.sub_apply, sub_mul, integral_sub (hInt u hc) (hInt P hPc),
      hw f hf ‹HasCompactSupport f› hs, integ, hdint, sub_self, Pi.zero_apply, zero_mul,
      integral_zero, neg_zero]
  obtain ⟨c, heq⟩ := constant_of_weakDeriv_zero hL (hc.sub hPc) hweak
  have hE : EqOn (fun x => P x + c) u (Icc 0 L) := fun x hx => by
    have : u x - P x = c := heq x hx
    linarith
  constructor
  · have hconst : ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc 0 L) := contDiffOn_const
    refine (hP.add hconst.absolutelyContinuousOnInterval).congr ?_
    rw [uIcc_of_le hL.le]
    exact hE
  · filter_upwards [hD, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hdx hx
    exact ((hdx.add_const c).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) (fun t ht => (hE ht).symm))).deriv

private theorem equilibrium_test {L dS dI Λ : ℝ} {β γ η S I ζ Dζ : ℝ → ℝ} (hL : 0 < L)
    (he : IsEndemicEquilibrium L dS dI Λ β γ η S I)
    (hc : ContinuousOn ζ (Icc 0 L)) (hD : MemLp Dζ 2 (volume.restrict (Ioo 0 L)))
    (hw : IsWeakDeriv1D L ζ Dζ) :
    dS * (∫ x in Ioo 0 L, derivWithin S (Icc 0 L) x * Dζ x) =
      ∫ x in Ioo 0 L, (Λ - S x - β x * S x * I x + γ x * I x) * ζ x := by
  obtain ⟨ha, hae⟩ := ac_of_continuous_weakDeriv hL hc hD hw
  let v := derivWithin S (Icc 0 L)
  have hv : ContDiffOn ℝ 1 v (Icc 0 L) := he.1.derivWithin (uniqueDiffOn_Icc hL) (by decide)
  have hav : AbsolutelyContinuousOnInterval v 0 L :=
    (uIcc_of_le hL.le ▸ hv : ContDiffOn ℝ 1 v (uIcc 0 L)).absolutelyContinuousOnInterval
  have hz := hav.integral_mul_deriv_eq_deriv_mul ha
  have h0 : v 0 = 0 := he.2.2.1
  have hL' : v L = 0 := he.2.2.2.1
  simp only [h0, hL', zero_mul, sub_self, zero_sub, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo] at hz
  have eq : (∫ x in Ioo 0 L, v x * Dζ x) = ∫ x in Ioo 0 L, v x * deriv ζ x :=
    integral_congr_ae (hae.symm.mono fun x hx => congrArg (v x * ·) hx)
  change dS * (∫ x in Ioo 0 L, v x * Dζ x) = _
  rw [eq, hz, mul_neg, ← neg_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  have hloc : v =ᶠ[𝓝 x] deriv S := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  rw [← mul_assoc, hloc.deriv_eq, he.2.2.2.2.2.2.1 x hx]


open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted in
private theorem weak_gradient_subsequence {L K : ℝ} {v : ℕ → ℝ → ℝ}
    (hsm : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Ioo 0 L)))
    (hb : ∀ n, ∀ᵐ x ∂volume.restrict (Ioo 0 L), ‖v n x‖ ≤ K) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : ℝ → ℝ, MemLp w 2 (volume.restrict (Ioo 0 L)) ∧
      ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioo 0 L)) →
        Tendsto (fun n => ∫ x in Ioo 0 L, v (ψ n) x * g x) atTop
          (𝓝 (∫ x in Ioo 0 L, w x * g x)) := by
  let m := volume.restrict (Ioo 0 L)
  have hv n : MemLp (v n) 2 m := MemLp.of_bound (hsm n) K (hb n)
  let V n := (hv n).toLp (v n)
  have hC : MemLp (fun _ : ℝ => K) 2 m := memLp_const K
  have hnorm n : ‖V n‖ ≤ ‖hC.toLp (fun _ => K)‖ := by
    simp only [V, Lp.norm_toLp]
    apply ENNReal.toReal_mono hC.eLpNorm_ne_top
    exact eLpNorm_mono_ae_real (hsm n) (hb n)
  obtain ⟨ψ, hψ, w, hw⟩ :=
    exists_subseq_tendsto_real_dual_of_norm_le hnorm
  refine ⟨ψ, hψ, w, Lp.memLp w, fun g hg => ?_⟩
  let G := hg.toLp g
  have he (f : Lp ℝ 2 m) : innerSL ℝ G f = ∫ x, f x * g x ∂m := by
    rw [innerSL_apply_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    simp only [G, Real.inner_apply, hx, mul_comm]
  have hconv := hw (innerSL ℝ G)
  rw [he] at hconv
  exact hconv.congr fun n => by
    rw [he]
    apply integral_congr_ae
    filter_upwards [(hv (ψ n)).coeFn_toLp] with x hx using congrArg (· * g x) hx

private theorem continuous_pairing_limit {L : ℝ} {S : ℕ → ℝ → ℝ} {u g : ℝ → ℝ}
    (hL : 0 < L) (hu : TendstoUniformlyOn S u atTop (Icc 0 L))
    (hS : ∀ n, ContinuousOn (S n) (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L)) :
    Tendsto (fun n => ∫ x in Ioo 0 L, S n x * g x) atTop (𝓝 (∫ x in Ioo 0 L, u x * g x)) := by
  have hc := hu.continuousOn (Frequently.of_forall hS)
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) : IntegrableOn f (Ioo 0 L) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h := signed_pairing_error (I := fun _ _ => 1) (M := L) hL hu hS (fun _ => continuousOn_const)
    (fun _ _ _ => zero_le_one) (fun _ => by simp) hg
  rw [← add_zero (∫ x in Ioo 0 L, u x * g x)]
  apply Tendsto.congr _ (tendsto_const_nhds.add h)
  intro n
  have he : (∫ x in Ioo 0 L, 1 * g x * (S n x - u x)) =
      (∫ x in Ioo 0 L, S n x * g x) - ∫ x in Ioo 0 L, u x * g x := by
    rw [← integral_sub (hint (f := fun x => S n x * g x) ((hS n).mul hg))
      (hint (f := fun x => u x * g x) (hc.mul hg))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  change (∫ x in Ioo 0 L, u x * g x) + (∫ x in Ioo 0 L, 1 * g x * (S n x - u x)) = _
  rw [he]
  ring

private theorem reaction_pairing_limit {L Λ M : ℝ} {β γ η u ζ : ℝ → ℝ} {S I : ℕ → ℝ → ℝ}
    {μ : Measure ℝ} (hL : 0 < L) (hb : ContinuousOn β (Icc 0 L)) (hg : ContinuousOn γ (Icc 0 L))
    (hζ : ContinuousOn ζ (Icc 0 L)) (hb₀ : ∀ x ∈ Icc 0 L, 0 < β x)
    (hu : TendstoUniformlyOn S u atTop (Icc 0 L)) (hS : ∀ n, ContinuousOn (S n) (Icc 0 L))
    (hI : ∀ n, ContinuousOn (I n) (Icc 0 L)) (hI₀ : ∀ n x, x ∈ Icc 0 L → 0 ≤ I n x)
    (hM : ∀ n, (∫ t in 0..L, I n t) ≤ M) (hs : μ {x ∈ Icc 0 L | u x ≠ riskFunction β γ η x} = 0)
    (hμ : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 L) → Tendsto (fun n => ∫ x in Ioo 0 L, I n x * g x)
      atTop (𝓝 (∫ x in Icc 0 L, g x ∂μ))) :
    Tendsto (fun n => ∫ x in Ioo 0 L, (Λ - S n x - β x * S n x * I n x + γ x * I n x) * ζ x)
      atTop (𝓝 ((∫ x in Ioo 0 L, (Λ - u x) * ζ x) - ∫ x in Icc 0 L, η x * ζ x ∂μ)) := by
  let A x := (Λ - u x) * ζ x
  let B n x := (S n x - u x) * ζ x
  let g x := (β x * u x - γ x) * ζ x
  let C n x := I n x * g x
  let D n x := I n x * (β x * ζ x) * (S n x - u x)
  let m := volume.restrict (Ioo 0 L)
  have hc := hu.continuousOn (Frequently.of_forall hS)
  have hg' : ContinuousOn g (Icc 0 L) := ((hb.mul hc).sub hg).mul hζ
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) : Integrable f m :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have iA : Integrable A m := hint ((continuousOn_const.sub hc).mul hζ)
  have iB n : Integrable (B n) m := hint (((hS n).sub hc).mul hζ)
  have iC n : Integrable (C n) m := hint ((hI n).mul hg')
  have iD n : Integrable (D n) m := hint (((hI n).mul (hb.mul hζ)).mul ((hS n).sub hc))
  have tB : Tendsto (fun n => ∫ x, B n x ∂m) atTop (𝓝 0) := by
    have H := signed_pairing_error (I := fun _ _ => 1) (M := L) hL hu hS
      (fun _ => continuousOn_const)
      (fun _ _ _ => zero_le_one) (fun _ => by simp) hζ
    simpa [B, m, mul_comm] using H
  have tC : Tendsto (fun n => ∫ x, C n x ∂m) atTop (𝓝 (∫ x in Icc 0 L, η x * ζ x ∂μ)) := by
    have heq : (∫ x in Icc 0 L, g x ∂μ) = ∫ x in Icc 0 L, η x * ζ x ∂μ := by
      have he : ∀ᵐ x ∂μ, x ∈ Icc 0 L → u x = riskFunction β γ η x := by
        simpa only [ae_iff, Classical.not_imp, not_not] using hs
      apply integral_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
      filter_upwards [he] with x hx hx'
      have hmul := (eq_div_iff (hb₀ x hx').ne').mp (hx hx')
      change (β x * u x - γ x) * ζ x = η x * ζ x
      rw [show β x * u x - γ x = η x by linarith]
    rw [← heq]
    exact hμ g hg'
  have tD : Tendsto (fun n => ∫ x, D n x ∂m) atTop (𝓝 0) :=
    signed_pairing_error hL hu hS hI hI₀ hM (g := fun x => β x * ζ x) (hb.mul hζ)
  have t := ((tendsto_const_nhds (x := ∫ x, A x ∂m)).sub tB).sub tC |>.sub tD
  simp only [sub_zero] at t
  refine t.congr fun n => ?_
  have iAB : Integrable (fun x => A x - B n x) m := iA.sub (iB n)
  have iABC : Integrable (fun x => A x - B n x - C n x) m := iAB.sub (iC n)
  rw [← integral_sub iA (iB n), ← integral_sub iAB (iC n), ← integral_sub iABC (iD n)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp [A, B, C, D, g]; ring

private theorem weak_solution_of_limits {L dS Λ : ℝ} {β γ η u : ℝ → ℝ} {S I : ℕ → ℝ → ℝ}
    {dI : ℕ → ℝ} {μ : Measure ℝ} (hL : 0 < L) (hdS : 0 < dS) (hΛ : 0 < Λ)
    (hb : ContinuousOn β (Icc 0 L)) (hg : ContinuousOn γ (Icc 0 L)) (hh : ContinuousOn η (Icc 0 L))
    (hb₀ : ∀ x ∈ Icc 0 L, 0 < β x) (hg₀ : ∀ x ∈ Icc 0 L, 0 < γ x)
    (hh₀ : ∀ x ∈ Icc 0 L, 0 < η x) (he : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n))
    (hu : TendstoUniformlyOn S u atTop (Icc 0 L))
    (hs : μ {x ∈ Icc 0 L | u x ≠ riskFunction β γ η x} = 0)
    (hμ : ∀ ζ : ℝ → ℝ, ContinuousOn ζ (Icc 0 L) → Tendsto (fun n => ∫ x in Ioo 0 L, I n x * ζ x)
      atTop (𝓝 (∫ x in Icc 0 L, ζ x ∂μ))) : IsWeakFreeBoundarySolution L dS Λ u η μ := by
  let m := volume.restrict (Ioo 0 L)
  let v n := derivWithin (S n) (Icc 0 L)
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hh
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hg
  let M := Λ * L / η y
  have hM n : (∫ x in 0..L, I n x) ≤ M :=
    (mass_bounds hL (hh₀ y hy) (fun _ ht => hmin ht) (he n) hb hg hh).2
  have hv n : ContinuousOn (v n) (Icc 0 L) :=
    (he n).1.continuousOn_derivWithin (uniqueDiffOn_Icc hL) (by decide)
  have hbd n x (hx : x ∈ Icc 0 L) := susceptible_deriv_bound hL hdS hΛ.le (hg₀ z hz).le
    (fun t ht => (hb₀ t ht).le) (fun t ht => (hg₀ t ht).le) (fun _ ht => hmax ht) (hM n)
    (he n) hb hg hh hx
  have hmem : ∀ᵐ x ∂m, x ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
  obtain ⟨ψ, hψ, w, hw, hlim⟩ := weak_gradient_subsequence (v := v)
    (fun n => ((hv n).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (fun n => hmem.mono fun x hx => hbd n x (Ioo_subset_Icc_self hx))
  refine ⟨w, hw, ?_, ?_⟩
  · intro f hf hfc hfs
    have hf2 : MemLp f 2 m := (hf.continuous.memLp_of_hasCompactSupport hfc).restrict _
    have hleft := (continuous_pairing_limit hL hu (fun n => (he n).1.continuousOn)
      (hf.continuous_deriv (by decide)).continuousOn).comp hψ.tendsto_atTop
    have hright := (hlim f hf2).neg
    apply tendsto_nhds_unique hleft
    refine hright.congr fun n => ?_
    have ha : AbsolutelyContinuousOnInterval (S (ψ n)) 0 L :=
      (show ContDiffOn ℝ 1 (S (ψ n)) (uIcc 0 L) by
        rw [uIcc_of_le hL.le]; exact (he _).1.of_le (by decide)).absolutelyContinuousOnInterval
    have htest := weakDeriv_of_ac hL.le ha f hf hfc hfs
    change -(∫ x in Ioo 0 L, v (ψ n) x * f x) = ∫ x in Ioo 0 L, S (ψ n) x * deriv f x
    rw [htest]
    congr 1
    apply integral_congr_ae
    filter_upwards [hmem] with x hx
    exact congrArg (· * f x) (derivWithin_of_mem_nhds (f := S (ψ n)) (Icc_mem_nhds hx.1 hx.2))
  · intro ζ Dζ _ hweak hDζ hζ
    have hleft := (hlim Dζ hDζ).const_mul dS
    have hright := (reaction_pairing_limit (Λ := Λ) hL hb hg hζ hb₀ hu
      (fun n => (he n).1.continuousOn)
      (fun n => (he n).2.1.continuousOn) (fun n x hx => ((he n).2.2.2.2.2.2.2.2 x hx).2.le)
      hM hs hμ).comp hψ.tendsto_atTop
    exact tendsto_nhds_unique
      (hleft.congr fun n => equilibrium_test hL (he (ψ n)) hζ hDζ hweak) hright

private theorem truncation_gradient_nonneg {L : ℝ} {b u Du DT : ℝ → ℝ} (hL : 0 < L)
    (hb : ContDiff ℝ 2 b) (hu : ContinuousOn u (Icc 0 L))
    (hDu : MemLp Du 2 (volume.restrict (Ioo 0 L)))
    (hwu : IsWeakDeriv1D L u Du) (hDT : MemLp DT 2 (volume.restrict (Ioo 0 L)))
    (hwt : IsWeakDeriv1D L (fun x => max (b x - u x) 0) DT) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L), Du x * DT x ≤ deriv b x * DT x := by
  let T x := max (b x - u x) 0
  have hF : ContinuousOn (fun x => b x - u x) (Icc 0 L) := hb.continuous.continuousOn.sub hu
  have hT : ContinuousOn T (Icc 0 L) := hF.sup continuousOn_const
  obtain ⟨ha, hae⟩ := ac_of_continuous_weakDeriv hL hu hDu hwu
  obtain ⟨-, ht⟩ := ac_of_continuous_weakDeriv hL hT hDT hwt
  have hdiff := (ae_restrict_iff' (μ := volume) measurableSet_Ioo).mpr
    (ha.ae_differentiableAt.mono fun x hx (hy : x ∈ Ioo 0 L) =>
      hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hy))
  filter_upwards [hae, ht, hdiff, ae_restrict_mem (μ := volume) measurableSet_Ioo]
      with x hdx htx hd hx
  by_cases hx' : 0 < b x - u x
  · have ht' : T =ᶠ[𝓝 x] fun t => b t - u t := by
      filter_upwards [(hF.continuousAt (Icc_mem_nhds hx.1 hx.2)).tendsto (Ioi_mem_nhds hx')]
        with y hy using max_eq_left (le_of_lt hy)
    have hx'' := ((hb.differentiable (by decide) x).hasDerivAt.sub hd.hasDerivAt).deriv
    have hval : DT x = deriv b x - Du x := htx.symm.trans
      (ht'.deriv_eq.trans (hdx ▸ hx''))
    rw [hval]
    nlinarith [sq_nonneg (deriv b x - Du x)]
  · have hzero : T x = 0 := max_eq_right (le_of_not_gt hx')
    have he : IsLocalMin T x := Eventually.of_forall fun y => hzero.trans_le (le_max_right _ _)
    rw [← htx, he.deriv_eq_zero, mul_zero, mul_zero]

private theorem neumann_subsolution_test {L dS Λ : ℝ} {b ζ Dζ : ℝ → ℝ} (hL : 0 < L)
    (hb : ContDiff ℝ 2 b) (h₀ : deriv b 0 = 0) (h₁ : deriv b L = 0)
    (hsub : ∀ x ∈ Icc 0 L, -dS * deriv (deriv b) x ≤ Λ - b x)
    (hζ : ContinuousOn ζ (Icc 0 L)) (hζpos : ∀ x, 0 ≤ ζ x)
    (hD : MemLp Dζ 2 (volume.restrict (Ioo 0 L))) (hw : IsWeakDeriv1D L ζ Dζ) :
    dS * (∫ x in Ioo 0 L, deriv b x * Dζ x) ≤ ∫ x in Ioo 0 L, (Λ - b x) * ζ x := by
  obtain ⟨ha, hae⟩ := ac_of_continuous_weakDeriv hL hζ hD hw
  have hd : ContDiff ℝ 1 (deriv b) := hb.deriv'
  have hac : AbsolutelyContinuousOnInterval (deriv b) 0 L :=
    hd.contDiffOn.absolutelyContinuousOnInterval
  have h := hac.integral_mul_deriv_eq_deriv_mul ha
  simp only [h₀, h₁, zero_mul, sub_self, zero_sub, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo] at h
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) : IntegrableOn f (Ioo 0 L) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_congr_ae (hae.symm.mono fun x hx => congrArg (deriv b x * ·) hx), h, mul_neg,
    ← neg_mul, ← integral_const_mul]
  apply integral_mono_ae
    (hint (continuousOn_const.mul ((hd.continuous_deriv (by decide)).continuousOn.mul hζ)))
    (hint ((continuousOn_const.sub hb.continuous.continuousOn).mul hζ))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  change -dS * (deriv (deriv b) x * ζ x) ≤ (Λ - b x) * ζ x
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsub x (Ioo_subset_Icc_self hx)) (hζpos x)

-- Test with the positive part of b − u: the measure term vanishes on the contact set.
private theorem compare_below_obstacle {L dS Λ : ℝ} {b u η h : ℝ → ℝ} {μ : Measure ℝ} {K : NNReal}
    (hL : 0 < L) (hdS : 0 < dS) (hu : LipschitzOnWith K u (Icc 0 L))
    (hw : IsWeakFreeBoundarySolution L dS Λ u η μ) (hs : μ {x ∈ Icc 0 L | u x ≠ h x} = 0)
    (hb : ContDiff ℝ 2 b) (h₀ : deriv b 0 = 0) (h₁ : deriv b L = 0)
    (hbh : ∀ x ∈ Icc 0 L, b x ≤ h x) (hsub : ∀ x ∈ Icc 0 L, -dS * deriv (deriv b) x ≤ Λ - b x) :
    ∀ x ∈ Icc 0 L, b x ≤ u x := by
  let T x := max (b x - u x) 0
  obtain ⟨J, hj⟩ := hb.contDiffOn.exists_lipschitzOnWith (by decide : 2 ≠ (0 : WithTop ℕ∞))
    (convex_Icc 0 L) isCompact_Icc
  have hT : LipschitzOnWith (1 * (J + K)) T (Icc 0 L) :=
    (lipschitzWith_sup_right (0 : ℝ)).comp_lipschitzOnWith (hj.sub hu)
  have hTc := hT.continuousOn
  have hwT := memW12_of_lipschitz hL hT
  obtain ⟨DT, hDT, hwT'⟩ := hwT.2
  obtain ⟨Du, hDu, hwu, htest⟩ := hw
  have huEq := htest T DT hwT hwT' hDT hTc
  have htμ : (∫ x in Icc 0 L, η x * T x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    have hs' : ∀ᵐ x ∂μ, x ∈ Icc 0 L → u x = h x := by
      simpa only [ae_iff, Classical.not_imp] using hs
    filter_upwards [hs'] with x hx hxi
    simp only [T, hx hxi, max_eq_right (sub_nonpos.mpr (hbh x hxi)), mul_zero, Pi.zero_apply]
  rw [htμ, sub_zero] at huEq
  let m := volume.restrict (Ioo 0 L)
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) : Integrable f m :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hgrad : (∫ x, Du x * DT x ∂m) ≤ ∫ x, deriv b x * DT x ∂m := by
    have hb' : Continuous (deriv b) := hb.continuous_deriv (by decide)
    obtain ⟨y, -, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hb'.norm.continuousOn
    have hDb : MemLp (deriv b) 2 m := MemLp.of_bound hb'.aestronglyMeasurable ‖deriv b y‖
      ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun x hx =>
        hmax (Ioo_subset_Icc_self hx))
    exact integral_mono_ae (hDu.integrable_mul hDT) (hDb.integrable_mul hDT)
      (truncation_gradient_nonneg hL hb hu.continuousOn hDu hwu hDT hwT')
  have hbLe := neumann_subsolution_test hL hb h₀ h₁ hsub hTc (fun x => le_max_right _ _) hDT hwT'
  let F x := (Λ - b x) * T x
  let G x := (Λ - u x) * T x
  have hF : ContinuousOn F (Icc 0 L) := (continuousOn_const.sub hb.continuous.continuousOn).mul hTc
  have hG : ContinuousOn G (Icc 0 L) := (continuousOn_const.sub hu.continuousOn).mul hTc
  have hFG : F ≤ᵐ[m] G := Eventually.of_forall fun x => by
    dsimp [F, G, T]
    rcases le_total (b x) (u x) with h | h
    · simp [max_eq_right (sub_nonpos.mpr h)]
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_left h Λ) (le_max_right _ _)
  have hGF : (∫ x, G x ∂m) ≤ ∫ x, F x ∂m :=
    huEq.symm.le.trans ((mul_le_mul_of_nonneg_left hgrad hdS.le).trans hbLe)
  have hAE := (integral_eq_iff_of_ae_le (hint hF) (hint hG) hFG).mp
    (le_antisymm (integral_mono_ae (hint hF) (hint hG) hFG) hGF)
  have hEq : EqOn F G (Icc 0 L) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ := volume) hL.ne _ hF hG
    change F =ᵐ[volume.restrict (Ioo 0 L)] G at hAE
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hAE
  intro x hx
  by_contra! hn
  have H := hEq hx
  change (Λ - b x) * max (b x - u x) 0 = (Λ - u x) * max (b x - u x) 0 at H
  have hp : 0 < max (b x - u x) 0 := (sub_pos.mpr hn).trans_le (le_max_left _ _)
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_left hn Λ) hp).ne H

-- A small smooth bump lifts the constant barrier without reaching the obstacle.
private theorem strict_at_gap {L dS Λ m x : ℝ} {u η h : ℝ → ℝ} {μ : Measure ℝ} {K : NNReal}
    (hL : 0 < L) (hdS : 0 < dS) (hu : LipschitzOnWith K u (Icc 0 L))
    (hw : IsWeakFreeBoundarySolution L dS Λ u η μ) (hs : μ {t ∈ Icc 0 L | u t ≠ h t} = 0)
    (hc : ContinuousOn h (Icc 0 L)) (hm : ∀ t ∈ Icc 0 L, m ≤ h t) (hmΛ : m < Λ)
    (hx : x ∈ Ioo 0 L) (hgap : m < h x) : m < u x := by
  let δ := (h x - m) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hnb : {t | m + δ < h t} ∈ 𝓝 x := (hc.continuousAt (Icc_mem_nhds hx.1 hx.2)).tendsto
    (Ioi_mem_nhds (show m + δ < h x by dsimp [δ]; linarith))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_Ioo.mem_nhds hx) hnb)
  let B : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsB : tsupport B ⊆ Ioo 0 L ∩ {t | m + δ < h t} := by
    rw [B.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show B.rOut < r by dsimp [B]; linarith)).trans hrs
  let q t := B t - dS * deriv (deriv (B : ℝ → ℝ)) t
  have hB : ContDiff ℝ 2 (B : ℝ → ℝ) := B.contDiff
  have hB' : ContDiff ℝ 1 (deriv (B : ℝ → ℝ)) := hB.deriv'
  have hcq : Continuous q := B.continuous.sub (continuous_const.mul (hB'.continuous_deriv le_rfl))
  obtain ⟨y, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hcq.continuousOn
  let R := |q y| + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  let c := min δ ((Λ - m) / R)
  have hc₀ : 0 < c := lt_min hδ (div_pos (sub_pos.mpr hmΛ) hR)
  have hcδ : c ≤ δ := min_le_left _ _
  have hcR : c * R ≤ Λ - m := (le_div_iff₀ hR).mp (min_le_right _ _)
  let b t := m + c * B t
  have hb : ContDiff ℝ 2 b := contDiff_const.add (contDiff_const.mul hB)
  have hd : deriv b = fun t => c * deriv (B : ℝ → ℝ) t := by
    dsimp only [b]; rw [deriv_const_add', deriv_const_mul_field']
  have hd' t : deriv (deriv b) t = c * deriv (deriv (B : ℝ → ℝ)) t := by
      rw [hd, deriv_const_mul_field]
  have hder0 t (ht : t ∉ Ioo 0 L) : deriv b t = 0 := by
    have hn : t ∉ tsupport B := fun he => ht (hsB he).1
    have he := (notMem_tsupport_iff_eventuallyEq.mp hn).deriv_eq
    rw [hd]; simp [he]
  have hbh t (ht : t ∈ Icc 0 L) : b t ≤ h t := by
    by_cases hn : t ∈ tsupport B
    · have hgap' : m + δ < h t := (hsB hn).2
      have h' := mul_le_mul_of_nonneg_left (B.le_one (x := t)) hc₀.le
      dsimp [b]; linarith
    · simpa [b, image_eq_zero_of_notMem_tsupport hn] using hm t ht
  have hsub t (ht : t ∈ Icc 0 L) : -dS * deriv (deriv b) t ≤ Λ - b t := by
    have hq : q t ≤ R := (show q t ≤ q y from hmax ht).trans
      ((le_abs_self _).trans (by dsimp [R]; linarith))
    have h := (mul_le_mul_of_nonneg_left hq hc₀.le).trans hcR
    rw [hd']; dsimp [q] at h; dsimp [b]; linarith
  have H := compare_below_obstacle hL hdS hu hw hs hb (hder0 0 (by simp))
    (hder0 L (by simp)) hbh hsub x
    (Ioo_subset_Icc_self hx)
  have hBx : B x = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)
  dsimp [b] at H
  rw [hBx, mul_one] at H
  linarith

/-- **Free-boundary limit of the diffusive SIS model with recruitment and
disease-induced death.** On `(0, L)` with Neumann boundary conditions, with
constant `Λ > 0` and positive Hölder continuous `β, γ, η` such that
`Λ > h = (γ + η) / β` everywhere on `[0, L]`: as `dI → 0`, along a subsequence
every endemic equilibrium `(S, I)` satisfies `S → Ŝ` uniformly on `[0, L]` and
`I → μ` weakly for a finite Radon measure `μ` supported on `[0, L]`, where
`Ŝ ∈ W^{1,2}(0, L)` weakly solves the free-boundary problem, the infection is
supported on the contact set `{Ŝ = h}` with positive mass there, `Ŝ` is
continuous with `hmin ≤ Ŝ ≤ h` and contains every highest-risk point in its
contact set, and `Ŝ > hmin` strictly between consecutive points of `Θ_h`.

The finiteness and support of `μ` and the `L²` witnesses for the weak
derivatives are the source's standard conditions, made explicit. Integrals
written `∫₀ᴸ · dx` are the set integrals over `(0, L)` (endpoints are
Lebesgue-null); integrals against `μ` are over `[0, L]` since `μ` may charge
the endpoints. The weak formulation quantifies over the continuous
representatives of the `W^{1,2}` test functions, as the source does ("for any
`ζ ∈ W^{1,2}(0, L)` (and so `ζ ∈ C([0, L])`)"), so the integral against `μ` is
well defined when `μ` has atoms.

Sources: R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, Novel spatial profiles of
some diffusive SIS epidemic models, J. Math. Biol. (2023),
https://doi.org/10.1007/s00285-023-02013-4; preprint arXiv:2301.01012.
Journal version: Theorem 1.2 (earlier result) and Theorem 2.2, equations
(2.3)-(2.8), with the weak formulation from the proof of Theorem 2.2 (in the
arXiv preprint equations (2.9)-(2.14) and (3.24)); the model is system
(1.4)-(1.6) of the arXiv preprint. -/
theorem exists_freeBoundary_limit
    (L Λ dS : ℝ) (hL : 0 < L) (hΛ : 0 < Λ) (hdS : 0 < dS)
    (β γ η : ℝ → ℝ)
    (hβpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < β x)
    (hγpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < γ x)
    (hηpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < η x)
    (hβhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r β (Set.Icc (0 : ℝ) L))
    (hγhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r γ (Set.Icc (0 : ℝ) L))
    (hηhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r η (Set.Icc (0 : ℝ) L))
    (hΛh : ∀ x ∈ Set.Icc (0 : ℝ) L, riskFunction β γ η x < Λ)
    (hmin : ℝ)
    (hxmin : ∃ x ∈ Set.Icc (0 : ℝ) L, riskFunction β γ η x = hmin)
    (hmin_le : ∀ x ∈ Set.Icc (0 : ℝ) L, hmin ≤ riskFunction β γ η x)
    (dI : ℕ → ℝ) (S I : ℕ → ℝ → ℝ)
    (hdIpos : ∀ n, 0 < dI n)
    (hdIlim : Tendsto dI atTop (𝓝 0))
    (hEE : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ŝ : ℝ → ℝ) (μ : Measure ℝ),
        IsFiniteMeasure μ ∧
        μ ((Set.Icc (0 : ℝ) L)ᶜ) = 0 ∧
        MemW12 L Ŝ ∧
        IsWeakFreeBoundarySolution L dS Λ Ŝ η μ ∧
        TendstoUniformlyOn (fun n => S (φ n)) Ŝ atTop (Set.Icc (0 : ℝ) L) ∧
        (∀ ζ : ℝ → ℝ, ContinuousOn ζ (Set.Icc (0 : ℝ) L) →
          Tendsto (fun n => ∫ x in Set.Ioo (0 : ℝ) L, I (φ n) x * ζ x) atTop
            (𝓝 (∫ x in Set.Icc (0 : ℝ) L, ζ x ∂μ))) ∧
        μ {x ∈ Set.Icc (0 : ℝ) L | Ŝ x ≠ riskFunction β γ η x} = 0 ∧
        0 < μ {x ∈ Set.Icc (0 : ℝ) L | Ŝ x = riskFunction β γ η x} ∧
        ContinuousOn Ŝ (Set.Icc (0 : ℝ) L) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) L, hmin ≤ Ŝ x ∧ Ŝ x ≤ riskFunction β γ η x) ∧
        highRiskSet β γ η L hmin ⊆ {x | Ŝ x = riskFunction β γ η x} ∧
        ∀ x1 x2 : ℝ, x1 ∈ highRiskSet β γ η L hmin →
          x2 ∈ highRiskSet β γ η L hmin → x1 < x2 →
          (Set.Ioo x1 x2 ∩ highRiskSet β γ η L hmin = ∅) →
          ∀ x ∈ Set.Ioo x1 x2, hmin < Ŝ x := by
  obtain ⟨rβ, Cβ, hrβ, hβ⟩ := hβhold
  obtain ⟨rγ, Cγ, hrγ, hγ⟩ := hγhold
  obtain ⟨rη, Cη, hrη, hη⟩ := hηhold
  have hb := hβ.continuousOn hrβ
  have hg := hγ.continuousOn hrγ
  have hh := hη.continuousOn hrη
  have hrisk : ContinuousOn (riskFunction β γ η) (Icc 0 L) :=
    (hg.add hh).div hb fun x hx => (hβpos x hx).ne'
  obtain ⟨φ, hφ, u, μ, hfin, hsup, hW, hu, hm, hs, hp, hc, hle, K, hK⟩ :=
    compact_contact_limit hL hΛ hdS hβpos hγpos hηpos hb hg hh hΛh hdIpos hdIlim hEE
  have hw := weak_solution_of_limits (I := I ∘ φ) hL hdS hΛ hb hg hh hβpos hγpos hηpos
    (fun n => hEE (φ n)) hu hs hm
  obtain ⟨y, hy, hymin⟩ := hxmin
  have hmΛ : hmin < Λ := hymin ▸ hΛh y hy
  have hlow : ∀ x ∈ Icc 0 L, hmin ≤ u x :=
    compare_below_obstacle (b := fun _ => hmin) hL hdS hK hw hs contDiff_const (by simp)
      (by simp) hmin_le (fun _ _ => by simpa using sub_nonneg.mpr hmΛ.le)
  refine ⟨φ, hφ, u, μ, hfin, hsup, hW, hw, hu, hm, hs, hp, hc, fun x hx => ⟨hlow x hx, hle x hx⟩,
    ?_, ?_⟩
  · intro x hx
    exact le_antisymm (hle x hx.1) (hx.2 ▸ hlow x hx.1)
  · intro x₁ x₂ h₁ h₂ _ hnone x hx
    have hi : x ∈ Ioo 0 L := ⟨h₁.1.1.trans_lt hx.1, hx.2.trans_le h₂.1.2⟩
    apply strict_at_gap hL hdS hK hw hs hrisk hmin_le hmΛ hi
    refine lt_of_le_of_ne (hmin_le x (Ioo_subset_Icc_self hi)) fun heq => ?_
    have hin : x ∈ Ioo x₁ x₂ ∩ highRiskSet β γ η L hmin := ⟨hx, Ioo_subset_Icc_self hi, heq.symm⟩
    rw [hnone] at hin
    exact hin

end WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
