/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannTail
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Recover a backward primitive from scalar time tests

A test in the open time interval has a smooth primitive which vanishes near
zero. Cutting this primitive off beyond the final time lets us test a weak
time derivative with zero terminal datum. For integrable data on `(0, T)` with `T > 0`,
the weak identity for all smooth compactly supported positive-time tests implies that,
for almost every time, the unknown equals the integral of the backward derivative
over later times.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {T : ℝ}

local notation "I" => Ioo (0 : ℝ) T
local notation "μ" => Measure.restrict volume I

/-- A smooth compactly supported scalar test with support in `S`. -/
@[expose] public def TimeTest (S : Set ℝ) (a : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ S

/-- A scalar function integrable on the open time interval and annihilating
all interior time tests vanishes there almost everywhere, by
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. -/
public theorem time_test_zero {f : ℝ → ℝ} (hf : Integrable f μ)
    (h : ∀ a, TimeTest I a → (∫ t in I, a t * f t) = 0) : f =ᵐ[μ] 0 := by
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (IntegrableOn.locallyIntegrableOn hf)
  intro a ha hc hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I)]
  · exact h a ⟨ha, hc, hs⟩
  intro t ht
  rw [image_eq_zero_of_notMem_tsupport (fun he => ht (hs he)), zero_smul]

private theorem early {a : ℝ → ℝ} (ha : TimeTest I a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t < δ, (∫ s in (0 : ℝ)..t, a s) = 0 := by
  have hd : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport a, δ ≤ x := by
    by_cases h : (tsupport a).Nonempty
    · obtain ⟨δ, hx, hδ⟩ := ha.2.1.isCompact.exists_isLeast h
      exact ⟨δ, (ha.2.2 hx).1, fun _ ht => hδ ht⟩
    exact ⟨1, one_pos, fun x ht => (h ⟨x, ht⟩).elim⟩
  obtain ⟨δ, hδ, hd⟩ := hd
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have he : EqOn a (fun _ => (0 : ℝ)) (uIcc 0 t) := by
    intro s hs
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have := hd s h
    rcases mem_uIcc.mp hs with h | h <;> linarith
  rw [intervalIntegral.integral_congr he]
  simp

private theorem primitive (hT : 0 < T) {a : ℝ → ℝ} (ha : TimeTest I a) :
    ∃ b, TimeTest (Ioi 0) b ∧ ∀ t ∈ I, deriv b t = a t ∧
      b t = ∫ s in Iio t, a s ∂μ := by
  let f (t : ℝ) := ∫ s in (0 : ℝ)..t, a s
  have hc := ha.1.continuous
  have hf (t : ℝ) : HasDerivAt f (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd : ContDiff ℝ ∞ f := by
    rw [contDiff_infty_iff_deriv, show deriv f = a from funext fun t => (hf t).deriv]
    exact ⟨fun t => (hf t).differentiableAt, ha.1⟩
  let B : ContDiffBump (0 : ℝ) := ⟨T, T + 1, hT, by linarith⟩
  refine ⟨fun t => B t * f t, ⟨B.contDiff.mul hd, B.hasCompactSupport.mul_right, ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, hz⟩ := early ha
    intro t ht
    by_contra h
    refine (show t ∉ tsupport (fun t => B t * f t) from ?_) ht
    rw [notMem_tsupport_iff_eventuallyEq]
    have hle : t ≤ 0 := le_of_not_gt h
    filter_upwards [gt_mem_nhds (hle.trans_lt hδ)] with s hs
    simp only [f, hz s hs, mul_zero, Pi.zero_apply]
  intro t ht
  have hn : t ∈ Metric.ball (0 : ℝ) B.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have he : (fun t => B t * f t) =ᶠ[𝓝 t] f := by
    filter_upwards [B.eventuallyEq_one_of_mem_ball hn] with s hs
    simp [hs]
  refine ⟨((hf t).congr_of_eventuallyEq he).deriv, ?_⟩
  dsimp only
  have hI : Iio t ∩ I = Ioo 0 t := by
    ext s
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  rw [he.eq_of_nhds, Measure.restrict_restrict measurableSet_Iio, hI,
    setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact intervalIntegral.integral_of_le ht.1.le

private theorem test_mul_integrable (a : ℝ → ℝ) (ha : TimeTest I a) {g : ℝ → ℝ}
    (hg : Integrable g μ) :
    Integrable (fun t => a t * g t) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.1.continuous.continuousOn (s := Icc 0 T))
  exact hg.bdd_mul ha.1.continuous.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hC _ (Ioo_subset_Icc_self ht))

/-- On a positive finite time interval, if two integrable real functions
satisfy the scalar weak identity for a backward derivative with zero terminal
datum, the first equals the later integral of the second almost everywhere. -/
public theorem time_test_primitive (hT : 0 < T) {f g : ℝ → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (h : ∀ b, TimeTest (Ioi 0) b →
      (∫ t in I, deriv b t * f t) = ∫ t in I, b t * g t) :
    f =ᵐ[μ] later μ g := by
  have hi : Integrable (later μ g) μ := by
    simpa using (inner_later_integrable (integrable_const (1 : ℝ)) hg)
  suffices hz : f - later μ g =ᵐ[μ] 0 from hz.mono fun _ ht => sub_eq_zero.mp ht
  apply time_test_zero (hf.sub hi)
  intro a ha
  obtain ⟨b, hb, he⟩ := primitive hT ha
  have ia : Integrable a μ := (ha.1.continuous.integrable_of_hasCompactSupport ha.2.1)
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (test_mul_integrable a ha hf) (test_mul_integrable a ha hi), sub_eq_zero,
    integral_mul_later ia hg]
  refine Eq.trans ?_ ((h b hb).trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [(he t ht).1]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [(he t ht).2]

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
