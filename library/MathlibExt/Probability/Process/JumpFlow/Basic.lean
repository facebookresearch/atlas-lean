/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Flows with deterministic jumps at a bounded state-dependent rate

A *jump flow* consists of a semiflow on a measurable space, a bounded jump rate and a jump map. It
describes a piecewise-deterministic Markov process: the state follows the semiflow, jumps at the
rate given by its current value, and is then moved by the jump map.

## Main definitions

* `ProbabilityTheory.JumpFlow`: the data of a jump flow.
* `ProbabilityTheory.JumpFlow.hazard`: the cumulative jump rate along an orbit.
* `ProbabilityTheory.JumpFlow.density`: the density of the first jump time.
* `ProbabilityTheory.JumpFlow.transition`: the transition kernel, defined as the sum over `n` of the
  parts with exactly `n` jumps.
* `ProbabilityTheory.JumpFlow.expect`: the integral of a function against the transition kernel.

## Main results

* `ProbabilityTheory.JumpFlow.integral_density`: the first jump occurs by time `t` with probability
  `1 - exp (-hazard z t)`.
* `ProbabilityTheory.JumpFlow.lintegral_transition` and `ProbabilityTheory.JumpFlow.expect_eq`: the
  renewal equation, which conditions on the first jump.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace intervalIntegral

-- The primitive of a jointly measurable function is measurable in its endpoint and the parameter.
lemma measurable_primitive {α : Type*} [MeasurableSpace α] {f : ℝ → α → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × α => ∫ s in (0 : ℝ)..p.1, f s p.2 := by
  have h : (fun p : ℝ × α => ∫ s in (0 : ℝ)..p.1, f s p.2) =
      fun p : ℝ × α => p.1 * ∫ u in Ioc (0 : ℝ) 1, f (p.1 * u) p.2 := by
    ext p
    have := smul_integral_comp_mul_left (a := 0) (b := 1) (fun s => f s p.2) p.1
    rwa [mul_zero, mul_one, integral_of_le zero_le_one, smul_eq_mul, eq_comm] at this
  have hm : Measurable fun q : (ℝ × α) × ℝ => f (q.1.1 * q.2) q.1.2 :=
    hf.comp (f := fun q : (ℝ × α) × ℝ => (q.1.1 * q.2, q.1.2)) (by fun_prop)
  rw [h]
  exact measurable_fst.mul hm.stronglyMeasurable.integral_prod_right'.measurable

end intervalIntegral

namespace ProbabilityTheory

/-- **Jump flow.** A jointly measurable semiflow on a measurable space, a bounded nonnegative
measurable jump rate that is continuous along each forward orbit, and a measurable jump map. The
semiflow is given for all real times, but only its values at nonnegative times matter. -/
structure JumpFlow (E : Type*) [MeasurableSpace E] where
  /-- The motion between jumps. -/
  flow : ℝ → E → E
  /-- The jump rate. -/
  rate : E → ℝ
  /-- The state right after a jump, as a function of the state right before it. -/
  jump : E → E
  /-- An upper bound of the jump rate. -/
  bound : ℝ
  measurable_flow : Measurable (Function.uncurry flow)
  measurable_rate : Measurable rate
  measurable_jump : Measurable jump
  rate_nonneg : ∀ z, 0 ≤ rate z
  rate_le : ∀ z, rate z ≤ bound
  continuousOn_rate_flow : ∀ z, ContinuousOn (fun s => rate (flow s z)) (Ici 0)
  flow_zero : ∀ z, flow 0 z = z
  flow_add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ z, flow (s + t) z = flow s (flow t z)

namespace JumpFlow

variable {E : Type*} [MeasurableSpace E] (F : JumpFlow E)

@[fun_prop]
lemma measurable_flow_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => F.flow (f a) (g a) :=
  F.measurable_flow.comp (hf.prodMk hg)

@[fun_prop]
lemma measurable_rate_comp {α : Type*} [MeasurableSpace α] {g : α → E}
    (hg : Measurable g) : Measurable fun a => F.rate (g a) :=
  F.measurable_rate.comp hg

@[fun_prop]
lemma measurable_jump_comp {α : Type*} [MeasurableSpace α] {g : α → E}
    (hg : Measurable g) : Measurable fun a => F.jump (g a) :=
  F.measurable_jump.comp hg

lemma bound_nonneg (z : E) : 0 ≤ F.bound := (F.rate_nonneg z).trans (F.rate_le z)

/-! ### The cumulative jump rate and the first jump time -/

/-- **Cumulative jump rate.** The integral of the jump rate along the orbit of `z` over `(0, t]`; it
vanishes for `t ≤ 0`. -/
noncomputable def hazard (z : E) (t : ℝ) : ℝ := ∫ s in Ioc 0 t, F.rate (F.flow s z)

/-- **Density of the first jump time.** At time `s`, the jump rate at the current point of the orbit
of `z` times the probability `exp (-hazard z s)` that no jump occurred before. -/
noncomputable def density (z : E) (s : ℝ) : ℝ := F.rate (F.flow s z) * Real.exp (-F.hazard z s)

private lemma integrableOn_rate_flow (z : E) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun u => F.rate (F.flow u z)) s :=
  Measure.integrableOn_of_bounded (M := F.bound) hs
    (by fun_prop : Measurable fun u => F.rate (F.flow u z)).aestronglyMeasurable
    (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (F.rate_nonneg _)]
      exact F.rate_le _)

private lemma intervalIntegrable_rate_flow (z : E) (a b : ℝ) :
    IntervalIntegrable (fun u => F.rate (F.flow u z)) volume a b := by
  rw [intervalIntegrable_iff]
  exact F.integrableOn_rate_flow z (by simp [uIoc])

lemma hazard_of_nonpos (z : E) {t : ℝ} (ht : t ≤ 0) : F.hazard z t = 0 := by
  simp [hazard, Ioc_eq_empty_of_le ht]

@[simp]
lemma hazard_zero (z : E) : F.hazard z 0 = 0 := F.hazard_of_nonpos z le_rfl

lemma hazard_eq_intervalIntegral (z : E) {t : ℝ} (ht : 0 ≤ t) :
    F.hazard z t = ∫ s in (0 : ℝ)..t, F.rate (F.flow s z) := by
  rw [hazard, intervalIntegral.integral_of_le ht]

private lemma hazard_eq_max (z : E) (t : ℝ) :
    F.hazard z t = ∫ s in (0 : ℝ)..max 0 t, F.rate (F.flow s z) := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht, F.hazard_eq_intervalIntegral z ht]
  · rw [max_eq_left ht, F.hazard_of_nonpos z ht, intervalIntegral.integral_same]

lemma hazard_nonneg (z : E) (t : ℝ) : 0 ≤ F.hazard z t :=
  integral_nonneg fun _ => F.rate_nonneg _

lemma hazard_mono (z : E) : Monotone (F.hazard z) := fun s t hst =>
  setIntegral_mono_set (F.integrableOn_rate_flow z (by simp))
    (ae_of_all _ fun _ => F.rate_nonneg _) (ae_of_all _ fun _ hx => Ioc_subset_Ioc_right hst hx)

lemma hazard_le (z : E) {t : ℝ} (ht : 0 ≤ t) : F.hazard z t ≤ F.bound * t := by
  have h := setIntegral_mono_on (μ := volume) (s := Ioc 0 t)
    (F.integrableOn_rate_flow z (by simp)) (integrableOn_const (C := F.bound) (by simp))
    measurableSet_Ioc fun u _ => F.rate_le (F.flow u z)
  simpa [hazard, ht, mul_comm] using h

lemma measurable_hazard : Measurable (Function.uncurry F.hazard) := by
  have h : Function.uncurry F.hazard =
      (fun p : ℝ × E => ∫ s in (0 : ℝ)..p.1, F.rate (F.flow s p.2)) ∘
        fun p : E × ℝ => (max 0 p.2, p.1) :=
    funext fun p => F.hazard_eq_max p.1 p.2
  rw [h]
  exact (intervalIntegral.measurable_primitive (f := fun s z => F.rate (F.flow s z)) (by
    change Measurable fun p : ℝ × E => F.rate (F.flow p.1 p.2)
    fun_prop)).comp (by fun_prop)

@[fun_prop]
lemma measurable_hazard_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => F.hazard (g a) (f a) :=
  F.measurable_hazard.comp (hg.prodMk hf)

lemma continuous_hazard (z : E) : Continuous (F.hazard z) := by
  rw [funext (F.hazard_eq_max z)]
  exact (intervalIntegral.continuous_primitive (F.intervalIntegrable_rate_flow z) 0).comp
    (by fun_prop)

-- The cumulative jump rate is additive along orbits.
lemma hazard_add (z : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    F.hazard z (s + t) = F.hazard z s + F.hazard (F.flow s z) t := by
  have h1 : ∫ u in (0 : ℝ)..t, F.rate (F.flow u (F.flow s z)) =
      ∫ u in (0 : ℝ)..t, F.rate (F.flow (u + s) z) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    simp only [F.flow_add u s hu.1 hs z]
  rw [F.hazard_eq_intervalIntegral z (add_nonneg hs ht), F.hazard_eq_intervalIntegral z hs,
    F.hazard_eq_intervalIntegral _ ht, h1,
    intervalIntegral.integral_comp_add_right (fun u => F.rate (F.flow u z)) s, zero_add,
    add_comm t s, intervalIntegral.integral_add_adjacent_intervals
      (F.intervalIntegrable_rate_flow z _ _) (F.intervalIntegrable_rate_flow z _ _)]

lemma hasDerivAt_hazard (z : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (F.hazard z) (F.rate (F.flow t z)) t := by
  have hcont : ContinuousAt (fun s => F.rate (F.flow s z)) t :=
    (F.continuousOn_rate_flow z).continuousAt (Ici_mem_nhds ht)
  have hm : Measurable fun s => F.rate (F.flow s z) := by fun_prop
  refine (intervalIntegral.integral_hasDerivAt_right (F.intervalIntegrable_rate_flow z 0 t)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hcont).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact F.hazard_eq_intervalIntegral z (le_of_lt hs)

lemma density_nonneg (z : E) (s : ℝ) : 0 ≤ F.density z s :=
  mul_nonneg (F.rate_nonneg _) (Real.exp_pos _).le

lemma density_le (z : E) (s : ℝ) : F.density z s ≤ F.bound := by
  have h1 : Real.exp (-F.hazard z s) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (F.hazard_nonneg z s))
  exact (mul_le_of_le_one_right (F.rate_nonneg _) h1).trans (F.rate_le _)

@[fun_prop]
lemma measurable_density_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => F.density (g a) (f a) := by
  unfold density
  fun_prop

lemma integrableOn_density (z : E) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (F.density z) s :=
  Measure.integrableOn_of_bounded (M := F.bound) hs
    (by fun_prop : Measurable fun u => F.density z u).aestronglyMeasurable
    (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (F.density_nonneg _ _)]
      exact F.density_le _ _)

/-- **Law of the first jump time.** The integral over `(0, t]` of the density of the first jump time
from `z`, which is the probability of a jump by time `t`, is `1 - exp (-hazard z t)`. -/
theorem integral_density (z : E) (t : ℝ) :
    ∫ s in Ioc 0 t, F.density z s = 1 - Real.exp (-F.hazard z t) := by
  rcases le_total t 0 with ht | ht
  · simp [Ioc_eq_empty_of_le ht, F.hazard_of_nonpos z ht]
  · rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (f := fun s => -Real.exp (-F.hazard z s))
        ((F.continuous_hazard z).neg.rexp).neg.continuousOn (fun s hs => ?_) ?_]
    · rw [hazard_zero, neg_zero, Real.exp_zero]
      ring
    · rw [intervalIntegrable_iff]
      exact F.integrableOn_density z (by simp [uIoc])
    · refine ((F.hasDerivAt_hazard z hs.1).neg.exp).neg.congr_deriv ?_
      simp only [density, Pi.neg_apply]
      ring

lemma lintegral_density (z : E) (t : ℝ) :
    ∫⁻ s in Ioc 0 t, ENNReal.ofReal (F.density z s) =
      ENNReal.ofReal (1 - Real.exp (-F.hazard z t)) := by
  rw [← F.integral_density, ofReal_integral_eq_lintegral_ofReal
    (F.integrableOn_density z (by simp)) (ae_of_all _ fun _ => F.density_nonneg _ _)]

lemma ofReal_exp_add_ofReal_one_sub (z : E) (t : ℝ) :
    ENNReal.ofReal (Real.exp (-F.hazard z t)) +
      ENNReal.ofReal (1 - Real.exp (-F.hazard z t)) = 1 := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by simpa using F.hazard_nonneg z t)]
  simp

/-! ### The transition kernel -/

/-- **Motion without a jump.** From `(t, z)`, the state `flow t z` with mass the probability
`exp (-hazard z t)` that no jump occurs by time `t`. -/
noncomputable def survive : Kernel (ℝ × E) E where
  toFun p := ENNReal.ofReal (Real.exp (-F.hazard p.2 p.1)) • Measure.dirac (F.flow p.1 p.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    have h : Measurable fun p : ℝ × E => s.indicator (1 : E → ℝ≥0∞) (F.flow p.1 p.2) :=
      (measurable_one.indicator hs).comp (by fun_prop)
    fun_prop

/-- **First jump before a horizon.** From `(t, z)`, the joint law of the remaining time `t - s` and
of the state `jump (flow s z)` right after the first jump, restricted to the event that the time `s`
of this jump lies in `(0, t]`; the time `s` has the density `density z s`. -/
noncomputable def firstJump : Kernel (ℝ × E) (ℝ × E) where
  toFun p := ((volume.restrict (Ioc 0 p.1)).withDensity fun s =>
    ENNReal.ofReal (F.density p.2 s)).map fun s => (p.1 - s, F.jump (F.flow s p.2))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h : ∀ p : ℝ × E, (((volume.restrict (Ioc 0 p.1)).withDensity fun s =>
        ENNReal.ofReal (F.density p.2 s)).map fun s => (p.1 - s, F.jump (F.flow s p.2))) A =
        ∫⁻ s, (Ioc 0 p.1).indicator (fun s => ENNReal.ofReal (F.density p.2 s) *
          A.indicator 1 (p.1 - s, F.jump (F.flow s p.2))) s := by
      intro p
      have hm : Measurable fun s : ℝ => (p.1 - s, F.jump (F.flow s p.2)) := by fun_prop
      rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA),
        lintegral_indicator measurableSet_Ioc, ← lintegral_indicator (hm hA)]
      refine lintegral_congr fun s => ?_
      by_cases hs : (p.1 - s, F.jump (F.flow s p.2)) ∈ A <;> simp [indicator, hs]
    simp_rw [h]
    refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × E) × ℝ =>
      (Ioc 0 q.1.1).indicator (fun s => ENNReal.ofReal (F.density q.1.2 s) *
          A.indicator 1 (q.1.1 - s, F.jump (F.flow s q.1.2))) q.2) ?_
    have hset : MeasurableSet {q : (ℝ × E) × ℝ | q.2 ∈ Ioc 0 q.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.fst)
    have h4 : Measurable fun q : (ℝ × E) × ℝ =>
        A.indicator (1 : ℝ × E → ℝ≥0∞) (q.1.1 - q.2, F.jump (F.flow q.2 q.1.2)) :=
      (measurable_one.indicator hA).comp (by fun_prop)
    have h3 : Measurable fun q : (ℝ × E) × ℝ => ENNReal.ofReal (F.density q.1.2 q.2) *
        A.indicator (1 : ℝ × E → ℝ≥0∞) (q.1.1 - q.2, F.jump (F.flow q.2 q.1.2)) := by
      fun_prop
    exact h3.indicator hset

/-- **Law restricted to `n` jumps.** The part of the law at time `t`, started from `z`, on which
exactly `n` jumps have occurred. -/
noncomputable def withJumps : ℕ → Kernel (ℝ × E) E
  | 0 => F.survive
  | n + 1 => withJumps n ∘ₖ F.firstJump

/-- **Transition kernel of a jump flow.** The law at time `t` of the state that starts at `z`,
follows the flow and jumps at the state-dependent rate. It is defined as the sum over `n` of its
parts with exactly `n` jumps. -/
noncomputable def transition : Kernel (ℝ × E) E := Kernel.sum F.withJumps

lemma survive_apply (t : ℝ) (z : E) : F.survive (t, z) =
    ENNReal.ofReal (Real.exp (-F.hazard z t)) • Measure.dirac (F.flow t z) := rfl

lemma lintegral_firstJump {f : ℝ × E → ℝ≥0∞} (hf : Measurable f) (t : ℝ) (z : E) :
    ∫⁻ q, f q ∂F.firstJump (t, z) =
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (F.density z s) * f (t - s, F.jump (F.flow s z)) := by
  change ∫⁻ q, f q ∂(((volume.restrict (Ioc 0 t)).withDensity fun s =>
    ENNReal.ofReal (F.density z s)).map fun s => (t - s, F.jump (F.flow s z))) = _
  rw [lintegral_map hf (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by fun_prop)]
  rfl

private lemma transition_eq : F.transition = F.survive + F.transition ∘ₖ F.firstJump := by
  ext p s hs
  rw [add_apply, add_apply, transition, Kernel.comp_sum_left, Kernel.sum_apply' _ _ hs,
    Kernel.sum_apply' _ _ hs, tsum_eq_zero_add' CompleteLattice.summable]
  rfl

-- The renewal equation for the integral of a nonnegative measurable function.
theorem lintegral_transition {f : E → ℝ≥0∞} (hf : Measurable f) (t : ℝ) (z : E) :
    ∫⁻ y, f y ∂F.transition (t, z) =
      ENNReal.ofReal (Real.exp (-F.hazard z t)) * f (F.flow t z) +
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (F.density z s) *
        ∫⁻ y, f y ∂F.transition (t - s, F.jump (F.flow s z)) := by
  conv_lhs => rw [transition_eq]
  rw [add_apply, lintegral_add_measure, survive_apply, lintegral_smul_measure,
    lintegral_dirac' _ hf, smul_eq_mul, Kernel.lintegral_comp _ _ _ hf,
    F.lintegral_firstJump hf.lintegral_kernel]

private lemma survive_univ (p : ℝ × E) :
    F.survive p univ = ENNReal.ofReal (Real.exp (-F.hazard p.2 p.1)) := by
  change (ENNReal.ofReal (Real.exp (-F.hazard p.2 p.1)) • Measure.dirac (F.flow p.1 p.2)) univ = _
  simp [smul_apply]

private lemma firstJump_univ (p : ℝ × E) :
    F.firstJump p univ = ENNReal.ofReal (1 - Real.exp (-F.hazard p.2 p.1)) := by
  simpa [F.lintegral_density] using
    F.lintegral_firstJump (f := fun _ => 1) measurable_const p.1 p.2

instance instIsFiniteKernelSurvive : IsFiniteKernel F.survive :=
  ⟨⟨1, by simp, fun p => by
    rw [survive_univ]
    exact le_self_add.trans (F.ofReal_exp_add_ofReal_one_sub p.2 p.1).le⟩⟩

instance instIsFiniteKernelFirstJump : IsFiniteKernel F.firstJump :=
  ⟨⟨1, by simp, fun p => by
    rw [firstJump_univ]
    exact le_add_self.trans (F.ofReal_exp_add_ofReal_one_sub p.2 p.1).le⟩⟩

private lemma transition_univ_le (p : ℝ × E) : F.transition p univ ≤ 1 := by
  rw [transition, Kernel.sum_apply' _ _ MeasurableSet.univ]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  induction N generalizing p with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp_rw [withJumps, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    rw [← lintegral_finsetSum _ fun n _ => Kernel.measurable_coe _ MeasurableSet.univ]
    calc _ ≤ ∫⁻ _, 1 ∂F.firstJump p + F.survive p univ := by
          gcongr with q
          exact ih q
      _ = 1 := by
          rw [lintegral_one, firstJump_univ, survive_univ, add_comm,
            F.ofReal_exp_add_ofReal_one_sub]

instance instIsFiniteKernelTransition : IsFiniteKernel F.transition :=
  ⟨⟨1, by simp, F.transition_univ_le⟩⟩

/-- **Expected value at time `t`.** The integral of `h` against the law at time `t` of the jump flow
started at `z`. -/
noncomputable def expect (h : E → ℝ) (t : ℝ) (z : E) : ℝ := ∫ y, h y ∂F.transition (t, z)

@[fun_prop]
lemma measurable_expect {α : Type*} [MeasurableSpace α] {h : E → ℝ} (hh : Measurable h) {f : α → ℝ}
    {g : α → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => F.expect h (f a) (g a) :=
  (hh.stronglyMeasurable.integral_kernel (κ := F.transition)).measurable.comp (hf.prodMk hg)

lemma abs_expect_le {h : E → ℝ} {M : ℝ} (hM : ∀ z, |h z| ≤ M) (t : ℝ) (z : E) :
    |F.expect h t z| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  have h1 := norm_integral_le_of_norm_le_const (μ := F.transition (t, z)) (f := h) (C := M)
    (ae_of_all _ hM)
  have h2 : (F.transition (t, z)).real univ ≤ 1 :=
    ENNReal.toReal_mono (by simp) (F.transition_univ_le (t, z))
  exact h1.trans (mul_le_of_le_one_right hM0 h2)

/-- **Renewal equation.** For a bounded measurable function `h`, the expected value `expect h t z`
is the sum of `exp (-hazard z t) * h (flow t z)`, the contribution of no jump by time `t`, and of
the integral over `s ∈ (0, t]` of `density z s * expect h (t - s) (jump (flow s z))`, the
contribution of a first jump at time `s`. -/
theorem expect_eq {h : E → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ z, |h z| ≤ M) (t : ℝ) (z : E) :
    F.expect h t z = Real.exp (-F.hazard z t) * h (F.flow t z) +
      ∫ s in Ioc 0 t, F.density z s * F.expect h (t - s) (F.jump (F.flow s z)) := by
  have hint : ∀ ρ : Measure E, IsFiniteMeasure ρ → Integrable h ρ := fun ρ _ =>
    Integrable.of_bound hh.aestronglyMeasurable M (ae_of_all _ hM)
  have h1 : Measurable fun q => ∫ y, h y ∂F.transition q :=
    (hh.stronglyMeasurable.integral_kernel (κ := F.transition)).measurable
  rw [expect]
  conv_lhs => rw [transition_eq]
  rw [add_apply, integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
    Kernel.integral_comp (hint _ inferInstance), survive_apply, integral_smul_measure,
    integral_dirac' _ _ hh.stronglyMeasurable, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    smul_eq_mul]
  congr 1
  change ∫ q, _ ∂(((volume.restrict (Ioc 0 t)).withDensity fun s =>
    ENNReal.ofReal (F.density z s)).map fun s => (t - s, F.jump (F.flow s z))) = _
  rw [integral_map (by fun_prop) h1.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (F.density_nonneg _ _), smul_eq_mul]
  rfl

end JumpFlow

end ProbabilityTheory
