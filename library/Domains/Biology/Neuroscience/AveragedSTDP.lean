/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.PairBasedSTDP
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Averaged spike-timing-dependent plasticity

The intensity of the unclipped weight increments at a synapse splits into two single-spike
terms, a rate product times the window area, and an integral against the cross-covariance.
The instantaneous mean is the derivative of the expected accumulated increment, not a
sample-path derivative of a jump process.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
open WantedExt.Biology.PairBasedSTDPWanted

namespace Domains.Biology.Neuroscience

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma mean_integral {α : Type*} [MeasurableSpace α] {K : Kernel Ω α}
    {μ : Measure α} {f : α → ℝ} (hK : K ∘ₘ P = μ) (hf : Integrable f μ) :
    Integrable (fun ω => ∫ x, f x ∂K ω) P ∧
      (∫ ω, ∫ x, f x ∂K ω ∂P) = ∫ x, f x ∂μ := by
  rw [← hK, Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ⟨hf.integral_comp, (Kernel.integral_comp hf).symm⟩

private lemma integral_window {W : ℝ → ℝ} {ρ : ℝ → ℝ≥0} {r : ℝ}
    (hW : Integrable W) (hρ : Measurable ρ)
    (hC : ∃ M : ℝ, ∀ s, ‖(ρ s : ℝ) - r‖ ≤ M) :
    Integrable W (volume.withDensity fun s => (ρ s : ℝ≥0∞)) ∧
      (∫ s, W s ∂volume.withDensity fun s => (ρ s : ℝ≥0∞)) =
        (∫ s, W s) * r + ∫ s, W s * ((ρ s : ℝ) - r) := by
  obtain ⟨M, hM⟩ := hC
  have hi : Integrable (fun s => W s * ((ρ s : ℝ) - r)) :=
    hW.mul_bdd (hρ.coe_nnreal_real.sub measurable_const).aestronglyMeasurable (ae_of_all _ hM)
  have heq : (fun s => ρ s • W s) = fun s => W s * r + W s * ((ρ s : ℝ) - r) := by
    ext s
    rw [NNReal.smul_def, smul_eq_mul]
    ring
  rw [integrable_withDensity_iff_integrable_smul hρ,
    integral_withDensity_eq_integral_smul hρ, heq, integral_add (hW.mul_const r) hi,
    integral_mul_const]
  exact ⟨(hW.mul_const r).add hi, rfl⟩

/-- **Kempter–Gerstner–van Hemmen averaged STDP equation.** Fix a synapse and two jointly
stationary spike trains on a probability space, represented by s-finite kernels whose samples
are almost surely locally finite sums of unit point masses. Their mean measures have finite
nonnegative rates `νPre` and `νPost`. In coordinates (later spike time, post minus pre time),
the mean measure of all pre–post pairs has density `ρ s` depending only on lag `s`, with
`ρ` measurable and the cross-covariance `C s = ρ s - νPost * νPre` bounded.

Give an integrable window `W` and its integral `area`, or specify the pair-based exponential
window with positive amplitudes and time constants, `W 0 = 0` and area `A₊τ₊ - A₋τ₋`.
For learning rate `η > 0`, each pre or post spike contributes `η * wIn` or `η * wOut`, with
arbitrary real drifts, and every pair contributes `η * W s` at its later time, without
clipping. At any `t > a` the derivative of the expected weight change over `(a,t]` is `η`
times the sum of the single-spike rate terms, `area * νPost * νPre` and the integral of `W * C`.

Source: [R. Kempter, W. Gerstner and J. L. van Hemmen, *Hebbian learning and spiking neurons*
(1999, Eqs. (3)–(4))][kempter1999hebbian] (not read; unverified). -/
public theorem averaged_stdp [_hP : IsProbabilityMeasure P] (pre post : Kernel Ω ℝ)
    [_hpre : IsSFiniteKernel pre] [_hpost : IsSFiniteKernel post]
    (_hspikes : ∀ K ∈ ({pre, post} : Set (Kernel Ω ℝ)), ∀ᵐ ω ∂P,
      IsLocallyFiniteMeasure (K ω) ∧ ∃ (ι : Type) (_ : Countable ι) (x : ι → ℝ),
        K ω = Measure.sum fun i => Measure.dirac (x i))
    (_hstat : ∀ h : ℝ, P.map (fun ω => ((pre ω).map (· + h), (post ω).map (· + h))) =
      P.map (fun ω => (pre ω, post ω)))
    (νPre νPost : ℝ≥0) (hpre : pre ∘ₘ P = νPre • volume) (hpost : post ∘ₘ P = νPost • volume)
    (ρ : ℝ → ℝ≥0) (hρ : Measurable ρ)
    (hC : ∃ M : ℝ, ∀ s, ‖(ρ s : ℝ) - (νPost : ℝ) * νPre‖ ≤ M)
    (W : ℝ → ℝ) (area : ℝ)
    (hW : Integrable W ∧ area = (∫ s, W s) ∨
      ∃ A B τ σ : ℝ, 0 < A ∧ 0 < B ∧ 0 < τ ∧ 0 < σ ∧
        W = learningWindow A B τ σ ∧ area = A * τ - B * σ)
    (wIn wOut η : ℝ) (_hη : 0 < η) (a t : ℝ) (hat : a < t) :
    let pairs := (pre ×ₖ post).map (fun p => (applicationTime p, p.2 - p.1))
    let C := fun s => (ρ s : ℝ) - (νPost : ℝ) * νPre
    pairs ∘ₘ P = volume.prod (volume.withDensity fun s => (ρ s : ℝ≥0∞)) →
      HasDerivAt (fun b =>
        let χ := (Ioc a b).indicator (fun _ => (1 : ℝ))
        ∫ ω, η * (wIn * (∫ u, χ u ∂pre ω) + wOut * (∫ u, χ u ∂post ω) +
          ∫ p, χ p.1 * W p.2 ∂pairs ω) ∂P)
        (η * (wIn * νPre + wOut * νPost + area * νPost * νPre + ∫ s, W s * C s)) t := by
  intro pairs C hpairs
  obtain ⟨hi, harea⟩ : Integrable W ∧ area = (∫ s, W s) := by
    rcases hW with h | ⟨A, B, τ, σ, -, -, hτ, hσ, rfl, rfl⟩
    · exact h
    · have h := pair_based_stdp_learning_window A B τ σ 1 hτ hσ one_pos
        [] [] [] (List.Perm.refl _) (by simp) 0 (by simp)
      exact ⟨h.2.2.2.1, h.2.2.2.2.1.symm⟩
  obtain ⟨hWρ, hmean⟩ := integral_window hi hρ hC
  let rate := η * (wIn * νPre + wOut * νPost + area * νPost * νPre + ∫ s, W s * C s)
  have hd : HasDerivAt (fun b => (b - a) * rate) rate t := by
    simpa using ((hasDerivAt_id' t).sub_const a).mul_const rate
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hat] with b hb
  let χ := (Ioc a b).indicator (fun _ => (1 : ℝ))
  have hχ : Integrable χ :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  have hlen : (∫ u, χ u) = b - a := by
    unfold χ
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc_of_le hb.le, smul_eq_mul, mul_one]
  obtain ⟨hipre, epre⟩ := mean_integral hpre hχ.smul_measure_nnreal
  obtain ⟨hipost, epost⟩ := mean_integral hpost hχ.smul_measure_nnreal
  obtain ⟨hipairs, epairs⟩ := mean_integral hpairs (hχ.mul_prod hWρ)
  dsimp only
  rw [integral_const_mul,
    integral_add ((hipre.const_mul wIn).fun_add (hipost.const_mul wOut)) hipairs,
    integral_add (hipre.const_mul wIn) (hipost.const_mul wOut), integral_const_mul,
    integral_const_mul, epre, epost, epairs, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_prod_mul, hlen, hmean]
  simp only [NNReal.smul_def, smul_eq_mul, rate, C, harea]
  ring

end Domains.Biology.Neuroscience
