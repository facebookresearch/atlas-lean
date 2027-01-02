/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Basic
import Domains.Biology.CancerGenomics.DetectionDelay.Barrier
import Domains.Biology.CancerGenomics.DetectionDelay.Regularity

/-!
# Mean detection delay for multiplicative noise

Evaluate the prescribed mean on the explicit process from each starting time.
Stopped comparisons bound it by every nonnegative classical solution, and a
barrier handles a start at the threshold. When a majorant exists, exhaustion
by finite cylinders gives the backward equation for the mean itself.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
open Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted

/-- **Mean detection time as the minimal solution of the backward equation.** Let `W` be a
Brownian motion under the probability measure `P` (`IsBrownianReal`) with continuous paths,
adapted to the filtration `F`, with every increment `W t - W s`, `s ≤ t`, independent of `F s`.
Let `f` be continuously differentiable with `f t ≥ 0` for `t ≥ 0`, and let `η > 0` and `σ > 0`.
Let `k (t₀, x)` be the mean detection delay `E [detectionDelay C t₀]` of every solution `C` of
`dC = (f(t) - η C) dt + σ C dW` started at level `x ∈ (0, 1]` at time `t₀` (`IsSolutionFrom` with
`g y = σ y`); in particular `k (0, c₀)` is the mean time for the solution started at `c₀` to reach
level `1`. Then

* every classical solution `u` of the backward equation (`IsBackwardSolution f η σ u`) that is
  nonnegative on `[0, ∞) × (0, 1)` satisfies `k (t₀, x) ≤ u (t₀, x)` there;
* if such a nonnegative classical solution exists, then `k` is finite on `[0, ∞) × (0, 1]` and
  `(t, x) ↦ k (t, x)` is itself a classical solution of the backward equation.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Lemma 6, Eqs. (9) and (10), and Appendix B.1.3,
Eqs. (B18)–(B20). -/
theorem meanDetectionTime_minimal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {η σ : ℝ} (hη : 0 < η)
    (hσ : 0 < σ) (k : ℝ≥0 → ℝ → ℝ≥0∞)
    (hk : ∀ t₀ x, x ∈ Ioc (0 : ℝ) 1 → ∀ C, IsSolutionFrom P F W f η (fun y ↦ σ * y) t₀ x C →
      k t₀ x = ∫⁻ ω, detectionDelay C t₀ ω ∂P) :
    (∀ u, IsBackwardSolution f η σ u → (∀ t, 0 ≤ t → ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ u t x) →
        ∀ (t₀ : ℝ≥0) x, x ∈ Ioo (0 : ℝ) 1 → k t₀ x ≤ ENNReal.ofReal (u t₀ x)) ∧
      ((∃ u, IsBackwardSolution f η σ u ∧ ∀ t, 0 ≤ t → ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ u t x) →
        (∀ (t₀ : ℝ≥0) x, x ∈ Ioc (0 : ℝ) 1 → k t₀ x ≠ ⊤) ∧
          IsBackwardSolution f η σ fun t x ↦ (k t.toNNReal x).toReal) := by
  have hw := hW.toIsPreBrownianReal
  have eq (a : ℝ≥0) (x) (hx : x ∈ Ioc (0 : ℝ) 1) := hk a x hx _
    (started_solution hw hWc hWF hInd hf.continuous hf0 hx.1 η σ a)
  have bound (u) (hu : IsBackwardSolution f η σ u)
      (hn : ∀ t ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ u t x) (a : ℝ≥0) (x) (hx : x ∈ Ioo (0 : ℝ) 1) :
      k a x ≤ ENNReal.ofReal (u a x) := by
    rw [eq a x (Ioo_subset_Ioc_self hx)]
    exact started_minimal hw hWc hWF hInd hf.continuous hf0 hu hn a hx
  refine ⟨bound, ?_⟩
  rintro ⟨u, hu, hn⟩
  have side (a : ℝ≥0) : k a 1 = 0 := by
    rw [eq a 1 (right_mem_Ioc.mpr one_pos), lintegral_congr_ae
      (started_one_delay hw hWc hWF hInd hf.continuous hf0 hη hσ a)]
    exact lintegral_zero
  have fin (a : ℝ≥0) (x) (hx : x ∈ Ioc (0 : ℝ) 1) : k a x ≠ ⊤ := by
    rcases hx.2.eq_or_lt with rfl | h
    · rw [side]; exact ENNReal.zero_ne_top
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound u hu hn a x ⟨hx.1, h⟩)
  refine ⟨fin, delay_regular hw hWc hWF hInd hf hf0 hσ hu ?_ ?_⟩
  · intro t _
    rw [side, ENNReal.toReal_zero]
  · intro t ht x hx
    rw [← eq _ x (Ioo_subset_Ioc_self hx)]
    refine ⟨fin _ _ (Ioo_subset_Ioc_self hx), rfl, ?_⟩
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound u hu hn t.toNNReal x hx)
    rwa [Real.coe_toNNReal _ ht, ENNReal.toReal_ofReal (hn t ht x hx)] at h

end WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted
