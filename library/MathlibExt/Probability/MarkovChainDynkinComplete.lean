/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.MarkovChainFunctionCK
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Ring

/-!
# The discrete Dynkin martingale

Subtracting the accumulated one-step drift from a bounded observable of a Markov
chain gives a martingale. This finite-sum normalization starts at zero.
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov

namespace MathlibExt.Probability.MarkovChainDynkin

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → S} {ℱ : Filtration ℕ m} {κ : Kernel S S} [IsMarkovKernel κ]

namespace IsMarkovChain

/-- **Discrete Dynkin martingale for a bounded observable.** Let `X` be a Markov chain
with kernel `κ` relative to `ℱ`, and let `f` be a bounded measurable real observable.
Write `Kf(x) = ∫ y, f y ∂(κ x)`. Then the process
`Mₙ = f(Xₙ) - f(X₀) - ∑ k < n, (Kf(Xₖ) - f(Xₖ))` is a martingale for `ℱ`.

The process is adapted, and each `Mₙ` is integrable by measurability, boundedness
of `f` and `Kf`, and finiteness of the sum. Its increment `f(Xₙ₊₁) - Kf(Xₙ)` has conditional
mean zero by the one-step function form of Chapman–Kolmogorov. Apply the
martingale criterion for zero conditional increments.

Source: [R. Durrett, *Probability: Theory and Examples* (§5.2, (5.2.2),
p. 274)][durrett2019probability] (the one-step conditional expectation); the compensation
calculation is derived here. -/
theorem martingale_dynkin (hX : IsMarkovChain X ℱ κ μ) {f : S → ℝ}
    (hf : StronglyMeasurable f) (hfb : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) :
    Martingale (fun n ω ↦ f (X n ω) - f (X 0 ω) -
      ∑ k ∈ Finset.range n, ((∫ y, f y ∂(κ (X k ω))) - f (X k ω))) ℱ μ := by
  obtain ⟨C, hC⟩ := hfb
  let Kf : S → ℝ := fun x ↦ ∫ y, f y ∂(κ x)
  have hKf_sm : StronglyMeasurable Kf := hf.integral_kernel
  have hKf_bdd : ∀ x, ‖Kf x‖ ≤ C := fun x ↦
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const C) (ae_of_all _ hC)).trans (by simp [integral_const])
  have hfX_sm : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ f (X k ω)) := fun k ↦
    hf.comp_measurable (hX.adapted k)
  have hKfX_sm : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ Kf (X k ω)) := fun k ↦
    hKf_sm.comp_measurable (hX.adapted k)
  have hfX_int : ∀ k, Integrable (fun ω ↦ f (X k ω)) μ := fun k ↦
    Integrable.of_bound ((hfX_sm k).mono (ℱ.le k)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hC (X k ω))
  have hKfX_int : ∀ k, Integrable (fun ω ↦ Kf (X k ω)) μ := fun k ↦
    Integrable.of_bound ((hKfX_sm k).mono (ℱ.le k)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hKf_bdd (X k ω))
  have hadapt : StronglyAdapted ℱ (fun n ω ↦ f (X n ω) - f (X 0 ω) -
      ∑ k ∈ Finset.range n, (Kf (X k ω) - f (X k ω))) := by
    intro n
    refine ((hfX_sm n).sub ((hfX_sm 0).mono (ℱ.mono (Nat.zero_le n)))).sub ?_
    have hsum : (fun ω ↦ ∑ k ∈ Finset.range n, (Kf (X k ω) - f (X k ω))) =
        ∑ k ∈ Finset.range n, (fun ω ↦ Kf (X k ω) - f (X k ω)) := by
      ext ω; simp
    rw [hsum]
    refine Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    exact ((hKfX_sm k).sub (hfX_sm k)).mono (ℱ.mono hkn)
  have hint : ∀ n, Integrable (fun ω ↦ f (X n ω) - f (X 0 ω) -
      ∑ k ∈ Finset.range n, (Kf (X k ω) - f (X k ω))) μ := by
    intro n
    refine ((hfX_int n).sub (hfX_int 0)).sub ?_
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add ((hKfX_int n).sub (hfX_int n))
  refine martingale_of_condExp_sub_eq_zero_nat hadapt hint fun n ↦ ?_
  have hsub_eq :
      (fun ω ↦ f (X (n + 1) ω) - f (X 0 ω) -
          ∑ k ∈ Finset.range (n + 1), (Kf (X k ω) - f (X k ω))) -
      (fun ω ↦ f (X n ω) - f (X 0 ω) -
          ∑ k ∈ Finset.range n, (Kf (X k ω) - f (X k ω))) =
      (fun ω ↦ f (X (n + 1) ω)) - (fun ω ↦ Kf (X n ω)) := by
    ext ω
    simp only [Pi.sub_apply, Finset.sum_range_succ]
    ring
  rw [hsub_eq]
  have h1 : μ[(fun ω ↦ f (X (n + 1) ω)) - (fun ω ↦ Kf (X n ω)) | ℱ n] =ᵐ[μ]
      μ[fun ω ↦ f (X (n + 1) ω) | ℱ n] - μ[fun ω ↦ Kf (X n ω) | ℱ n] :=
    condExp_sub (hfX_int (n + 1)) (hKfX_int n) (ℱ n)
  have h2 : μ[fun ω ↦ f (X (n + 1) ω) | ℱ n] =ᵐ[μ] fun ω ↦ Kf (X n ω) :=
    MarkovChainFunctionCK.IsMarkovChain.condExp_one_step_eq_integral hX n hf ⟨C, hC⟩
  have h3 : μ[fun ω ↦ Kf (X n ω) | ℱ n] = fun ω ↦ Kf (X n ω) :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hKfX_sm n) (hKfX_int n)
  filter_upwards [h1, h2] with ω h1ω h2ω
  simp only [Pi.sub_apply, Pi.zero_apply, h3] at h1ω ⊢
  rw [h1ω, h2ω, sub_self]

end IsMarkovChain

end MathlibExt.Probability.MarkovChainDynkin
