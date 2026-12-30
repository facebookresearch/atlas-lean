/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# The Hopf argument along uniformly contracted pairs

Let `T` preserve a finite Borel measure on a locally compact, second countable metric space. Let `f`
be measurable, real-valued, integrable and invariant almost everywhere. For increasing families
`S R` of pairs indexed by natural `R`, suppose that for each `R` and `δ > 0` some one iterate brings
every pair in `S R` to distance `< δ`. On a suitable conull set `f` agrees on each such pair with
both endpoints in the set (`exists_conull_eq_of_contracted`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.HopfArgument

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- **Hopf argument.** Let `T` preserve the finite Borel measure `μ` on a locally compact, second
countable metric space, and let `f` be real-valued, measurable and integrable with `f ∘ T = f`
almost everywhere. Let `S R` be sets of pairs of points, increasing in the natural number `R`, such
that for every `R` and every `δ > 0` some iterate of `T` brings the two points of every pair in
`S R` within distance `δ` of each other. Then there is a conull set such that `f` takes the same
value at the two points of every pair of the sets `S R` whose points both lie in it. -/
theorem exists_conull_eq_of_contracted {Z : Type*} [MetricSpace Z] [LocallyCompactSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {T : Z → Z} (hT : MeasurePreserving T μ μ) {f : Z → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) (hinv : f ∘ T =ᵐ[μ] f) {S : ℕ → Set (Z × Z)} (hS : Monotone S)
    (hcontr : ∀ R, ∀ δ > 0, ∃ n, ∀ p ∈ S R, dist (T^[n] p.1) (T^[n] p.2) < δ) :
    ∃ Z' : Set Z, μ Z'ᶜ = 0 ∧ ∀ R, ∀ p ∈ S R, p.1 ∈ Z' → p.2 ∈ Z' → f p.1 = f p.2 := by
  have hinvn : ∀ n : ℕ, f ∘ T^[n] =ᵐ[μ] f := by
    intro n
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      rw [Function.iterate_succ, ← Function.comp_assoc]
      exact (hT.quasiMeasurePreserving.ae_eq_comp ih).trans hinv
  have happrox : ∀ k : ℕ, ∃ g : Z → ℝ, HasCompactSupport g ∧
      ∫⁻ x, ‖f x - g x‖ₑ ∂μ ≤ (1 / 2 : ℝ≥0∞) ^ k ∧ Continuous g ∧ Integrable g μ := fun k ↦
    hf.exists_hasCompactSupport_lintegral_sub_le (by simp)
  choose g hgs hgf hgc _ using happrox
  have hn : ∀ k : ℕ, ∃ n : ℕ, ∀ p ∈ S k,
      dist (g k (T^[n] p.1)) (g k (T^[n] p.2)) < 1 / (k + 1) := by
    intro k
    obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1
      ((hgs k).uniformContinuous_of_continuous (hgc k)) (1 / (k + 1)) (by positivity)
    obtain ⟨n, hn⟩ := hcontr k δ hδ
    exact ⟨n, fun p hp ↦ hg (hn p hp)⟩
  choose n hn using hn
  have hint : ∀ k, ∫⁻ x, ‖f x - g k (T^[n k] x)‖ₑ ∂μ ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    calc ∫⁻ x, ‖f x - g k (T^[n k] x)‖ₑ ∂μ
        = ∫⁻ x, ‖f (T^[n k] x) - g k (T^[n k] x)‖ₑ ∂μ := by
          refine lintegral_congr_ae ((hinvn (n k)).mono fun x hx ↦ ?_)
          have hx' : f (T^[n k] x) = f x := hx
          simp only [hx']
      _ = ∫⁻ x, ‖f x - g k x‖ₑ ∂μ :=
          (hT.iterate (n k)).lintegral_comp (hfm.sub (hgc k).measurable).eNorm
      _ ≤ _ := hgf k
  have hmk : ∀ k, Measurable fun x ↦ ‖f x - g k (T^[n k] x)‖ₑ := fun k ↦
    (hfm.sub ((hgc k).measurable.comp (hT.measurable.iterate (n k)))).eNorm
  have hsum : ∫⁻ x, ∑' k, ‖f x - g k (T^[n k] x)‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun k ↦ (hmk k).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hint)
    rw [ENNReal.tsum_geometric]
    simp
  have hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k (T^[n k] x)) atTop (𝓝 (f x)) := by
    have hm : Measurable fun x ↦ ∑' k, ‖f x - g k (T^[n k] x)‖ₑ := .tsum hmk
    filter_upwards [ae_lt_top hm hsum] with x hx
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    rw [tendsto_iff_edist_tendsto_0]
    refine h0.congr fun k ↦ ?_
    rw [edist_comm, eDist_eq_eNorm_sub]
  refine ⟨{x | Tendsto (fun k ↦ g k (T^[n k] x)) atTop (𝓝 (f x))}, ae_iff.1 hae, ?_⟩
  intro R p hp h1 h2
  have hdist : Tendsto (fun k ↦ dist (g k (T^[n k] p.1)) (g k (T^[n k] p.2))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop R] with k hk
    exact (hn k p (hS hk hp)).le
  exact dist_eq_zero.1 (tendsto_nhds_unique (h1.dist h2) hdist)

end MathlibExt.Dynamics.Ergodic.HopfArgument
