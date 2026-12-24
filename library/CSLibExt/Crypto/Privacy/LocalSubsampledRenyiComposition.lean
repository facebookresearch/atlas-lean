/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import MathlibExt.InformationTheory.RenyiDivergence
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import CSLibExt.ComputerScience.ZeroConcentratedDifferentialPrivacy
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Rényi privacy of adaptive subsampled Gaussian releases

`localSubsampledGaussianReleaseKernel` is the law of one local release given the previous releases.
It uses a product of a uniform batch law and a centered Gaussian law for the fresh randomness.
`localSubsampledGaussianTranscript` is the law on chronological tuples of releases; it does not
include the batches. A uniform per-round Rényi bound gives an additive transcript bound.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

open MathlibExt.InformationTheory.RenyiDivergence

local notation "Vec[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Batch[" R "," m "]" =>
  Subtype (fun s : Finset (Fin R) ↦ s ∈ Finset.powersetCard m Finset.univ)

@[expose] public noncomputable def localSubsampledGaussianReleaseKernel {X : Type*} {R m d k : ℕ}
    (σ : ℝ) (D : Fin R → X) (q : (Fin m → X) → (Fin k → Vec[d]) → Vec[d]) :
    Kernel (Fin k → Vec[d]) Vec[d] :=
  letI : MeasurableSpace Batch[R, m] := ⊤
  let batch := Measure.uniformOfFinset (Finset.univ : Finset Batch[R, m])
  let noise : Measure Vec[d] := multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  ((Kernel.id : Kernel (Fin k → Vec[d]) (Fin k → Vec[d])) ×ₖ
    Kernel.const _ (batch.prod noise)).map fun (h, s, z) ↦
      q (fun i ↦ D (s.val.orderIsoOfFin (Finset.mem_powersetCard.mp s.prop).2 i)) h + z

private theorem isMarkovKernel_release {X : Type*} {R m d k : ℕ}
    {σ : ℝ} {D : Fin R → X} {q : (Fin m → X) → (Fin k → Vec[d]) → Vec[d]}
    (hmR : m ≤ R) (hq : ∀ u, Measurable (q u)) :
    IsMarkovKernel (localSubsampledGaussianReleaseKernel σ D q) := by
  let _ : MeasurableSpace Batch[R, m] := ⊤
  have : MeasurableSingletonClass Batch[R, m] := ⟨fun _ ↦ trivial⟩
  have hz : (R.choose m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmR).ne'
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Batch[R, m])) :=
    ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self, hz]⟩
  let records (s : Batch[R, m]) : Fin m → X :=
    fun i ↦ D (s.val.orderIsoOfFin (Finset.mem_powersetCard.mp s.prop).2 i)
  have hq' : Measurable (fun p : (Fin k → Vec[d]) × Batch[R, m] ↦ q (records p.2) p.1) :=
    measurable_from_prod_countable_left (fun s ↦ hq (records s))
  unfold localSubsampledGaussianReleaseKernel
  dsimp only
  apply Kernel.IsMarkovKernel.map
  exact (hq'.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
    (measurable_snd.comp measurable_snd)

local notation "append[" d "," k "]" =>
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.symm (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Vec[d]) (Fin.last k)))

@[expose] public noncomputable def localSubsampledGaussianTranscript {X : Type*} {R m d : ℕ}
    (σ : ℝ) (D : Fin R → X) :
    (K : ℕ) → (∀ k : Fin K, (Fin m → X) → (Fin k.val → Vec[d]) → Vec[d]) →
      Measure (Fin K → Vec[d])
  | 0, _ => .dirac Fin.elim0
  | k + 1, q =>
    (localSubsampledGaussianTranscript σ D k (fun i ↦ q i.castSucc) ⊗ₘ
      localSubsampledGaussianReleaseKernel σ D (q (Fin.last k))).map append[d, k]

private theorem isProbabilityMeasure_transcript {X : Type*} {R m d : ℕ} (σ : ℝ)
    (D : Fin R → X) (K : ℕ)
    (q : ∀ k : Fin K, (Fin m → X) → (Fin k.val → Vec[d]) → Vec[d])
    (hmR : m ≤ R) (hq : ∀ k u, Measurable (q k u)) :
    IsProbabilityMeasure (localSubsampledGaussianTranscript σ D K q) := by
  induction K with
  | zero => rw [localSubsampledGaussianTranscript]; infer_instance
  | succ k ih =>
    have := ih (fun i ↦ q i.castSucc) (fun i ↦ hq i.castSucc)
    have := isMarkovKernel_release (σ := σ) (D := D) hmR (hq (Fin.last k))
    rw [localSubsampledGaussianTranscript]
    infer_instance

private theorem absolutelyContinuous_of_renyiMoment_le {A : Type*} [MeasurableSpace A]
    {μ ν : Measure A} {α : ℝ} {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : renyiMoment μ ν α ≤ b) : μ ≪ ν := by
  by_contra hn
  rw [renyiMoment_of_not_ac hn] at h
  exact hb (top_le_iff.mp h)

private theorem renyiMoment_compProd_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountableOrCountablyGenerated A B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel A B) [IsFiniteKernel κ] [IsFiniteKernel η] {α : ℝ} (hα : 1 < α)
    (hμν : μ ≪ ν) (hκη : ∀ a, κ a ≪ η a) {b : ℝ≥0∞}
    (hstep : ∀ a, renyiMoment (κ a) (η a) α ≤ b) :
    renyiMoment (μ ⊗ₘ κ) (ν ⊗ₘ η) α ≤ renyiMoment μ ν α * b := by
  rw [renyiMoment_of_ac (hμν.compProd (ae_of_all _ hκη)) hα, renyiMoment_of_ac hμν hα]
  calc
    _ = ∫⁻ p : A × B, (μ.rnDeriv ν p.1 ^ α) * (κ.rnDeriv η p.1 p.2 ^ α) ∂(ν ⊗ₘ η) := by
      refine lintegral_congr_ae ?_
      filter_upwards [rnDeriv_measure_compProd μ ν κ η] with p hp
      rw [hp, ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    _ = ∫⁻ a, (μ.rnDeriv ν a ^ α) * renyiMoment (κ a) (η a) α ∂ν := by
      rw [Measure.lintegral_compProd (by fun_prop)]
      refine lintegral_congr fun a ↦ ?_
      change (∫⁻ x, (μ.rnDeriv ν a ^ α) * (κ.rnDeriv η a x ^ α) ∂η a) = _
      rw [lintegral_const_mul _ (by fun_prop), renyiMoment_of_ac (hκη a) hα]
      congr 1
      exact lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η)).fun_comp
        (· ^ α))
    _ ≤ ∫⁻ a, (μ.rnDeriv ν a ^ α) * b ∂ν := lintegral_mono (fun a ↦ by gcongr; exact hstep a)
    _ = _ := lintegral_mul_const _ (by fun_prop)

private theorem renyiMoment_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [SigmaFinite μ] [SigmaFinite ν] {f : A → B}
    (hf : MeasurableEmbedding f) {α : ℝ} (hα : 1 < α) (hμν : μ ≪ ν) :
    renyiMoment (μ.map f) (ν.map f) α = renyiMoment μ ν α := by
  rw [renyiMoment_of_ac (hf.absolutelyContinuous_map hμν) hα, renyiMoment_of_ac hμν hα,
    hf.lintegral_map]
  exact lintegral_congr_ae ((hf.rnDeriv_map μ ν).fun_comp (· ^ α))

private theorem renyiMoment_transcript_le {X : Type*} {R m d : ℕ} (σ : ℝ)
    (D D' : Fin R → X) (K : ℕ)
    (q : ∀ k : Fin K, (Fin m → X) → (Fin k.val → Vec[d]) → Vec[d])
    (hmR : m ≤ R) (hq : ∀ k u, Measurable (q k u)) {α : ℝ} (hα : 1 < α)
    {b : ℝ≥0∞} (hb : b ≠ ⊤) (hstep : ∀ k h,
      renyiMoment (localSubsampledGaussianReleaseKernel σ D (q k) h)
        (localSubsampledGaussianReleaseKernel σ D' (q k) h) α ≤ b) :
    renyiMoment (localSubsampledGaussianTranscript σ D K q)
      (localSubsampledGaussianTranscript σ D' K q) α ≤ b ^ K := by
  induction K with
  | zero => simp [localSubsampledGaussianTranscript, renyiMoment_self _ hα]
  | succ k ih =>
    let q₀ : ∀ i : Fin k, (Fin m → X) → (Fin i.val → Vec[d]) → Vec[d] :=
      fun i ↦ q i.castSucc
    let μ := localSubsampledGaussianTranscript σ D k q₀
    let ν := localSubsampledGaussianTranscript σ D' k q₀
    let κ := localSubsampledGaussianReleaseKernel σ D (q (Fin.last k))
    let η := localSubsampledGaussianReleaseKernel σ D' (q (Fin.last k))
    have : IsProbabilityMeasure μ := isProbabilityMeasure_transcript σ D k q₀ hmR
      (fun i ↦ hq i.castSucc)
    have : IsProbabilityMeasure ν := isProbabilityMeasure_transcript σ D' k q₀ hmR
      (fun i ↦ hq i.castSucc)
    have : IsMarkovKernel κ := isMarkovKernel_release hmR (hq (Fin.last k))
    have : IsMarkovKernel η := isMarkovKernel_release hmR (hq (Fin.last k))
    have hprefix : renyiMoment μ ν α ≤ b ^ k :=
      ih q₀ (fun i ↦ hq i.castSucc) (fun i ↦ hstep i.castSucc)
    have hlast : ∀ h, renyiMoment (κ h) (η h) α ≤ b := hstep (Fin.last k)
    have hμν := absolutelyContinuous_of_renyiMoment_le (ENNReal.pow_ne_top hb) hprefix
    have hκη := fun h ↦ absolutelyContinuous_of_renyiMoment_le hb (hlast h)
    rw [localSubsampledGaussianTranscript, localSubsampledGaussianTranscript]
    change renyiMoment ((μ ⊗ₘ κ).map append[d, k]) ((ν ⊗ₘ η).map append[d, k]) α ≤ b ^ (k + 1)
    rw [renyiMoment_map _ _ (MeasurableEquiv.measurableEmbedding append[d, k]) hα
      (hμν.compProd (ae_of_all _ hκη)), pow_succ]
    exact (renyiMoment_compProd_le μ ν κ η hα hμν hκη hlast).trans (by gcongr)

/-- Let the record space be nonempty, let `R`, `m`, `d`, and `K` be positive, and let `m ≤ R`
and `σ > 0`. The query at each round is Borel measurable in the previous releases for each
fixed `m`-tuple of records. Each round draws a uniform `m`-subset of the `R` positions, uses
its records in increasing position order, and adds centered Gaussian noise of covariance
`σ² I_d` to the query output. The batches and Gaussian draws are mutually independent, and
the transcript records only the noisy outputs, starting from the empty history.

Fix an order `α > 1` and budget `b ≥ 0`. If at every fixed history and on every ordered pair
of datasets differing in at most one position the release laws have order-`α` Rényi
divergence at most `b`, then the full `K`-release laws on each such pair have divergence at
most `K * b`. The divergence uses the natural logarithm and is infinite without absolute
continuity. The nonemptiness of the record space and the nonzero problem sizes, positive noise
scale and nonnegative budget specify the setup; the composition bound does not need them.

Source: [M. Noble, A. Bellet, and A. Dieuleveut, *Differentially Private Federated Learning
on Heterogeneous Data* (Appendix B.4, Step 1)][noble2022federated] (not read; unverified). -/
public theorem renyiDiv_localSubsampledTranscript_le {X : Type*} [Nonempty X]
    {R m d K : ℕ} {σ α b : ℝ}
    (_hR : 0 < R) (_hm : 0 < m) (_hd : 0 < d) (_hK : 0 < K) (hmR : m ≤ R)
    (_hσ : 0 < σ) (hα : 1 < α) (_hb : 0 ≤ b)
    (q : ∀ k : Fin K, (Fin m → X) → (Fin k.val → Vec[d]) → Vec[d])
    (hq : ∀ k u, Measurable (q k u))
    (hstep : ∀ k h (D D' : Fin R → X), hammingAdj D D' →
      renyiDiv (localSubsampledGaussianReleaseKernel σ D (q k) h)
        (localSubsampledGaussianReleaseKernel σ D' (q k) h) α ≤ (b : EReal)) :
    ∀ D D' : Fin R → X, hammingAdj D D' →
      renyiDiv (localSubsampledGaussianTranscript σ D K q)
        (localSubsampledGaussianTranscript σ D' K q) α ≤ ((K * b : ℝ) : EReal) := by
  intro D D' hadj
  apply (renyiDiv_le_iff_moment _ _ hα _).mpr
  have h := renyiMoment_transcript_le σ D D' K q hmR hq hα ENNReal.ofReal_ne_top
    (fun k h ↦ (renyiDiv_le_iff_moment _ _ hα b).mp (hstep k h D D' hadj))
  convert h using 1
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  ring

end Cslib.Crypto.Privacy
