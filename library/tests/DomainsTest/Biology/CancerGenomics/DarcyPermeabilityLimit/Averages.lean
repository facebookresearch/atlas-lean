/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Averages

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal

-- The direction ball need not contain zero.
example (a : E 3) {δ : ℝ} (h : 0 < δ) (ha : δ ≤ ‖a‖) :
    ∃ p : Profile, 0 ∉ tsupport p.density := by
  let p := Profile.inBall a h
  exact ⟨p, fun h0 => (not_lt_of_ge ha) (by
    simpa using mem_ball.mp (show (0 : E 3) ∈ ball a δ from p.supported h0))⟩

-- Use a single profile for all three derivative witnesses on an inward patch.
example {Ω U : Set (E 3)} (ho : IsOpen Ω) (hs : U ⊆ Ω) (hm : MeasurableSet U)
    {u : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ} (hu : IsSobolevWitness 1 2 Ω u D)
    {a : E 3} {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ x ∈ U, ∀ v ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • v ∈ Ω) :
    ∃ p : Profile, ∀ i : Fin 3, Tendsto (fun t => eLpNorm
      (partialDeriv i (p.average t (Ω.indicator u)) - D (Pi.single i 1)) 2 (volume.restrict U))
      (𝓝[>] 0) (𝓝 0) := by
  let p := Profile.inBall a hδ
  refine ⟨p, fun i => ?_⟩
  have h := hu.2 (Pi.single i 1) (by simp)
  exact p.partial_average_tendsto ho hu.1 h.1 h.2 hm hs hin

-- A single ambient smooth function achieves all four error bounds at once.
example {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (hu : IsSobolevWitness 1 2 Ω u D)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (ψ - u) 2 (volume.restrict Ω) < ε ∧
      ∀ i : Fin 3, eLpNorm (partialDeriv i ψ - D (Pi.single i 1)) 2 (volume.restrict Ω) < ε := by
  obtain ⟨ψ, -, hs⟩ := smooth_approximation hΩ
  obtain ⟨hψ, h, hd⟩ := hs u D hu
  obtain ⟨k, hk, hk'⟩ := ((h.eventually (gt_mem_nhds hε)).and
    (eventually_all.mpr fun i => (hd i).eventually (gt_mem_nhds hε))).exists
  exact ⟨ψ k u, (hψ k).1, (hψ k).2, hk, hk'⟩

-- The same essential-supremum constant works in every direction.
example {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : E 3 → ℝ) (D : (Fin 3 → ℕ) → E 3 → ℝ),
      IsSobolevWitness 3 2 Ω u D → ∀ i : Fin 3,
        eLpNorm (D (Pi.single i 1)) ⊤ (volume.restrict Ω) ≤
          C * witnessSobolevNorm 2 2 Ω (fun m => D (m + Pi.single i 1)) := by
  obtain ⟨C, hC, h⟩ := h2_sup_bound hΩ
  exact ⟨C, hC, fun _ _ hu i => h _ _ (partial_witness hu i)⟩
