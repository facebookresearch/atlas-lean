/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Trace

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

-- Zero interior energy forces the boundary restriction to vanish in square mean.
example {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (h : ∫ x in Ω, f x ^ 2 = 0)
    (hd : ∀ i, ∫ x in Ω, (partialDeriv i f x) ^ 2 = 0) :
    (∫ x, f x ^ 2 ∂surfaceMeasure Ω) = 0 := by
  obtain ⟨_, _, hb⟩ := smooth_trace_bound hΩ
  exact le_antisymm (by simpa [h, hd] using hb f hf hc) (integral_nonneg fun _ => sq_nonneg _)

-- The trace is needed independently of any boundary exchange coefficient.
example {Ω : Set (E 3)} (hΩ : IsBoundedC3Domain Ω) {T : ℝ} {w : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (hw : Measurable (Function.uncurry w))
    (h : IsBochnerSobolev 1 2 2 Ω T w D) :
    ∃ g : ℝ → E 3 → ℝ, Measurable (Function.uncurry g) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), IsTraceOn 2 Ω (w t) (fun α => D α t) (g t) := by
  obtain ⟨g, hg, ht⟩ := measurable_trace hΩ hw
  exact ⟨g, hg, h.2.2.1.mono fun t hD => ht t _ hD⟩
