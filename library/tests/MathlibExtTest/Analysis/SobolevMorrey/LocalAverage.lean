/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.LocalAverage

open MeasureTheory Set
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

example {n : ℕ} {i : Fin n} {Ω : Set (E n)} (hΩ : IsOpen Ω) {x : E n} (hx : x ∈ Ω)
    {u v : E n → ℝ} (hu : IntegrableOn u Ω) (hv : IntegrableOn v Ω)
    (hw : IsWeakPartialDerivOn Ω i u v) (h : ∀ᵐ y ∂volume.restrict Ω, |u y| ≤ 1)
    (hd : ∀ᵐ y ∂volume.restrict Ω, |v y| ≤ 1) :
    ∃ f, ContDiff ℝ ∞ f ∧ |partialDeriv i f x| ≤ 1 ∧ ∀ y, |f y| ≤ 1 := by
  obtain ⟨a, b, hab, _⟩ := hw.smooth_approx hΩ isCompact_singleton (singleton_subset_iff.mpr hx)
    hu hv zero_le_one zero_le_one h hd
  obtain ⟨ha, _, h₁, h₂, he⟩ := hab 0
  exact ⟨a 0, ha, by rw [he (mem_singleton x)]; exact h₂ x, h₁⟩
