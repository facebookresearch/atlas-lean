/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.Conservative

/-! # Poincaré recurrence on an invariant exhaustion -/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory.MeasurePreserving

/-- Let the space have a second-countable topology in which every open set is measurable.
If a measure-preserving map has a countable cover by invariant measurable sets of finite measure,
almost every orbit returns to every neighborhood of its starting point infinitely often.
The ambient measure itself need not be finite.

Sources: O. Sarig, *Lecture Notes on Ergodic Theory*, Theorem 1.1, applied on each set in the
cover, and the countable-basis form of Poincaré recurrence. -/
theorem ae_frequently_mem_nhds_of_invariant_cover {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {f : X → X} (hf : MeasurePreserving f μ μ) (S : ℕ → Set X) (hm : ∀ k, MeasurableSet (S k))
    (hfinite : ∀ k, μ (S k) ≠ ⊤) (hinv : ∀ k, f ⁻¹' S k = S k) (hcover : ∀ x, ∃ k, x ∈ S k) :
    ∀ᵐ x ∂μ, ∀ s ∈ 𝓝 x, ∃ᶠ n in atTop, f^[n] x ∈ s := by
  have h (k : ℕ) : ∀ᵐ x ∂μ, x ∈ S k → ∀ s ∈ 𝓝 x, ∃ᶠ n in atTop, f^[n] x ∈ s := by
    let : IsFiniteMeasure (μ.restrict (S k)) := isFiniteMeasure_restrict.mpr (hfinite k)
    have hpres := hf.restrict_preimage (hm k)
    rw [hinv k] at hpres
    exact ae_imp_of_ae_restrict hpres.conservative.ae_frequently_mem_of_mem_nhds
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨k, hk⟩ := hcover x
  exact hx k hk

end MeasureTheory.MeasurePreserving
