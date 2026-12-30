/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Poisson counts on a support set

`PoissonCountsOn` specifies an a.e. measurable random measure supported almost surely on `D`:
the intensity restricted to `D` is σ-finite, and disjoint measurable subsets of finite intensity
have independent Poisson counts with those intensities. The module also defines the gamma jump
intensity and the squared-share average obtained by adding a fixed number of families.
-/

@[expose] public section

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Finite Poisson marginals with independent counts on disjoint cells of a support set.
The intensity on this support is sigma-finite, and the sample has no mass off it. -/
def PoissonCountsOn {E Θ : Type*} [MeasurableSpace E] [MeasurableSpace Θ] (Q : Measure Θ)
    (W : Θ → Measure E) (ν : Measure E) (D : Set E) : Prop :=
  SigmaFinite (ν.restrict D) ∧
  AEMeasurable W Q ∧
  (∀ᵐ θ ∂Q, W θ Dᶜ = 0) ∧
  (∀ s : Set E, MeasurableSet s → s ⊆ D → ν s < ⊤ →
    HasLaw (fun θ => W θ s)
      (Measure.map (fun j : ℕ => (j : ℝ≥0∞))
        (poissonMeasure ⟨(ν s).toReal, ENNReal.toReal_nonneg⟩)) Q) ∧
  (∀ m : ℕ, ∀ s : Fin m → Set E,
    (∀ i, MeasurableSet (s i) ∧ s i ⊆ D ∧ ν (s i) < ⊤) →
    Pairwise (fun i j => Disjoint (s i) (s j)) →
    iIndepFun (fun i θ => W θ (s i)) Q)

/-- Gamma jump intensity on the positive real axis, parametrized by the exponential rate. -/
noncomputable def gammaJumpIntensity (rate shape : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity
    (fun r => ENNReal.ofReal (shape / r * Real.exp (-(rate * r))))

/-- Expected squared shares when a fixed count of extra families is adjoined to fixed
first and second size sums. -/
noncomputable def augmentedShare {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ)
    (ω : ℕ → Θ → ℝ) (j : ℕ) (total squares : ℝ) : ℝ :=
  ∫ x, ((∑ i ∈ Finset.range j, (ω i x) ^ 2) + squares) /
    ((∑ i ∈ Finset.range j, ω i x) + total) ^ 2 ∂Q

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
