/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Epsilon-nets of samples for classes of events

For a probability measure, a finite sequence is an ε-net for a class of measurable Boolean
functions at a positive threshold ε if it hits the true event of every member of the class whose
probability is at least ε.

## References

* David Haussler and Emo Welzl, *Epsilon-Nets and Simplex Range Queries*, Discrete &
  Computational Geometry 2 (1987), 127–151, §3, definition of an ε-net (p. 134).
  https://doi.org/10.1007/BF02187876
  The definition here uses an ambient probability measure, an indexed sample, and an inclusive
  cutoff in place of the paper's finite reference set, subset, and strict cutoff.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-- **Epsilon-net of a sample for a class of events.** Let `μ` be a probability measure and `G`
a Boolean concept class on `Z`, with each member measurable. A sequence `S : Fin m → Z` is an
ε-net exactly when `ε > 0` and for every `g ∈ G` whose true event has probability at least `ε`
under `μ`, there is an index `i` with `g (S i) = true`. No nonemptiness or distinctness condition
is imposed on the sequence. This is the probability-measure, sequence, and inclusive-cutoff
version of Haussler and Welzl (1987), §3, p. 134. -/
def IsSampleEpsilonNet (μ : Measure Z) [IsProbabilityMeasure μ] (G : ConceptClass Z Bool)
    (_hG : ∀ g ∈ G, Measurable g) (ε : ℝ) (S : Fin m → Z) : Prop :=
  0 < ε ∧ ∀ g ∈ G, ε ≤ μ.real (g ⁻¹' {true}) → ∃ i, g (S i) = true

variable {μ : Measure Z} [IsProbabilityMeasure μ] {G : ConceptClass Z Bool}
  {hG : ∀ g ∈ G, Measurable g} {ε : ℝ} {S : Fin m → Z}

/-- **A heavy event has a hit.** Let `G` be a Boolean concept class with measurable members.
If `S` is an ε-net for `G` under the probability measure `μ`, each member whose true event has
probability at least `ε` is true at some sample index. -/
theorem IsSampleEpsilonNet.exists_hit (h : IsSampleEpsilonNet μ G hG ε S)
    {g : Z → Bool} (hg : g ∈ G) (hε : ε ≤ μ.real (g ⁻¹' {true})) :
    ∃ i, g (S i) = true :=
  h.2 g hg hε

/-- **Epsilon-nets via missed events.** For a probability measure `μ` and a Boolean concept class
`G` with measurable members, `S` is an ε-net for `G` exactly when `ε` is positive and each member
that is false at every sample index has true-event probability strictly below `ε`. -/
theorem isSampleEpsilonNet_iff_missed_lt : IsSampleEpsilonNet μ G hG ε S ↔
    0 < ε ∧ ∀ g ∈ G, (∀ i, g (S i) = false) → μ.real (g ⁻¹' {true}) < ε := by
  constructor
  · intro h
    refine ⟨h.1, fun g hg hmiss => lt_of_not_ge fun hε => ?_⟩
    obtain ⟨i, hi⟩ := h.exists_hit hg hε
    simp [hmiss i] at hi
  · rintro ⟨hpos, hlight⟩
    refine ⟨hpos, fun g hg hε => ?_⟩
    by_contra! hmiss
    exact (not_lt_of_ge hε) (hlight g hg fun i => Bool.eq_false_iff.mpr (hmiss i))

end Cslib.MachineLearning.PACLearning
