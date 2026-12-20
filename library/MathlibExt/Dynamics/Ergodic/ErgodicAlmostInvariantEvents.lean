/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Ergodic.ErgodicStructure

/-!
# Ergodicity tested on almost-invariant events

For a measure-preserving map `T` of a probability space, every invariant set has measure `0` or
`1` if and only if every measurable set `B` with `μ (T⁻¹ B ∆ B) = 0` has measure `0` or `1`.

## Main results

* `StatMech.ErgodicStructure.invariantsTrivial_iff_forall_measure_symmDiff_preimage_eq_zero`.

## Implementation notes

The forward direction goes through Mathlib's `Ergodic`, which `ergodic_iff_invariantsTrivial`
gives for a measure-preserving `T`. Mathlib's `PreErgodic.prob_eq_zero_or_one` already covers the
sets that are invariant up to a null set, and `measure_symmDiff_eq_zero_iff` turns
`μ (T⁻¹ B ∆ B) = 0` into `T⁻¹ B =ᵐ[μ] B`. The backward direction applies the hypothesis to an
invariant set, whose symmetric difference with its preimage is empty.

## References

* [K. Dajani and S. Dirksin, *A Simple Introduction to Ergodic Theory* (Definition 1.6.1 and
  Theorem 1.6.1, (i) and (ii), p. 20) (not read; unverified)][dajani2008ergodic]
-/

@[expose] public section

open MeasureTheory
open scoped symmDiff

namespace StatMech

namespace ErgodicStructure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- **Ergodicity tested on almost-invariant events.** Let $(X, \mathcal{F}, \mu)$ be a
probability space and $T : X \to X$ a measurable map that preserves $\mu$, that is,
$\mu(T^{-1}A) = \mu(A)$ for every $A \in \mathcal{F}$. For sets $E, F \subseteq X$ write
$E \,\triangle\, F = (E \setminus F) \cup (F \setminus E)$ for their symmetric difference.
Then every $A \in \mathcal{F}$ with $T^{-1}A = A$ has $\mu(A) = 0$ or $\mu(A) = 1$ if and only
if every $B \in \mathcal{F}$ with $\mu(T^{-1}B \,\triangle\, B) = 0$ has $\mu(B) = 0$ or
$\mu(B) = 1$.

The forward implication is Mathlib's `PreErgodic.prob_eq_zero_or_one`, applied to the ergodic map
that `StatMech.ErgodicStructure.ergodic_iff_invariantsTrivial` gives; the converse is the case of
an invariant set.

Source: [K. Dajani and S. Dirksin, *A Simple Introduction to Ergodic Theory* (Definition 1.6.1
and Theorem 1.6.1, (i) and (ii), p. 20) (not read; unverified)][dajani2008ergodic]. -/
theorem invariantsTrivial_iff_forall_measure_symmDiff_preimage_eq_zero [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    InvariantsTrivial T μ ↔
      ∀ B : Set α, MeasurableSet B → μ ((T ⁻¹' B) ∆ B) = 0 → μ B = 0 ∨ μ B = 1 := by
  constructor
  · intro h B hB h0
    have hE : Ergodic T μ := ergodic_iff_invariantsTrivial.mpr ⟨hT, h⟩
    exact hE.toPreErgodic.prob_eq_zero_or_one hB.nullMeasurableSet
      (measure_symmDiff_eq_zero_iff.mp h0)
  · intro h s hs
    obtain ⟨hsm, hsinv⟩ := MeasurableSpace.measurableSet_invariants.mp hs
    exact h s hsm (by rw [hsinv, symmDiff_self, Set.bot_eq_empty, measure_empty])

end ErgodicStructure

end StatMech
