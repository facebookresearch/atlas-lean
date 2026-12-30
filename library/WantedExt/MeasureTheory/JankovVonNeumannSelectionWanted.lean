/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Jankov–von Neumann selection theorem

An analytic subset of a product of Polish spaces has a selector over its projection that is
measurable for the smallest σ-algebra containing the analytic sets.

The smallest σ-algebra containing the analytic subsets of `X` is written inline as
`MeasurableSpace.generateFrom {s : Set X | AnalyticSet s}`, and Borel subsets of `Y` as the
measurable sets of `borel Y`, so the statement fixes no measurable structure on `X` or `Y`.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.MeasureTheory.JankovVonNeumannSelectionWanted

/-- **Jankov–von Neumann selection theorem.** Let `X` and `Y` be Polish spaces and let
`A ⊆ X × Y` be analytic (`MeasureTheory.AnalyticSet`). Then there is a function `φ` from the
projection `Prod.fst '' A` of `A` to `Y` with `(x, φ x) ∈ A` for every `x` in the projection,
such that for every Borel set `B ⊆ Y` the preimage `φ ⁻¹' B`, viewed as a subset of `X`, belongs
to the smallest σ-algebra on `X` containing the analytic subsets of `X`.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press (1978), Section 7.7, Proposition 7.49 (not read; unverified). The source states
this for Borel spaces; it is stated here for Polish spaces. -/
public theorem_wanted jankovVonNeumann_selection {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
    {A : Set (X × Y)} (hA : AnalyticSet A) :
    ∃ φ : Prod.fst '' A → Y, (∀ x : Prod.fst '' A, ((x : X), φ x) ∈ A) ∧
      ∀ B : Set Y, MeasurableSet[borel Y] B →
        MeasurableSet[MeasurableSpace.generateFrom {s : Set X | AnalyticSet s}]
          (Subtype.val '' (φ ⁻¹' B))

end MathlibExt.MeasureTheory.JankovVonNeumannSelectionWanted
