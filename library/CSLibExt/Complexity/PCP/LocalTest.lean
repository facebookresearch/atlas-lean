/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.OfFn

/-!
# Nonadaptive local tests

A nonadaptive local test reads a few positions of a proof, chosen by a random seed, and accepts or
rejects the answers it reads. This module defines local tests, the event that a test passes on a
seed, the acceptance probability under a uniform seed, the query trace of a seed, and the Shannon
information of a uniform seed.
-/

@[expose] public section

namespace LocalTestWanted

open scoped BigOperators

/-- A nonadaptive local test with proof positions `P`, alphabet `Γ`, seeds `R` and query
indices `Q` consists of a map `q : R × Q → P` and, for each seed `r`, a decision predicate
`D_r : Γ^Q → {0, 1}`. Query positions may repeat. -/
structure LocalTest (P Γ R Q : Type*) where
  query : R × Q → P
  decision : R → (Q → Γ) → Bool

/-- Whether the decision rule accepts the answers read from the proof. -/
def LocalTest.passes {P Γ R Q : Type*} (T : LocalTest P Γ R Q)
    (π : P → Γ) (r : R) : Prop :=
  T.decision r (fun i => π (T.query (r, i))) = true

/-- Acceptance probability under a uniform random seed. -/
noncomputable def LocalTest.acceptanceProb {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R Q) (π : P → Γ) : ℝ :=
  letI : MeasurableSpace R := ⊤
  (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset R)
    {r | T.passes π r}).toReal

/-- The query trace, retaining repeated positions and enumerating every query index once. -/
noncomputable def LocalTest.queryTrace {P Γ R Q : Type*} [Fintype Q]
    (T : LocalTest P Γ R Q) (r : R) : List P :=
  List.ofFn (fun i => T.query (r, (Fintype.equivFin Q).symm i))

/-- Shannon information in a uniform seed, measured in bits. -/
noncomputable def uniformSeedInformation (R : Type*) [Fintype R] [Nonempty R] : ℝ := by
  letI : MeasurableSpace R := ⊤
  let μ := MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset R)
  exact -(∑ r : R, (μ {r}).toReal * Real.logb 2 (μ {r}).toReal)

end LocalTestWanted
