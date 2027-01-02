/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SevastyanovLongestEdges
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Generations and neutral labels in a Bellman–Harris population

Use the word tree of `SevastyanovTree` with a product law for lifetime and offspring count.
An address records one index per ancestral division, most recent first. A separate mark at
birth decides loss of a label; it has no effect on the underlying tree.

The ATLAS page cited below credits Gianfelice Meli, Tom S. Weber and Ken R. Duffy,
*Sample path properties of the average generation of a Bellman–Harris process*, Journal of
Mathematical Biology 79 (2019), 673–704, numbering of arXiv:1807.07031, Section 3,
Proposition 2, Theorems 2–4 and Corollary 3 (not read; unverified).
-/

@[expose] public section

open SevastyanovTree

namespace BellmanHarris

/-- Population size `Z(t)` as a real number. Count each individual from birth inclusive to
its death exclusive. The cardinality defaults to zero on an infinite living set.

Source: ATLAS, *Almost-sure convergence of the average generation of a Bellman–Harris process*,
setting. -/
noncomputable def population (ω : Marks) (t : ℝ) : ℝ :=
  (edges ω t .pendant).ncard

/-- Total generation `G(t)`: sum the depths of the living individuals, counting the founder
at depth zero. The finite-support sum defaults to zero on an infinite living set.

Source: ATLAS, *Almost-sure convergence of the average generation of a Bellman–Harris process*,
setting. -/
noncomputable def totalGeneration (ω : Marks) (t : ℝ) : ℝ :=
  ∑ᶠ u ∈ edges ω t .pendant, (u.length : ℝ)

/-- The founder carries the label. A child retains it exactly when its parent still has it and
its own mark is at least `p`. With independent uniform marks and `0 ≤ p ≤ 1`, each child
of a labelled parent loses the label with probability `p`.

Source: ATLAS, *Almost-sure convergence of the average generation of a Bellman–Harris process*,
label convention in the almost-sure convergence theorem; uniform marks implement the loss trial. -/
def RetainsLabel (U : List ℕ → unitInterval) (p : ℝ) : List ℕ → Prop
  | [] => True
  | i :: u => RetainsLabel U p u ∧ p ≤ (U (i :: u) : ℝ)

/-- `Z⁺(t)` counts the living individuals whose line from the founder has never lost the
label at threshold `p`. As for `population`, an infinite count is represented by zero.

Source: ATLAS, *Almost-sure convergence of the average generation of a Bellman–Harris process*,
label convention in the almost-sure convergence theorem. -/
noncomputable def labelledPopulation (ω : Marks) (U : List ℕ → unitInterval) (p t : ℝ) : ℝ :=
  ({u ∈ edges ω t .pendant | RetainsLabel U p u} : Set (List ℕ)).ncard

end BellmanHarris
