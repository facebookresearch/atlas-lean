/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import Mathlib.Data.Nat.Dist

/-!
# Bounded states for maximum parsimony distance

The statements use a binary tree rooted at a subdivision of an edge to represent each unrooted
binary phylogenetic tree. The edge weights are ignored by Fitch's algorithm.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.Phylogenetics.BoundedStatesParsimonyDistanceWanted

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning (Tree)
open Cslib.Bioinformatics.Phylogenetics.Parsimony (fitch)

variable {X S : Type*}

def leafLabels : Tree X S Unit → Multiset X
  | .leaf x => {x}
  | .node _ l _ r => leafLabels l + leafLabels r

def HasTaxa [Fintype X] (T : Tree X S Unit) : Prop :=
  leafLabels T = (Finset.univ : Finset X).val

variable [Fintype X]

def stateCount (χ : X → Fin (Fintype.card X)) : ℕ :=
  (Finset.univ.image χ).card

def IsConvex (T : Tree X (Fin (Fintype.card X)) Unit) (χ : X → Fin (Fintype.card X)) : Prop :=
  (fitch χ T).2 = stateCount χ - 1

def scoreDifference (T₁ T₂ : Tree X (Fin (Fintype.card X)) Unit)
    (χ : X → Fin (Fintype.card X)) : ℕ :=
  Nat.dist (fitch χ T₁).2 (fitch χ T₂).2

open Classical in
noncomputable def maxParsimonyDistance (T₁ T₂ : Tree X (Fin (Fintype.card X)) Unit) : ℕ :=
  Finset.univ.sup (scoreDifference T₁ T₂)

/-- Fischer, Kelk and Vazquez Alferez's bounded-states theorem for maximum parsimony distance.

For unrooted binary phylogenetic trees on the same finite taxon set `X`, each taxon occurs
exactly once as a leaf. The trees are represented by rooting at an edge subdivision, with
`|X| ≥ 2`. Characters map `X` to `Fin |X|` (enough labels for every partition of the taxa).
The parsimony score `ℓ(T, χ)` is the minimum number of changing edges over extensions of `χ`,
computed by Fitch's algorithm. Write `d` for the maximum absolute score difference over
characters. A character is convex on `T` if `ℓ(T, χ) = |χ(X)| - 1`, equivalently if `χ` extends
to a vertex labeling in which each state class induces a connected subtree.

If `d ≥ 1`, a character convex on at least one tree attains `d` with at most `2d` states.
For every positive integer `r`, there is a pair on `4r` taxa at distance `r` for which a
convex character with exactly `r + 1` states attains `r`, but every character with at most
`r` states that is convex on at least one tree has score difference strictly less than `r`.

Source: [M. Fischer, S. Kelk and S. Vazquez Alferez, *A strengthened bound on the number of
states required to characterize maximum parsimony distance*, Theoretical Computer Science 1080
(2026), 116057 (Improved Bounded States Theorem, §§2 and 4;
Proposition 1)][fischerkelkvazquezalferez2026strengthened] (not read; unverified). -/
theorem_wanted boundedStatesParsimonyDistance :
    (∀ (X : Type) [Fintype X] (T₁ T₂ : Tree X (Fin (Fintype.card X)) Unit),
      2 ≤ Fintype.card X → HasTaxa T₁ → HasTaxa T₂ →
      1 ≤ maxParsimonyDistance T₁ T₂ →
      ∃ χ, (IsConvex T₁ χ ∨ IsConvex T₂ χ) ∧
        scoreDifference T₁ T₂ χ = maxParsimonyDistance T₁ T₂ ∧
        stateCount χ ≤ 2 * maxParsimonyDistance T₁ T₂) ∧
    ∀ r : ℕ, 1 ≤ r →
      ∃ (T₁ T₂ : Tree (Fin (4 * r)) (Fin (Fintype.card (Fin (4 * r)))) Unit),
        HasTaxa T₁ ∧ HasTaxa T₂ ∧ maxParsimonyDistance T₁ T₂ = r ∧
        (∃ χ, (IsConvex T₁ χ ∨ IsConvex T₂ χ) ∧
          scoreDifference T₁ T₂ χ = r ∧ stateCount χ = r + 1) ∧
        (∀ χ, (IsConvex T₁ χ ∨ IsConvex T₂ χ) → stateCount χ ≤ r →
          scoreDifference T₁ T₂ χ < r)

end WantedExt.Biology.Phylogenetics.BoundedStatesParsimonyDistanceWanted
