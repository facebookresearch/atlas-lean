/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.FitchOpCount
meta import CSLibExt.Bioinformatics.Phylogenetics.FitchOpCount

/-!
# Tests for the operation count of Fitch's algorithm
-/

namespace CSLibExtTest.Bioinformatics.Phylogenetics.FitchOpCount

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Tree Parsimony

private def edge {S : Type} : S → S → Unit := fun _ _ => ()

-- A single leaf: `k` operations for its set and `k` for the choice of the root state.
example {L S R : Type*} [DecidableEq S] [Fintype S] (σ : L → S)
    (ch : {choose : Finset S → S // ∀ A : Finset S, A.Nonempty → choose A ∈ A}) (l : L) :
    fitchOpCount σ ch (leaf l : Tree L S R) = 2 * Fintype.card S := by
  simp [fitchOpCount, fitchOpCount.bottomUp, fitchOpCount.topDown, Nat.two_mul]

-- One state: `(1 + 1 + 3) + 1 + (1 + 1)`.
example (ch : {choose : Finset Unit → Unit // ∀ A : Finset Unit, A.Nonempty → choose A ∈ A}) :
    fitchOpCount id ch (node edge (leaf ()) edge (leaf ())) = 8 := by
  rfl

private def preferFalse :
    {choose : Finset Bool → Bool // ∀ A : Finset Bool, A.Nonempty → choose A ∈ A} :=
  ⟨fun A => if false ∈ A then false else true, by decide⟩

-- Two states, equal observations: `(2 + 2 + 5) + 2 + (1 + 1)`.
#guard fitchOpCount id preferFalse (node edge (leaf true) edge (leaf true)) = 13

-- Different observations: `(2 + 2 + 8) + 2 + (1 + 3)`, as one child cannot take the root state.
#guard fitchOpCount id preferFalse (node edge (leaf false) edge (leaf true)) = 18

-- The inner node costs 12 bottom-up and the root adds `2 + 5`. The root state is `true`, which the
-- inner node inherits (cost 1), but its left leaf does not (cost 3): `19 + 2 + (1 + (3 + 1) + 1)`.
#guard fitchOpCount id preferFalse
  (node edge (node edge (leaf false) edge (leaf true)) edge (leaf true)) = 27

end CSLibExtTest.Bioinformatics.Phylogenetics.FitchOpCount
