/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs

/-!
# Definitions moved from `MaxBisectionPlanarWanted`

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MaxBisectionPlanarWanted` and the modules
importing it use, moved here from that module so that their proofs can import them from
`CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxBisectionPlanar

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance)

/-- A bisection: a side `A = S` with `|A| = ⌊|V| / 2⌋` (so `B = V - S` has `|B| = |A|` or
`|B| = |A| + 1`), and at least `K` edges with one endpoint in `A` and the other in `B`. -/
def MaxBisectionFeasible (i : MaxCutInstance) : Prop :=
  ∃ S : Finset ℕ, (∀ v ∈ S, v < i.1) ∧ S.card = i.1 / 2 ∧
    ∃ cut : List (ℕ × ℕ), cut.Sublist i.2.1 ∧ i.2.2 ≤ cut.length ∧
      ∀ e ∈ cut, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)

end MetaMathlibExt.Complexity.NPComplete.MaxBisectionPlanar
