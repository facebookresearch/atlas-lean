/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DeckTransformations

/-! # Normal covering maps -/

@[expose] public section

open Set

variable {E X : Type*} [TopologicalSpace E]

-- Separate the fibre condition from the local covering-map condition.
@[nolint docBlame] def DeckTransitiveOnFibres (p : E → X) : Prop :=
  ∀ e e' : E, p e = p e' → ∃ h : deck p, h • e = e'

/-- **Normal covering space.** A map $p:E\to X$ of topological spaces is a normal covering map
if it is a covering map and its deck transformations act transitively on each fibre:
for any $e,e'\in E$ with $p(e)=p(e')$, there is a deck transformation carrying $e$ to $e'$.
No surjectivity or connectedness is imposed; an empty fibre imposes no condition.

Source: [A. Hatcher, *Algebraic Topology* (author's online edition, §1.3, p. 70,
normal coverings; p. 56, empty fibres)][hatcher2022online]. -/
def IsNormalCoveringMap [TopologicalSpace X] (p : E → X) : Prop :=
  IsCoveringMap p ∧ DeckTransitiveOnFibres p

namespace IsCoveringMap

variable [TopologicalSpace X] {p : E → X}

-- When a covering is already given, only the fibre condition remains.
theorem isNormalCoveringMap_iff_deckTransitiveOnFibres (hp : IsCoveringMap p) :
    IsNormalCoveringMap p ↔ DeckTransitiveOnFibres p :=
  and_iff_right hp

-- Reuse the existing criterion, including its hypotheses on the total space.
theorem isNormalCoveringMap_iff_fundamentalGroup_range_normal [PathConnectedSpace E]
    [LocallyPathConnectedSpace E] (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) :
    IsNormalCoveringMap p ↔
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.Normal :=
  (hp.isNormalCoveringMap_iff_deckTransitiveOnFibres).trans
    (hp.forall_exists_deck_smul_eq_iff_normal e)

end IsCoveringMap
