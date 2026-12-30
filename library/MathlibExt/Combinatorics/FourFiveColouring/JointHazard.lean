/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TriangleIncidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting labels at an anchor

On a finite vertex set, sum the support capacity bound over all possible neighbours of the
anchor to bound the number of incident labels.
-/

@[expose] public section

namespace FourFiveColouring

namespace JointHazard

open Finset TriangleIncidence

/-- **Labels incident to an original vertex.** For the finite catalogue $H$, the labels at anchor
$x$ form the union over $u$ of the labels owning the edge $xu$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def atAnchor {V C E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Chart E V C) (H : Finset E) (x : V) := univ.biUnion (G.edge H x)

/-- **Bounding the number of labels at an anchor.** On $n$ original vertices, if each support
coordinate has degree at most $d$ in $H$, then at most $nd$ labels of $H$ are incident to $x$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem card_atAnchor {V C E : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableEq E]
    (G : Chart E V C) (H : Finset E) (x : V) {d : ℕ} (hc : G.Cap H d) :
    (atAnchor G H x).card ≤ Fintype.card V * d := by
  simpa only [atAnchor,card_univ] using card_biUnion_le_card_mul univ _ d
    (fun u _ => G.edge_le H hc x u)

end JointHazard

attribute [inherit_doc JointHazard.atAnchor] JointHazard.atAnchor.eq_1

end FourFiveColouring
