/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CherryPicking

/-!
# Minimal cherry-picking sequences and reconstructible network classes

The target concerns planted networks with finitely many arcs, including parallel arcs.
The taxon type supplies the order; each network uses just its finite set of leaf labels.
-/

namespace Phylogenetics.CherryPicking

/-- For a planted phylogenetic multigraph with $n$ leaves, let $r$ be the sum of indegree
minus one over its reticulations. A list of pairs of its taxa reduces it if the successive
steps leave just the root and one leaf joined by a single arc. For distinct siblings $(x,y)$
delete $x$. If the tree parent of $y$ has an arc to the reticulation parent of $x$, remove
one copy of that arc instead. Splice out parents left with one incoming and one outgoing arc.
Every other pair has no effect, including a pair with a missing taxon.

Every shortest reducing list has length $n+r-1$ and is a cherry-picking sequence (CPS): the
entries of each pair differ and each second entry occurs later as a first entry or equals the
final second entry. This allows the empty list. A cherry-picking network (CPN) admits a
reducing CPS. On a CPN, any prefix of a CPS whose steps all change the current network extends
to a minimal CPS, meaning a reducing CPS with no ineffective step. Each effective first step
leaves a CPN.

Given a total order on taxa, each CPN has a unique least minimal CPS. Compare lengths first,
then the first differing pair, using its first entry before its second. For each of eight
rules, reversing a CPS builds a unique CPN up to isomorphism preserving labels and arc
multiplicities. Start with the final second entry as the sole leaf, specifying its label
separately for the empty list. Attach a missing $x$ beside $y$ or, if $x$ is present, add
an arc from above $y$ to above $x$. Three independent flags select reuse of a suitable parent
rather than subdivision: the tree parent for a new leaf, and the reticulation and tree parent
for a new arc. A rule defines a reconstructible class on a leaf set when a common minimal CPS
forces isomorphism of members on that set. Within such a class two members are isomorphic
exactly when they have the same least minimal CPS.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(§§2–3, Definitions 1 and 3–9, Lemma 4, Proposition 1, Theorems 1–2 and
Corollary 2)][janssenMurakami2020cherry]. -/
public theorem_wanted minimal_picking_and_reconstruction (X : Type*) :
    (∀ [DecidableEq X] (G : CherryNet X) S, IsPickingNetwork G → PicksToLeaf G S →
      (∀ T, PicksToLeaf G T → S.length ≤ T.length) →
      IsCPS S ∧ S.length = (cherryTaxa G).card + pickingReticulations G - 1) ∧
    (∀ [DecidableEq X] (G : CherryNet X), IsCPN G →
      (∀ P, (∃ Q, IsCPS (P ++ Q)) → EffectivePicks G P →
        ∃ S, IsMinimalCPS G S ∧ P.IsPrefix S) ∧
      (∀ p, pickPair G p ≠ G → IsCPN (pickPair G p))) ∧
    (∀ [LinearOrder X] (G : CherryNet X), IsCPN G → ∃! S, IsSmallestCPS G S) ∧
    (∀ [DecidableEq X] (R : Bool × Bool × Bool) (S : List (X × X)) (z : X), IsCPS S →
      (S = [] ∨ S.getLast?.map Prod.snd = some z) →
      ∃ G, BuiltBy R z S G ∧ IsCPN G ∧ ∀ H, BuiltBy R z S H → PickingIso G H) ∧
    (∀ [LinearOrder X] R (G H : CherryNet X), cherryTaxa G = cherryTaxa H →
      ReconstructibleOn R (cherryTaxa G) → InPickingClass R G → InPickingClass R H →
      (PickingIso G H ↔ ∃ S, IsSmallestCPS G S ∧ IsSmallestCPS H S))

end Phylogenetics.CherryPicking
