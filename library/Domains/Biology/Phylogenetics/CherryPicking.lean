/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CherryCoverCharacterization
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Shortlex
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Logic.Equiv.Defs

/-!
# Cherry picking on directed multigraphs

The vertices are arc endpoints. Internal names are natural numbers, with zero reserved for the
root. Leaves are named by their taxa. We use `CherryCover.parents` and `CherryCover.children`
on the support, but degrees and deletion count copies of each arc.

## References

* [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
  (§§2–2.2, Definitions 1 and 3–9)][janssenMurakami2020cherry].
-/

public section

namespace Phylogenetics.CherryPicking

open CherryCover (parents children)

/-- Arc data for a finite network with taxon names in `X`. The root is `inl 0`, other internal
vertices have names `inl n` with `n > 0`, and `inr x` represents the leaf labelled by `x`.
Repeated arcs are retained. The degree and acyclicity conditions belong to `IsPickingNetwork`.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(Definition 1)][janssenMurakami2020cherry]. -/
abbrev CherryNet (X : Type*) := Multiset ((ℕ ⊕ X) × (ℕ ⊕ X))

variable {X : Type*} [DecidableEq X]

private def multiplicityIn (G : CherryNet X) (v : ℕ ⊕ X) : ℕ :=
  (G.filter fun e => e.2 = v).card

private def multiplicityOut (G : CherryNet X) (v : ℕ ⊕ X) : ℕ :=
  (G.filter fun e => e.1 = v).card

/-- A planted phylogenetic network. Arcs increase in rank. The root has degree pair `(0,1)`
(incoming, outgoing). Each other internal vertex has one incoming and at least two outgoing
arcs, or at least two incoming and one outgoing arc. Each taxon present has degree pair `(1,0)`.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(Definition 1)][janssenMurakami2020cherry]. -/
def IsPickingNetwork (G : CherryNet X) : Prop :=
  (∃ rank : ℕ ⊕ X → ℕ, ∀ e ∈ G, rank e.1 < rank e.2) ∧
    multiplicityIn G (.inl 0) = 0 ∧ multiplicityOut G (.inl 0) = 1 ∧
    ∀ v ∈ (G.map Prod.fst).toFinset ∪ (G.map Prod.snd).toFinset, v ≠ .inl 0 →
      let i := multiplicityIn G v
      let o := multiplicityOut G v
      match v with
      | .inl _ => (i = 1 ∧ 2 ≤ o) ∨ (2 ≤ i ∧ o = 1)
      | .inr _ => i = 1 ∧ o = 0

/-- Taxa occurring as arc heads, the leaf set of a planted phylogenetic network. -/
def cherryTaxa (G : CherryNet X) : Finset X :=
  (G.filterMap fun e => e.2.getRight?).toFinset

/-- Reticulation number: sum of the excess of indegree over one at each arc head, counting
parallel incoming arcs separately.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(§2, p. 3)][janssenMurakami2020cherry]. -/
def pickingReticulations (G : CherryNet X) : ℕ :=
  G.card - (G.map Prod.snd).toFinset.card

-- Only used at a present leaf. Its parent set is a singleton.
private def stemParent (G : CherryNet X) (x : X) : ℕ ⊕ X :=
  .inl ((parents G.toFinset (.inr x)).sup (Sum.elim id fun _ => 0))

private def suppressUnary (G : CherryNet X) (v : ℕ ⊕ X) : CherryNet X :=
  if multiplicityIn G v = 1 ∧ multiplicityOut G v = 1 then
    (G.filter fun e => e.1 ≠ v ∧ e.2 ≠ v) +
      ((parents G.toFinset v).product (children G.toFinset v)).val
  else G

/-- Reduce a pair of distinct present leaves in a planted network. For siblings, remove the
first leaf. If the second parent is a tree vertex with an arc to the reticulation above the
first leaf, remove one such arc instead. Suppress any parent left with one incoming and one
outgoing arc. All other pairs, including pairs involving missing taxa, have no effect.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(Definitions 3–4)][janssenMurakami2020cherry]. -/
def pickPair (G : CherryNet X) (p : X × X) : CherryNet X :=
  if p.1 ≠ p.2 ∧ p.1 ∈ cherryTaxa G ∧ p.2 ∈ cherryTaxa G then
    let a := stemParent G p.1
    let b := stemParent G p.2
    if a = b then suppressUnary (G.erase (a, .inr p.1)) a
    else if 2 ≤ multiplicityIn G a ∧ 2 ≤ multiplicityOut G b ∧ (b, a) ∈ G then
      suppressUnary (suppressUnary (G.erase (b, a)) a) b
    else G
  else G

/-- A cherry-picking sequence has unequal entries in each pair. Each second entry either
occurs later as a first entry or equals the last second entry. The empty list qualifies.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(Definitions 6–7)][janssenMurakami2020cherry]. -/
def IsCPS (S : List (X × X)) : Prop :=
  ∀ A p B, S = A ++ p :: B → p.1 ≠ p.2 ∧
    (p.2 ∈ B.map Prod.fst ∨ S.getLast?.map Prod.snd = some p.2)

/-- A list of pairs on the original leaf set reduces a network if processing it from left to
right leaves precisely one arc, from the root to a leaf. Ineffective steps are allowed.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(§2.1.1, p. 4)][janssenMurakami2020cherry]. -/
def PicksToLeaf (G : CherryNet X) (S : List (X × X)) : Prop :=
  (∀ p ∈ S, p.1 ∈ cherryTaxa G ∧ p.2 ∈ cherryTaxa G) ∧
    ∃ z : X, S.foldl pickPair G = {(.inl 0, .inr z)}

/-- A cherry-picking network is a planted phylogenetic network reducible to a single root arc
by a cherry-picking sequence, possibly empty.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(Definition 7)][janssenMurakami2020cherry]. -/
def IsCPN (G : CherryNet X) : Prop :=
  IsPickingNetwork G ∧ ∃ S, IsCPS S ∧ PicksToLeaf G S

/-- Each pair changes the network left by the preceding pairs. This does not require that
the final network be a single root arc.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(§2.1, p. 6)][janssenMurakami2020cherry]. -/
def EffectivePicks (G : CherryNet X) (S : List (X × X)) : Prop :=
  ∀ (A : List (X × X)) p B, S = A ++ p :: B →
    pickPair (A.foldl pickPair G) p ≠ A.foldl pickPair G

/-- A minimal cherry-picking sequence for a network is one that reduces it to a root arc
without any ineffective step.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(§2.1, p. 6)][janssenMurakami2020cherry]. -/
def IsMinimalCPS (G : CherryNet X) (S : List (X × X)) : Prop :=
  IsCPS S ∧ PicksToLeaf G S ∧ EffectivePicks G S

/-- A least minimal cherry-picking sequence for a network. Compare lengths first, then use
lexicographic order on lists, comparing each pair first by its first taxon, then by its second.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(§3.2, p. 13)][janssenMurakami2020cherry]. -/
def IsSmallestCPS [LT X] (G : CherryNet X) (S : List (X × X)) : Prop :=
  IsMinimalCPS G S ∧ ∀ T, IsMinimalCPS G T →
    S = T ∨ List.Shortlex (Prod.Lex (· < ·) (· < ·)) S T

/-- An isomorphism of networks permutes internal names, fixes the root and all taxa, and
preserves directed arc multiplicities. Names not used by either network are immaterial. -/
def PickingIso (G H : CherryNet X) : Prop :=
  ∃ f : Equiv.Perm ℕ, f 0 = 0 ∧ G.map (Prod.map (Sum.map f id) (Sum.map f id)) = H

-- When reuse is off, insert a fresh internal vertex just above x.
private def prepareStem (G : CherryNet X) (x : X) (reuse : Prop) (v : ℕ ⊕ X)
    (H : CherryNet X) : Prop :=
  let a := stemParent G x
  (reuse ∧ v = a ∧ H = G) ∨
    (¬ reuse ∧ (∃ n : ℕ, v = .inl (n + 1)) ∧ multiplicityIn G v = 0 ∧
      multiplicityOut G v = 0 ∧ H = (a, v) ::ₘ (v, .inr x) ::ₘ G.erase (a, .inr x))

private def AdjoinsPair (R : Bool × Bool × Bool) (G : CherryNet X) (p : X × X)
    (H : CherryNet X) : Prop :=
  let present := p.1 ∈ cherryTaxa G
  let fuseTree := if present then R.2.2 else R.1
  p.1 ≠ p.2 ∧ p.2 ∈ cherryTaxa G ∧ ∃ q K,
    prepareStem G p.2 (fuseTree ∧ 2 ≤ multiplicityOut G (stemParent G p.2)) q K ∧
    if present then
      ∃ r L, prepareStem K p.1 (R.2.1 ∧ 2 ≤ multiplicityIn G (stemParent G p.1)) r L ∧
        H = (q, r) ::ₘ L
    else H = (q, .inr p.1) ::ₘ K

/-- Build from a single root arc to `z`, processing pairs from right to left. For `(x,y)`,
`y` must already be present. If `x` is absent, attach it beside `y`. Otherwise add an arc
from a tree vertex above `y` to a reticulation above `x`. Each attachment subdivides the
corresponding leaf arc unless the rule requires reusing the parent. The three flags require
reuse, when the parent has the right type, of the tree parent for a new leaf, the reticulation
for an existing leaf, and the tree parent for an existing leaf, respectively. Fresh names are
arbitrary. For a nonempty sequence, `z` must be the second entry of the last pair.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(Definitions 5–8)][janssenMurakami2020cherry]. -/
def BuiltBy (R : Bool × Bool × Bool) (z : X) : List (X × X) → CherryNet X → Prop
  | [], G => G = {(.inl 0, .inr z)}
  | p :: S, G => ∃ H, BuiltBy R z S H ∧ AdjoinsPair R H p G

/-- Membership in the class specified by a fixed triple of attachment flags: a cherry-picking
network obtained by that rule from some cherry-picking sequence.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(Definition 8)][janssenMurakami2020cherry]. -/
def InPickingClass (R : Bool × Bool × Bool) (G : CherryNet X) : Prop :=
  IsCPN G ∧ ∃ z S, IsCPS S ∧ BuiltBy R z S G

/-- A construction class is reconstructible on a given leaf set if two members with that leaf
set admitting a common minimal cherry-picking sequence are isomorphic with labels fixed.

Source: [R. Janssen and Y. Murakami, *On Cherry-picking and Network Containment*
(Definition 9)][janssenMurakami2020cherry]. -/
def ReconstructibleOn (R : Bool × Bool × Bool) (T : Finset X) : Prop :=
  ∀ G H : CherryNet X, cherryTaxa G = T → cherryTaxa H = T →
    InPickingClass R G → InPickingClass R H →
    ∀ S, IsMinimalCPS G S → IsMinimalCPS H S → PickingIso G H

end Phylogenetics.CherryPicking
