/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction

public section

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.PlainKPebbleGameWanted

open MetaMathlibExt.Complexity.CSP

/-- **The plain $k$-pebble game.** Let $k\ge 1$ and let $\mathcal A,\mathcal B$ be finite
structures with nonempty domains $A,B$ over the same finite relational signature of positive
arities. These hypotheses restrict the inputs, not the construction of a round.

The board starts empty, or with labels $1,\ldots,m$ on the corresponding entries of two
specified tuples of length $m\le k$. In a round, player I chooses a label and an element of
either structure. Player II chooses an element of the other structure. The resulting pair,
with its $A$-coordinate first, replaces the pair at that label; no other label changes.

Player II survives a finite history or wins an infinite play precisely when every position,
including the initial one, is a local isomorphism: its occupied pairs form the graph of an
injective partial map $f$, and every relation holds of a tuple in the domain of $f$ if and
only if it holds of the image tuple. A strategy gives II's reply from the preceding rounds
and I's current move. It is winning precisely when every play consistent with it satisfies
this condition.

Source: M. Grohe and M. Otto, *Pebble Games and Linear Equations*, Journal of Symbolic Logic
80 (2015), 797–844. -/
def_wanted plainKPebbleGame (k : ℕ) (_hk : 1 ≤ k) (A B : FinRelStruct)
    (_hA : StructWellFormed A) (_hB : StructWellFormed B) (_hSig : A.1 = B.1)
    (start : { t : List (Fin A.2.1 × Fin B.2.1) // t.length ≤ k }) :
    let X := Fin A.2.1
    let Y := Fin B.2.1
    let Pos := Fin k → Option (X × Y)
    -- In either summand the first entry is I's choice and the second is II's reply.
    let Round := Fin k × ((X × Y) ⊕ (Y × X))
    let Play := List Round ⊕ (ℕ → Round)
    let Strategy := List Round → Fin k → ((X → Y) × (Y → X))
    let initial : Pos := fun i => start.val[i.val]?
    let place : Pos → Round → Pos := fun p r i =>
      if i = r.1 then
        match r.2 with
        | .inl xy => some xy
        | .inr yx => some (yx.2, yx.1)
      else p i
    let occupied : Pos → (X × Y) → Prop := fun p z =>
      ∃ i : Fin k, p i = some z
    let localIso : Pos → Prop := fun p =>
      (∀ u v : X × Y, occupied p u → occupied p v → (u.1 = v.1 ↔ u.2 = v.2)) ∧
      ∀ (s : Fin A.1.length) (t : List (X × Y)),
        t.length = A.1.getD s.val 0 →
        (∀ z ∈ t, occupied p z) →
        (t.map (fun z => z.1.val) ∈ A.2.2.getD s.val [] ↔
          t.map (fun z => z.2.val) ∈ B.2.2.getD s.val [])
    let roundAt : Play → ℕ → Option Round := fun play n =>
      match play with
      | .inl rs => rs[n]?
      | .inr rs => some (rs n)
    -- For a finite play this prefix stops at the last actual round.
    let history : Play → ℕ → List Round := fun play n =>
      (List.range n).filterMap (roundAt play)
    let agrees : Strategy → List Round → Round → Prop := fun σ h r =>
      match r.2 with
      | .inl (x, y) => (σ h r.1).1 x = y
      | .inr (y, x) => (σ h r.1).2 y = x
    { G : Set Play × Set Strategy //
      (∀ play : Play, play ∈ G.1 ↔
        ∀ n : ℕ, localIso ((history play n).foldl place initial)) ∧
      (∀ σ : Strategy, σ ∈ G.2 ↔
        ∀ play : Play,
          (∀ (n : ℕ) (r : Round),
            roundAt play n = some r → agrees σ (history play n) r) →
          play ∈ G.1) }

end WantedExt.TheoryOfComputation.PlainKPebbleGameWanted
