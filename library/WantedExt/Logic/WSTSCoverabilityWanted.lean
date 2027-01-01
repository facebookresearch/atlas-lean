/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.WSTS
public import Mathlib.Computability.Halting
public import Mathlib.Order.UpperLower.Closure

/-!
# Coverability is decidable for well-structured transition systems

For a well-structured transition system `W : Cslib.WSTS S` on a preorder `S` whose states carry a
`Primcodable` encoding, assume:

* an effective pred-basis: a computable function `pb : S → List S` (Mathlib's `Computable`) such
  that each `pb s` is a finite basis of `↑Pred(↑s)`, the upward closure of the one-step
  predecessors of the upward closure of `s`;
* a decidable order: the predicate `s ≤ t` on pairs of states is `ComputablePred`.

Then a finite basis of `Pred*(I)` is computable from a finite basis of any upward-closed `I`, and
the covering problem `WSTS.CanCover` is decidable, `t` being coverable from `s` exactly when
`s ∈ Pred*(↑t)`.

Finite sets of states are lists. A basis of an upward-closed set `I` is a set `B` with
`I = ↑B`, the upward closure being Mathlib's `upperClosure`. Main's `Cslib.WSTS` states no
decidability, so algorithms are Mathlib's computable functions on the `Primcodable` encoding.
-/

@[expose] public section

open Cslib

namespace WantedExt.Logic.WSTSCoverabilityWanted

variable {S : Type*}

/-- **Coverability is decidable for well-structured transition systems.** Let `W` be a
well-structured transition system on a preorder `S` with a `Primcodable` encoding of the states.
Suppose it has an effective pred-basis, a computable `pb : S → List S` such that each `pb s` is a
finite basis of `↑Pred(↑s)`, where `Pred(A) = {x | ∃ z ∈ A, x → z}` is the set of one-step
predecessors of `A`, and that `≤` is decidable. Write `Pred*(I) = {x | ∃ y ∈ I, x →* y}`
(`predStar I`) for the states from which some state of `I` is reachable in zero or more steps.
Then a finite basis of `Pred*(I)` is computable from a finite basis of any upward-closed `I`:
some computable `f : List S → List S`
sends every finite basis `Ib` of an upward-closed `I` to a finite basis of `Pred*(I)`. Moreover
the covering problem is decidable, and `t` can be covered from `s` (`WSTS.CanCover`) exactly when
`s ∈ Pred*(↑t)`.

Source: A. Finkel and Ph. Schnoebelen, "Well-structured transition systems everywhere!",
*Theoretical Computer Science* 256(1–2):63–92, 2001: Definition 3.2, Proposition 3.5 and
Theorem 3.6 (not read; unverified). -/
public theorem_wanted wsts_coverability_decidable [Preorder S] [Primcodable S] (W : WSTS S)
    (pb : S → List S) (hpb : Computable pb)
    (hbasis : ∀ s, (upperClosure {x | x ∈ pb s} : Set S) =
      upperClosure {x | ∃ z ∈ (upperClosure {s} : Set S), W.step x z})
    (hle : ComputablePred (fun p : S × S => p.1 ≤ p.2)) :
    let predStar : Set S → Set S := fun I => {x | ∃ y ∈ I, Relation.ReflTransGen W.step x y}
    (∃ f : List S → List S, Computable f ∧
      ∀ (I : Set S) (Ib : List S), IsUpperSet I → (upperClosure {x | x ∈ Ib} : Set S) = I →
        (upperClosure {x | x ∈ f Ib} : Set S) = predStar I) ∧
    ComputablePred (fun p : S × S => WSTS.CanCover W.step p.1 p.2) ∧
    ∀ s t : S, WSTS.CanCover W.step s t ↔ s ∈ predStar (upperClosure {t} : Set S)

end WantedExt.Logic.WSTSCoverabilityWanted
