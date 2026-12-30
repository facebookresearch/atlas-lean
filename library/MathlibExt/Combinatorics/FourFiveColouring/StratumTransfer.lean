/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-!
# One-round promotion bound for a stratum of partially selected tuples

A tuple in a fixed stratum has a set of still available coordinates. A promotion by one means
one coordinate was accepted and all its other available coordinates survived. If every accepted
coordinate was activated, promotions cannot outnumber activations in the tuple.
-/

@[expose] public section

namespace FourFiveColouring

namespace StratumTransfer

open Finset

/-- **Promoted slots with surviving siblings.** Within a slot set $S$, keep each accepted $g\in S$
for which $S\setminus\{g\}$ lies wholly in the live set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def promoted {E : Type*} [DecidableEq E] (S accepted live : Finset E) : Finset E :=
  (S ∩ accepted).filter fun g => S.erase g ⊆ live

/-- **Promotions cannot outnumber raw hits.** If every accepted label belongs to the activation
set $A$, then the number of promoted slots in $S$ is at most $|S\cap A|$, for any live family.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem promotions_le {E : Type*} [DecidableEq E] (S A M live : Finset E) (hM : M ⊆ A) :
    (promoted S M live).card ≤ (S ∩ A).card := card_le_card fun _ h =>
  mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1, hM (mem_inter.mp (mem_filter.mp h).1).2⟩

end StratumTransfer

end FourFiveColouring
