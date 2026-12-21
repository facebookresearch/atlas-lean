/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.TermListCollection
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.PNat.Defs

/-!
# Proximity queries

A proximity query on a term-list document tests whether two terms occur within a given distance.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.InformationRetrieval

/-- **Document matching a proximity query.** In the term list `D d`, index `p` represents
position `p + 1`. For a positive integer `m`, the query $t_1 \mathbin{/m} t_2$ matches `d`
when an occurrence of `t₁` and an occurrence of `t₂` are at distance at most `m`,
in either order. If the terms agree, both occurrences may be at the same position.

Source: [C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(Cambridge University Press, 2008, §2.4.2)][manning2008irproximity] (not read; unverified). -/
def TermListCollection.matchesProximityQuery {N : ℕ} {α : Type*}
    (D : TermListCollection N α) (t₁ t₂ : α) (m : ℕ+) (d : Fin N) : Prop :=
  ∃ p q : Fin (D d).length,
    (D d).get p = t₁ ∧ (D d).get q = t₂ ∧ Nat.dist (p.val + 1) (q.val + 1) ≤ (m : ℕ)

end Cslib.InformationRetrieval
