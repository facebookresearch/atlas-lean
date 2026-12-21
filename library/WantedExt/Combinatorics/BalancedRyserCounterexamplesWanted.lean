/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/BalancedRyser.lean` (openai/math,
https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs

/-! # Balanced counterexamples to Ryser's conjecture

An edge in an $r$-partite hypergraph whose parts each have $r$ vertices is encoded as a
function `Fin r → Fin r`. A vertex is a pair consisting of a part index and a label in
that part. Two edges meet exactly when their functions agree at some part index.
-/

namespace MetaMathlibExt

/-- **Balanced Ryser counterexamples at prime orders.** There is $q_0$ such that for every
prime $q \ge q_0$, there is a nonempty finite family $H$ of edges on $q+1$ parts with
$q+1$ labelled vertices in each part. Every two distinct edges meet, and every labelled
vertex occurs in an edge. A set of vertices is a cover when it meets every edge.
There is a cover of size $q+1$, and every cover has size at least $q+1$.

Source: OpenAI, *Balanced counterexamples to Ryser's conjecture at prime orders*,
September 27, 2026, Theorem 1.1, p. 2. The labelled model follows the pinned
[comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BalancedRyser.lean#L17-L41). -/
public theorem_wanted balancedRyserCounterexamplesAtPrimeOrders :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → q.Prime →
      ∃ H : Finset (Fin (q + 1) → Fin (q + 1)),
        let Covers := fun C : Finset (Fin (q + 1) × Fin (q + 1)) =>
          ∀ e ∈ H, ∃ i, (i, e i) ∈ C
        H.Nonempty ∧
          (∀ e ∈ H, ∀ f ∈ H, e ≠ f → ∃ i, e i = f i) ∧
          (∀ i v, ∃ e ∈ H, e i = v) ∧
          (∃ C, Covers C ∧ C.card = q + 1) ∧
          ∀ C, Covers C → q + 1 ≤ C.card

end MetaMathlibExt
