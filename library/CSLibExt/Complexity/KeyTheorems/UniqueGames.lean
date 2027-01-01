/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Unique games in the list encoding

A unique game with `n` labels on `V` vertices is encoded as a list of directed edges, each an
ordered pair of endpoint indices together with the list of values of a bijection of the label set
`[n] = {0, …, n - 1}`. This is the encoding over which the Unique Games Conjecture is stated.

## Main definitions

* `IsUniqueGame n V E`: the edge list `E` is a unique game with `n` labels on `V` vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture

/-- **Unique games.** A unique game with `n` labels on `V` vertices is a list of
edges, each an ordered pair `(u, v)` of endpoint indices (the graph is
directed) together with a permutation list `p` of length `n` whose entries are
below `n`: `p` lists the images `π_e(0), …, π_e(n - 1)` of the bijection
`π_e : [n] → [n]` on that edge, so being a permutation list (length `n`,
pairwise distinct entries below `n`) says exactly that `π_e` is a bijection.
The label set `[n]` is `Fin n`. -/
def IsUniqueGame (n V : ℕ) (E : List (ℕ × ℕ × List ℕ)) : Prop :=
  ∀ e ∈ E, e.1 < V ∧ e.2.1 < V ∧ e.2.2.length = n ∧
    (∀ a ∈ e.2.2, a < n) ∧ e.2.2.Nodup

end MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture
