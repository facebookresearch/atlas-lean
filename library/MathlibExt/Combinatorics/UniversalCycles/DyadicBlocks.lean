/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Simultaneous equitable binary trees for shell vertices and pair indices
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Dyadic residue block.** In a numbered finite set $S$, the block indexed by $b$ at
depth $j$ consists of its members with number congruent to $b$ modulo $2^j$. Invalid
indices have empty blocks.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nested sets; dyadic allocation)][glockKuhnLoOsthus2023]. -/
@[expose] public def dyadicBlock {V : Type*} (S : Finset V) (num : V → ℕ) (j b : ℕ) :=
  S.filter fun v ↦ num v % (2 ^ j) = b

end MathlibExt.Combinatorics.UniversalCycles
