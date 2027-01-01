/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.NibbleLaw
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One genuine edge-disjoint weighted nibble round
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Isolated proposed tiles.** Keep a marked tile $P_i$ if no other marked tile meets it.
In particular two copies with different indices and the same nonempty tile cannot both
be kept. The input marks are arbitrary; independence is only used for counting outcomes.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: marking rule)][glockKuhnLoOsthus2023]. -/
@[expose] public def isolatedTiles {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (b : I → Bool) := Finset.univ.filter fun i ↦
      b i = true ∧ ∀ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ ¬Disjoint (P i) (P j)), b j = false

end MathlibExt.Combinatorics.UniversalCycles
