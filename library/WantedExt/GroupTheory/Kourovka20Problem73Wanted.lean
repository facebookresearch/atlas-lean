/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-20.73`), CC BY 4.0.
# Factorizations of countable groups into two infinite subsets

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 20.73 (I. V. Protasov).

`G = AB` with unique representation means every `g ∈ G` is `ab` for exactly one pair
`(a, b) ∈ A × B`. "Countable" is read as countably infinite: a finite group has no infinite
subsets, so for finite groups the literal statement fails for a degenerate reason. The statement
holds for topologizable groups.
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Algebra.Group.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka20Problem73Wanted

/-- Kourovka 20.73: every countably infinite group `G` factorizes as `G = AB` with infinite
subsets `A`, `B` such that every element has a unique representation `ab`. -/
def conjecture : Prop :=
  ∀ (G : Type) [Group G], Countable G → Infinite G →
    ∃ A B : Set G, A.Infinite ∧ B.Infinite ∧ ∀ g : G, ∃! p : A × B, (p.1 : G) * p.2 = g

-- Carried source audit `KOU-20.73` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Yes, it can (confirmed by I. V. Protasov). Kourovka Notebook v50 (2 Nov 2026),
Problem 20.73 marked solved: see note; entry status dated 2026-10-20 cites the v48 (6 Oct)
revision. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2 November
2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka20Problem73`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka20Problem73Wanted
