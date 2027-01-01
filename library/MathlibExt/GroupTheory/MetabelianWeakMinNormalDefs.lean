/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable

/-!
# The weak minimal condition on normal subgroups

`HasWeakMinNormal` uses the convention that infinite relative index is written as zero.
`metabelianWeakMinNormalCountable` states the countability assertion for metabelian groups.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianWeakMinNormalKourovka6Problem12Wanted

/-- `G` satisfies the weak minimal condition for normal subgroups: no descending chain
`N₀ ≥ N₁ ≥ ⋯` of normal subgroups has every index `|N_n : N_(n+1)|` infinite (`relIndex = 0`). -/
def HasWeakMinNormal (G : Type) [Group G] : Prop :=
  ∀ N : ℕ → Subgroup G, (∀ n, (N n).Normal) → (∀ n, N (n + 1) ≤ N n) →
    ∃ n, (N (n + 1)).relIndex (N n) ≠ 0

/-- Kourovka 6.12(a) (D. I. Zaitsev): a metabelian group satisfying the weak minimal condition for
normal subgroups is countable. -/
def metabelianWeakMinNormalCountable : Prop :=
  ∀ (G : Type) [Group G], Subgroup.derivedSeries G 2 = ⊥ → HasWeakMinNormal G → Countable G

end MathlibExt.GroupTheory.MetabelianWeakMinNormalKourovka6Problem12Wanted
