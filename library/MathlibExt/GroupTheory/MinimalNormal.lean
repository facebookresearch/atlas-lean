/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.SetLike.Fintype

/-!
# Minimal normal subgroups

A subgroup is minimal normal when it is normal, nontrivial, and contains no normal subgroup other
than the trivial subgroup and itself (`IsMinimalNormal`). The definition keeps the name it had in
`WantedExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted`, which
re-exports this module. In a finite group, every nontrivial normal subgroup
contains a minimal normal subgroup (`exists_isMinimalNormal`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted

/-- **Minimal normal subgroups.** A subgroup $M$ of a group $Q$ is a minimal normal subgroup if $M$
is normal in $Q$, $M \ne \{1\}$, and every normal subgroup $N$ of $Q$ with $N \le M$ is either
$\{1\}$ or $M$. -/
def IsMinimalNormal {Q : Type} [Group Q] (M : Subgroup Q) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup Q, N.Normal → N ≤ M → N = ⊥ ∨ N = M

end MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted

namespace MathlibExt.GroupTheory

open CentralizerDimensionSocleQuotientKourovka19Problem101Wanted (IsMinimalNormal)

/-- **Existence of minimal normal subgroups.** Let $N$ be a nontrivial normal subgroup of a finite
group $G$ whose underlying type lies in `Type`. Then $N$ contains a minimal normal subgroup $M$ of
$G$: $M$ is normal in $G$, $M \ne \{1\}$, and every normal subgroup of $G$ contained in $M$ is
either $\{1\}$ or $M$.

Source: The Mathlib community, *mathlib4*,
[`exists_minimal_le_of_wellFoundedLT`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Minimal.lean#L230-L234),
specialized to the inclusion order on subgroups of $G$ and the predicate $P(H)$ that $H$ is normal
in $G$ and $H \ne 1$. -/
theorem exists_isMinimalNormal {G : Type} [Group G] [Finite G] (N : Subgroup G) [hN : N.Normal]
    (hN0 : N ≠ ⊥) : ∃ M ≤ N, IsMinimalNormal M := by
  obtain ⟨M, hMN, hM⟩ := exists_minimal_le_of_wellFoundedLT
    (fun H : Subgroup G => H.Normal ∧ H ≠ ⊥) N ⟨hN, hN0⟩
  exact ⟨M, hMN, hM.prop.1, hM.prop.2, fun L hL hLM =>
    or_iff_not_imp_left.2 fun hL0 => hLM.antisymm (hM.le_of_le ⟨hL, hL0⟩ hLM)⟩

end MathlibExt.GroupTheory
