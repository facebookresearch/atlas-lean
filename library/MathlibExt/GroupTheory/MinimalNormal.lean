/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index

/-!
# Minimal normal subgroups

A subgroup is minimal normal when it is normal, nontrivial, and contains no normal subgroup other
than the trivial subgroup and itself (`IsMinimalNormal`). The definition keeps the name it had in
`WantedExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted`, which
re-exports this module.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted

/-- **Minimal normal subgroups.** A subgroup $M$ of a group $Q$ is a minimal normal subgroup if $M$
is normal in $Q$, $M \ne \{1\}$, and every normal subgroup $N$ of $Q$ with $N \le M$ is either
$\{1\}$ or $M$. -/
def IsMinimalNormal {Q : Type} [Group Q] (M : Subgroup Q) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup Q, N.Normal → N ≤ M → N = ⊥ ∨ N = M

end MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted
