/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.Basic
public import Mathlib.Data.Fintype.Defs

/-!
# Computing finite stages of common knowledge

The stages are sets of worlds, independent of how the worlds and agents are listed.
The membership tests use `Fintype World` and `Fintype G` to scan the worlds and just the
agents in the group. They do not inspect the valuation.
-/

@[expose] public section

namespace Cslib.Epistemic

variable {World Atom Agent : Type*} (M : Model World Atom Agent) (G : Set Agent)

/-- The event $E_G(X)$ that everyone in $G$ knows $X$: every world accessible in one step
by some member of $G$ belongs to $X$.

Source: [R. Rendsvig, J. Symons and Y. Wang, *Epistemic Logic* (§3.2)][rendsvig2025epistemic]
for knowledge by all members and the union of their relations. The Summer 2025 edition follows
the 2023 substantive revision. The formulation for sets of worlds is derived here. -/
def everyoneKnows (X : Set World) : Set World :=
  {w | ∀ v, groupRel M G w v → v ∈ X}

/-- Stage $k$ of common knowledge of an event $S$ in an epistemic model. Start at $X_0 = S$
and set $X_{k+1} = S ∩ E_G(X_k)$. The test against $S$ includes the starting world even when
it has no successors. The group may be empty.

Source: [R. Rendsvig, J. Symons and Y. Wang, *Epistemic Logic* (§3.2)][rendsvig2025epistemic]
for the convention that reachability includes zero steps. The guarded recursion is derived here. -/
def commonKnowledgeStage (S : Set World) : ℕ → Set World
  | 0 => S
  | k + 1 => S ∩ everyoneKnows M G (commonKnowledgeStage S k)

/-- Membership at any stage requires the starting world to belong to $S$, without any
reflexivity assumption on accessibility. Derived here from the guard. -/
theorem commonKnowledgeStage_subset (S : Set World) (k : ℕ) :
    commonKnowledgeStage M G S k ⊆ S := by
  cases k with
  | zero => exact Set.Subset.rfl
  | succ k => exact Set.inter_subset_left

variable [Fintype World] [Fintype G] [∀ i : G, DecidableRel (M.rel i)]

/-- For decidable $X$, test $E_G(X)$ by scanning the enumerated worlds and, for each one,
checking for a step by an agent in the enumerated group. Only the group members' relations
need to be decidable. This decision procedure is derived here. -/
instance instDecidableMemEveryoneKnows (X : Set World) [DecidablePred (· ∈ X)] :
    DecidablePred (· ∈ everyoneKnows M G X) := fun w => by
  letI : DecidableRel (groupRel M G) := fun u v =>
    decidable_of_iff (∃ i : G, M.rel i u v) (by simp [groupRel])
  exact inferInstanceAs (Decidable (∀ v, groupRel M G w v → v ∈ X))

/-- With enumerations of the worlds and the possibly empty group, decidable accessibility for
its members and decidable membership in $S$, each stage has decidable membership. The recursive
test against $S$ and the scan for $E_G$ are derived here. -/
instance instDecidableMemCommonKnowledgeStage (S : Set World) [dS : DecidablePred (· ∈ S)] :
    ∀ k, DecidablePred (· ∈ commonKnowledgeStage M G S k)
  | 0 => dS
  | k + 1 => fun w => by
    letI := instDecidableMemCommonKnowledgeStage S k
    exact inferInstanceAs (Decidable (w ∈ S ∩ everyoneKnows M G (commonKnowledgeStage M G S k)))

end Cslib.Epistemic
