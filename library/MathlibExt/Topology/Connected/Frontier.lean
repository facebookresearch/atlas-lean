/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.Basic

/-!
# Frontier-crossing lemma

ATLAS N385 prerequisite: a preconnected set meeting both a set and its
complement meets its frontier.
Source: ATLAS revision `e8b31c5cb0bec89b487ce33fe525a2c0b0f8b9c6`, file
`v1/Atlas/NumberTheoryI/code/AnalyticClassNumber.lean`, lines 466--500, where
source `preconnected_frontier_inter` becomes public theorem
`IsPreconnected.inter_frontier_nonempty_of_inter_compl`.
Source-to-API map: source `preconnected_frontier_inter` maps to target
`IsPreconnected.inter_frontier_nonempty_of_inter_compl`.
This file is a supporting prerequisite stage and not the full N385 target.
-/

@[expose] public section

open Set Topology

variable {α : Type*} [TopologicalSpace α]

/-- **A preconnected set meets the frontier of every set it crosses.** Let $s$ be a
preconnected subset of a topological space $X$ and let $A \subseteq X$. If both $s \cap A$ and
$s \cap (X \setminus A)$ are nonempty, then $s$ meets the frontier
$\partial A = \overline{A} \setminus \operatorname{int} A$ of $A$, that is,
$s \cap \partial A$ is nonempty. -/
theorem IsPreconnected.inter_frontier_nonempty_of_inter_compl {s : Set α}
    (hs : IsPreconnected s) {A : Set α} (hA : (s ∩ A).Nonempty)
    (hAc : (s ∩ Aᶜ).Nonempty) : (s ∩ frontier A).Nonempty := by
  rw [frontier_eq_closure_inter_closure]
  refine isPreconnected_closed_iff.mp hs _ _ isClosed_closure isClosed_closure ?_
    (hA.mono (inter_subset_inter_right _ subset_closure))
    (hAc.mono (inter_subset_inter_right _ subset_closure))
  simp only [← closure_union, union_compl_self, closure_univ, subset_univ]

end
