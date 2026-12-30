/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Cubic

/-! # Three disjoint four-cliques as a closed layout -/

open MetaMathlibExt.Complexity.NPComplete PartitionIntoPerfectMatchingsPlanarCubic
open PartitionIntoPerfectMatchings (Graph PartitionIntoPerfectMatchingsFeasible)

private def cliques : Layout := ⟨1, fun _ => .idle, fun _ _ => (0, 0)⟩

private theorem wired : cliques.Wired := by
  refine ⟨by decide, ?_⟩
  intro b _ i hi ht
  have h : ∀ i : Fin 12, ¬Shape.terminal .idle i := by unfold Shape.terminal; decide
  exact (h ⟨i, hi⟩ ht).elim

open Classical in
example : (Graph cliques.instanceOf).IsRegularOfDegree 3 := Layout.cubic wired

example : PartitionIntoPerfectMatchingsFeasible cliques.instanceOf := by
  obtain ⟨z, _, hz⟩ := Shape.extend (g := .idle) (x := fun _ => false) trivial
  refine (Layout.feasible wired).mpr ⟨fun _ => z, fun b _ => hz _ ?_⟩
  intro i hi ht
  have h : ∀ i : Fin 12, ¬Shape.terminal .idle i := by unfold Shape.terminal; decide
  exact (h ⟨i, hi⟩ ht).elim
